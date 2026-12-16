module

public import UnitDistance.BinaryTower.DirectReflect
public import UnitDistance.BinaryTower.Nominal
public import UnitDistance.BinaryTower.DirectSharper

@[expose] public section

/-! The list of discounted slots agrees with the cutoffs. The global
count charges every unlisted slot in full, including equations beyond the
first period. Only injectivity into (rotation, height) is used. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Bill Bill.PBW Finset
noncomputable section

variable {K R V : Type} [Field K] [Ring R] [Algebra K R]
variable [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V]
    [SMulCommClass R K V]
variable {H : ℕ → AddSubgroup R} {S J : Finset ℕ} {w : ℕ → ℕ}
    {y : ℕ → R} {d n : ℕ}
open DirectCode DirectCode.Symbols

variable {A : Type} [Ring A] {W : ℕ → AddSubgroup A} {F : ℕ → AddSubgroup V}
    {D : Fox W F R} {x : ℕ → A} {L f : ℕ} {u : A} {a : ℕ → ℕ}
    {Y : ℕ → ℕ → R} {b : ℕ → V}
open Wide (datum)
open Slope

set_option maxRecDepth 30000
set_option maxHeartbeats 35000000

theorem slot_charge (C : Cut) (P : Plan) (f : ℕ) {J : Finset ℕ} {a : ℕ → ℕ} (ι : ℕ → Fin f × ℕ)
    (hi : Set.InjOn ι J) (ha : ∀ i ∈ J, C.Accept (ι i).2 (a i)) :
    ∑ i ∈ J, P.t^(a i) ≤ f*(P.t^2+C.total P.t) := by
  let T := (J.image ι).image Prod.snd
  have ht : J.image ι ⊆ (univ : Finset (Fin f)) ×ˢ T := by
    intro z hz
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hz⟩
  let priceAt (z : Fin f × ℕ) := C.nominal P z.2
  calc
    _ = ∑ i ∈ J, priceAt (ι i) := sum_congr rfl (fun i h => (ha i h).exact_price P)
    _ = ∑ z ∈ J.image ι, priceAt z := (sum_image hi).symm
    _ ≤ ∑ z ∈ (univ : Finset (Fin f)) ×ˢ T, priceAt z :=
      sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => C.nominal_nonneg P _
    _ = f * ∑ i ∈ T, C.nominal P i := by
      rw [sum_product]
      simp [priceAt]
    _ ≤ _ := mul_le_mul_of_nonneg_left (C.finite_nominal P _) (by positivity)


def permitted (C : Cut) (i : ℕ) : Prop :=
  let j := (datum i).1
  let m := (datum i).2
  (j = 0 ∧ m = 2) ∨ (0 < j ∧ m%2=1 ∧ C.a*2^j < C.b*m ∧
    C.b*m ≤ C.a*(2^j+1) ∧ ones m ≤ 10)

instance (C : Cut) (i : ℕ) : Decidable (permitted C i) := by
  unfold permitted; dsimp only; infer_instance

def labels (C : Cut) (f : ℕ) : Bool :=
  (List.range 15).all fun i => !available f i || decide (permitted C i)

def complete (C : Cut) (f : ℕ) : Bool :=
  (List.range (priced f C).length).all fun i =>
    (List.range 15).any fun m => available f m &&
      decide (column m = i ∧ (priced f C)[i]? = some (DirectCode.degree m))

theorem slots8 : labels cut8 8 = true ∧ complete cut8 8 = true := by decide +kernel
theorem slots10 : labels cut10 10 = true ∧ complete cut10 10 = true := by decide +kernel
theorem extra : labels Sharper.cut 10 = true := by decide +kernel

variable {C : Cut}

theorem all_early (hl : complete C f = true) (e : MatchRows D x L f a J Y b) :
    Included f C J a := by
  intro i d hd k hk
  have hi := List.getElem?_eq_some_iff.mp hd
  simp only [complete,List.all_eq_true,List.any_eq_true,List.mem_range,
    Bool.and_eq_true,decide_eq_true_eq] at hl
  obtain ⟨m,_,hm,hj,he⟩ := hl i (Exists.choose hi)
  rw [hd,Option.some.injEq] at he
  rw [← hj,he]
  obtain ⟨hu,hv,_⟩ := e.early m hm k hk
  exact ⟨hu,hv⟩

theorem anchored (hc : labels C f = true) (g : Weights W x)
    (g' : Weights H (D.ev ∘ x)) (hL : 10 ≤ L) (hf : f = 8 ∨ f = 10)
    (hu : u-1 ∈ W 1) (hu' : D.ev u-1 ∈ H 1) (ht : ∀ i, u*x i=x (i+f)*u)
    (hs : Anchors C (D.ev ∘ x) L) : Chart D H x u L f := by
  refine ⟨g,g',hL,hf,hu,hu',ht,?_⟩
  intro i hi k
  have hh := List.all_eq_true.mp hc i (List.mem_range.mpr (DirectCode.allowed hi))
  simp only [hi,Bool.not_true,Bool.false_or,decide_eq_true_eq] at hh
  rw [equation,atScale,map_qc]
  change atScale (Weights.shiftLetters (D.ev ∘ x) k) L (datum i).1 (datum i).2 = 0
  rcases hh with ⟨hj,hm⟩ | ⟨hj,hm,h₁,h₂,hw⟩
  · rw [hj,hm]; exact hs.square _
  exact hs.sparse _ _ _ hj hm h₁ h₂ (hw.trans hL)

end

end UnitDistance.BinaryTower.DirectGrowth
