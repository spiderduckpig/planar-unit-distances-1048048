module

public import UnitDistance.BinaryTower.CyclingRealize
public import UnitDistance.BinaryTower.CoinFiveFoxCalibrate

@[expose] public section

/-! Read each translated letter in the interpolating group algebra by testing the linear term on every inertia translation. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open GroupAugmentation
open CoinFive (reading reading_zero reading_delta)
open Slope.Coordinates (Moore.vector)
variable {M U H : Type} [Field M] [Algebra k M] [Group U] [Group H]
    {d r n : ℕ} {C : Cut}

theorem respects (φ : Space M d C n r →ₐ[M] A M U)
    {s : ℕ} {x : Space M d C n r} (hx : x ∈ layers M d C n r s) :
    φ x ∈ power M U s := by
  let g := (φ.restrictScalars k).comp (coeR M _)
  let y := letters d C n (2^r)
  have hg : Weights (fun j => (power M U j).toAddSubgroup) (fun _ => 0) :=
    ⟨(show (1 : A M U) ∈ (⊤ : Submodule M (A M U)) from Submodule.mem_top),
      fun _ _ h => power_antitone M U h,fun ha hb => mul_mem_add M U ha hb,
      fun _ => Submodule.zero_mem _⟩
  have hh := Periodic.respect (g ∘ y) hg (CoinFox.letters_power φ) s
  induction hx using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a,ha,rfl⟩ := ha
    apply hh
    change g a ∈ level (g ∘ y) s
    rw [← map_level]
    exact ⟨a,ha,rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

omit [Algebra k M] in
theorem moore_values {B : Type} [Field B] [Fintype B] (c : B →+* M)
    (hb : Fintype.card B = 2^(d+1)) (f g : Fin (d+1) → M)
    (h : ∀ b, (∑ i, (c b)^(2^i.val) * f i) = ∑ i, (c b)^(2^i.val) * g i) :
    f = g := by
  have he : Slope.Coordinates.combine M f = Slope.Coordinates.combine M g := by
    apply LinearMap.ext
    intro v
    have hv : v ∈ Submodule.span M (Set.range
        (fun b => Slope.Coordinates.Moore.vector (d+1) (c b))) := by
      rw [Slope.Coordinates.Moore.span_full c hb]
      trivial
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨b,rfl⟩ := hv; exact h b
    | zero => rw [map_zero,map_zero]
    | add _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
    | smul _ _ _ h => rw [map_smul,map_smul,h]
  funext i
  simpa [Slope.Coordinates.combine,Pi.single_apply,ite_smul] using
    DFunLike.congr_fun he (Pi.single i 1)

theorem LinearTerm.reading_letter {π : H →* Space M d C n r} {a : H → M} {z : H → ℕ}
    (h : LinearTerm a z π) {B : Type} [Field B] [Fintype B] (c : B →+* M)
    (hb : Fintype.card B = 2^(d+1)) (hv : ∀ t : B, ∃ g, z g = 0 ∧ a g = c t)
    (φ : Space M d C n r →ₐ[M] A M U) (χ : SixGrowth.Character U) (y : M)
    (he : ∀ g, z g = 0 → reading χ (φ (π g)) =
      ∑ i : Fin (d+1), y^(2^i.val) * (a g)^(2^i.val)) :
    ∀ i : Fin (d+1), reading χ (φ (singleLetter M d C n r i.castSucc)) = y^(2^i.val) := by
  apply congrFun (f:=fun i : Fin (d+1) => reading χ (φ (singleLetter M d C n r i.castSucc)))
    (g:=fun i : Fin (d+1) => y^(2^i.val))
  apply moore_values c hb
  intro b
  obtain ⟨g,hz,ha⟩ := hv b
  have hh := reading_zero χ (respects φ (h g))
  have h1 : reading (F:=M) χ 1 = 0 := by
    rw [← delta_one,reading_delta]
    have hc := χ.add 1 1
    rw [one_mul] at hc
    rw [(left_eq_add.mp hc),map_zero]
  rw [hz,Nat.cast_zero,zero_smul,add_zero,map_sub φ,map_sub φ,map_one,map_sub,map_sub,
    h1,sub_zero,sub_eq_zero,he g hz,ha] at hh
  simp only [translate,map_sum,map_smul,smul_eq_mul] at hh
  rw [← hh]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

end

end UnitDistance.BinaryTower.Presentation.Cycling
