module

public import UnitDistance.BinaryTower.DirectProducts
public import UnitDistance.BinaryTower.DirectDrop
public import UnitDistance.BinaryTower.DirectStage

@[expose] public section

/-! The four independent norms force the first dimension to drop by at least four in the conjugation quotient. -/
namespace UnitDistance.BinaryTower.ProfileDirect
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField NumberFieldAnalysis NumberField.ComplexEmbedding
open scoped Classical
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Involutions
open Direct (B unitB unitA up)
open ProfileSix (forget)
open DirectGrowth (Separates quotientLayer)
open TenGrowth (layer)

theorem norm_lift (i : Fin 4) :
    ((unitB i).val:B) * Direct.j (unitB i).val = ((up (unitA i.succ)).val:B) := by
  have he := Direct.Descent.norm_mul (unitB i).val
  change (up (Direct.down (unitB i))).val = _ at he
  rw [Direct.down_unit] at he
  exact ((congrArg (algebraMap (𝓞 B) B) he).trans (map_mul _ _ _)).symm

variable {K : Type} [Field K] [NumberField K] [Algebra B K]
  {φ : K →+* ℂ} {c : Gal(K/ℚ)}

def Lifts (w : Fin 4 → K) : Prop :=
  ∀ i, w i ^ 2 = algebraMap B K ((unitB i).val:B)

variable {w : Fin 4 → K}

omit [NumberField K] in
theorem Lifts.signs (hw : Lifts w) (i) : Signs B (w i) := signs_of_square (hw i)

omit [NumberField K] in
theorem Lifts.ne (hw : Lifts w) (i) : w i ≠ 0 := by
  have h := ((unitB i).isUnit.map (algebraMap (𝓞 B) B)).map (algebraMap B K)
  intro he
  exact h.ne_zero ((hw i).symm.trans (by rw [he]; norm_num))

theorem Lifts.paired (hw : Lifts w) (hr : Restricts c) (i : Fin 4) :
    (w i * c (w i))^2 = algebraMap B K ((up (unitA i.succ)).val:B) := by
  rw [mul_pow,← map_pow,hw,hr,← map_mul,norm_lift]

theorem Lifts.product (hw : Lifts w) (hr : Restricts c) (s : Finset (Fin 4)) :
    ((∏ i ∈ s, w i) * c (∏ i ∈ s, w i))^2 =
      algebraMap B K (algebraMap (𝓞 B) B (up (∏ i ∈ s.map (Fin.succEmb 4), unitA i)).val) := by
  rw [map_prod,← Finset.prod_mul_distrib,← Finset.prod_pow,Finset.prod_map,
    map_prod,Units.coe_prod,map_prod,map_prod]
  exact Finset.prod_congr rfl (fun i _ => hw.paired hr i)

theorem Lifts.span [IsGalois B K] (hw : Lifts w) (hr : Restricts c) (hc : IsConj φ c) :
    letI := normal (forget B K) c
    Separates (QuotientGroup.mk' (kernel (forget B K) c)) (duals w hw.signs hw.ne) := by
  let _ := normal (forget B K) c
  intro s hn
  by_contra! h
  let x := ∏ i ∈ s, w i
  have hs : Signs B x := by
    apply signs_of_square (u:=∏ i ∈ s, ((unitB i).val:B))
    unfold x
    rw [← Finset.prod_pow,map_prod]
    exact Finset.prod_congr rfl fun i _ => hw i
  have hk : ∀ g ∈ kernel (forget B K) c, g x = x := by
    intro g hg
    have hz := h g ((QuotientGroup.eq_one_iff g).mpr hg)
    unfold x
    rw [parity w hw.signs hw.ne,hz]
    simp
  have he := fixes_mul hs (ProfileSix.conj_square hc) (hr.stable hc) hk
  have hv := descends_square _ _ (hw.product hr s) he
  exact Direct.independent (hn.map) (Direct.Square.up_square hv)

theorem Lifts.first [IsGalois B K] (hw : Lifts w) (hr : Restricts c) (hc : IsConj φ c)
    (h9 : layer Gal(K/B) 1 ≤ 9) : quotientLayer (forget B K) c 1 ≤ 5 := by
  let _ := normal (forget B K) c
  let N := kernel (forget B K) c
  let _ := Fintype.ofFinite (Gal(K/B) ⧸ N)
  have hd := DirectGrowth.drop (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective _)
    (hw.span hr hc)
  change layer (Gal(K/B) ⧸ N) 1 ≤ 5
  omega

end

end UnitDistance.BinaryTower.ProfileDirect
