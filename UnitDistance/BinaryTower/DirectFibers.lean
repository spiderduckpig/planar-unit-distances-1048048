module

public import UnitDistance.BinaryTower.DirectPlaces
public import UnitDistance.BinaryTower.DirectCounts

@[expose] public section

/-! Every conjugate pair of marked fibers supplies exactly one pair per two relative degrees. -/
namespace UnitDistance.BinaryTower.ProfileDirect
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField NumberFieldAnalysis RelativeIdealCosets
open scoped Classical
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Direct
open ProfileSix (Doubled doubled_norm)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [Algebra.IsQuadraticExtension F K] [Algebra B K]
  (ι : K ≃ₐ[F] K) (hι : ι ≠ 1)

theorem census (he : Extends ι) (h : ∀ i, Doubled K (marks i)) :
    Census ι hι := by
  have hh := primeFiber_card_mul_of_uniform B K (marks 0) 1 2 (h 0)
  let n := Fintype.card (PrimeFiber B K (marks 0))
  have hd : Module.finrank B K = 2*n := by unfold n; omega
  have aux (A L : Type) [Field A] [Field L] [NumberField A] [NumberField L] [Algebra A L] :
      Module.finrank ℚ A * Module.finrank A L = Module.finrank ℚ L :=
    Module.finrank_mul_finrank ℚ A L
  have hb := aux B K
  have hf := Module.finrank_mul_finrank ℚ F K
  rw [degree_B,hd] at hb
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F K] at hf
  constructor
  · intro P
    let v := P.under (𝓞 B)
    exact (base_lower v).trans (primeFiber_norm_le B K v ⟨P,rfl⟩)
  refine ⟨n,by omega,?_⟩
  let I := Σ i, PrimeFiber B K (marks i)
  let f : I → DirectDebit.Prime K := fun i => i.2.val
  have hi : Function.Injective f := by
    rintro ⟨i,P⟩ ⟨j,Q⟩ h'
    have hz : P.1 = Q.1 := h'
    have hij : marks i = marks j := by rw [← P.2,← Q.2,hz]
    obtain rfl := marks_inj hij
    exact congrArg (Sigma.mk i) (Subtype.ext hz)
  have hc (i : Fin 2) : Fintype.card (PrimeFiber B K (marks i)) = n := by
    have := primeFiber_card_mul_of_uniform B K (marks i) 1 2 (h i)
    omega
  have hq (i : I) : DirectDebit.norm (f i) = 729 := by
    change Debit.norm i.2.val = 729
    rw [doubled_norm K (h i.1),norm_marks]
    rfl
  have hm := moved_count ι hι f hi hq (fun i => moved ι he i.1 i.2)
  unfold I at hm
  rw [Fintype.card_sigma] at hm
  simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hm
  omega

end

end UnitDistance.BinaryTower.ProfileDirect
