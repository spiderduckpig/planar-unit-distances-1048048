module

public import UnitDistance.BinaryTower.MarkStageDegree
public import UnitDistance.BinaryTower.MarkStageRefine
public import UnitDistance.BinaryTower.MarkStageDifferentKernel
public import UnitDistance.BinaryTower.DirectReduction

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! The finite-quotient criterion over the degree-eighteen base.
Generation and filtration prices remain explicit inputs. The two marks
are controlled by one squared Frobenius relation each. -/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical NumberField
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open Direct (B)
open DirectRelations (Support d)
open DirectRelations.Eleven (Γ Omega χ)

attribute [local instance] finite galois number

def conjugation : Lift := (lift_exists base_place).some

theorem off (i : Fin 2) : marks i ∉ Support := by
  rintro ⟨j,he⟩
  have hn : 27 = Ramification.norms j := (norm_marks i).symm.trans
    ((congrArg (fun v : Debit.Prime B => Debit.norm v) he.symm).trans (norm_dyads j))
  exact (by decide : ∀ k, 27 ≠ Ramification.norms k) j hn

def markedFrob (i : Fin 2) : Γ := frob (marks i) (off i)

variable (U : OpenNormalSubgroup Γ)

theorem doubled {x : field U} (hx : x^2 = -1) (i : Fin 2)
    (hs : projection U (markedFrob i) ^ 2 = 1) :
    ProfileSix.Doubled (field U) (marks i) := by
  intro P
  exact exact_indices (marks i) P.1 (primeFiber_liesOver B (field U) _ P)
    (congrArg (fun n : ℕ => n % 4) (norm_marks i) |>.trans (by decide)) hx
    (ef_le_two U (marks i) (off i) hs P)

structure Conditions (C : Lift) : Prop where
  stable : ∀ g ∈ U, C.σ g ∈ U
  minus : Keeps U 0
  units : ∀ i, Keeps U (slot i)
  marks : ∀ i, projection U (markedFrob i) ^ 2 = 1
  dyads : ∀ i, Factors (projection U) i

/-- Pass from a possibly infinite quotient with the prescribed relations
to a stable finite quotient. Only the five signs need to survive in U. -/
theorem conditions_of_quotient {H : Type} [Group H] (ρ : Γ →* H)
    (C : Lift) (hk : ρ.ker ≤ (U : Subgroup Γ))
    (hσ : ∀ x ∈ ρ.ker, C.σ x ∈ ρ.ker)
    (hm : ∀ i, ρ (markedFrob i) ^ 2 = 1)
    (hd : ∀ i, Factors ρ i)
    (hi : Keeps U 0) (hw : ∀ i, Keeps U (slot i)) :
    Conditions (C.refineKernel U) C := by
  have h := C.refine_above U hk hσ
  exact ⟨C.refine_stable U, C.refine_keeps U hi,
    fun i => C.refine_keeps U (hw i),
    fun i => keep_square ρ _ h _ (hm i),
    fun i => keep_break ρ _ h (DirectRelations.dyads i) (hd i)⟩

theorem arithmetic {C : Lift} (h : Conditions U C)
    {u : Fin 9 → Gal(field U/B)} (hu : Subgroup.closure (Set.range u) = ⊤)
    {n L : ℕ} (a : DirectGrowth.Rows Gal(field U/B) n L) :
    Arithmetic (field U) n := by
  obtain ⟨x,hx⟩ := imaginary U h.minus
  exact ⟨C.stable U h.stable,⟨x,hx⟩,units U h.units,
    fun i => doubled U hx i (h.marks i),
    different_of_factors (field U).val (projection U) (fixes U) h.dyads,
    ⟨u,hu⟩,L,⟨a⟩⟩

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
