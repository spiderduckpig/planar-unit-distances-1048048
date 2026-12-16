module

public import UnitDistance.BinaryTower.CoinFiveFoxTensor
public import UnitDistance.BinaryTower.CyclingRing

@[expose] public section

/-! The label rows generate the images of all consequences of the
crossed equations, including after scalar extension. No truncation
rows have to be added. -/
namespace UnitDistance.BinaryTower.Presentation.CoinFox
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open GroupAugmentation
open DirectGrowth.ExtendField (Vec rows)
open DirectCode (Fox)
variable {M V I : Type} [Field M] [Algebra k M] [Group V]
open Cycling (Ext expand coeR expand_single D letters constraints equation)
variable {d n H : ℕ} {C : Cut}

abbrev T (d n : ℕ) := Tr (Fin (d+2)) n
abbrev y (d n : ℕ) := Y (Fin (d+2)) n

def drop (d : ℕ) (C : Cut) (n H : ℕ) : T d n →ₐ[k] D d C n H :=
  descend (trunc (Fin (d+2)) n) (project (constraints d C n H))
    (fun _ h => vanishes _ (.inl h))

theorem drop_y (d : ℕ) (C : Cut) (n H : ℕ) (i : Fin (d+2)) :
    drop d C n H (y d n i) = letters d C n H i := rfl

theorem drop_onto (d : ℕ) (C : Cut) (n H : ℕ) : Function.Surjective (drop d C n H) := by
  intro x
  obtain ⟨z,rfl⟩ := onto (constraints d C n H) x
  exact ⟨project (trunc _ n) z,rfl⟩

def labels (C : Cut) (H : ℕ) (f : T d n → Vec M V) : Submodule (A M V) (Vec M V) :=
  Submodule.span (A M V) {z | ∃ s j m, label C n j m ∧ z = f (equation d (y d n) H n s j m)}

def ev (φ : Ext M (D d C n H) →ₐ[M] A M V) : T d n →ₐ[k] A M V :=
  ((φ.restrictScalars k).comp (coeR M _)).comp (drop d C n H)

variable (φ : Ext M (D d C n H) →ₐ[M] A M V)
    (f : T d n →ₗ[k] Vec M V)
    (hf : ∀ a b, f (a*b) = ev φ a • f b + augmentation M V (ev φ b) • f a)

include hf in
theorem drop_kernel (x : T d n) (hx : drop d C n H x = 0) :
    f x ∈ labels C H f := by
  let q := project (trunc (Fin (d+2)) n)
  obtain ⟨z,rfl⟩ := onto (trunc (Fin (d+2)) n) x
  have hz : z ∈ ideal (constraints d C n H) := (kernel _).mp hx
  change f (q z) ∈ labels C H f
  clear hx
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,r,b,hr,rfl⟩ := hz
    have he : ev φ (q r) = 0 := by
      change φ (coeR M _ (project (constraints d C n H) r)) = 0
      rw [vanishes _ hr,map_zero,map_zero]
    have h : f (q r) ∈ labels C H f := by
      rcases hr with hr|⟨s,j,m,h,rfl⟩
      · rw [show q r = 0 from vanishes (trunc _ n) hr,map_zero]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨s,j,m,h,congrArg f (Cycling.map_eq d q.toRingHom X s j m)⟩
    rw [map_mul q,map_mul q,hf,hf,map_mul (ev φ),he,mul_zero,zero_smul,map_zero,zero_smul,add_zero,zero_add]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.smul_mem _ _ h)
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [map_add,map_add]; exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [map_smul,map_smul]
    exact Submodule.smul_of_tower_mem _ c ha

include hf in
theorem labels_kernel (x : Ext M (T d n)) (hx : expand M (drop d C n H) x = 0) :
    extend M f x ∈ labels C H f :=
  extend_kernel _ (drop_onto d C n H) f ((labels C H f).restrictScalars M)
    (drop_kernel φ f hf) x hx

include hf in
theorem labels_mul (a b : Ext M (T d n)) :
    extend M f (a*b) = φ (expand M (drop d C n H) a) • extend M f b +
      augmentation M V (φ (expand M (drop d C n H) b)) • extend M f a :=
  extend_mul (φ.comp (expand M (drop d C n H))) f hf a b

end
end UnitDistance.BinaryTower.Presentation.CoinFox
