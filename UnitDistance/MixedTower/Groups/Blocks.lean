module

public import UnitDistance.MixedTower.Groups.Family
public import UnitDistance.Octic.Short.Losses

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # The filtered sum of the eleven local Fox kernels -/

noncomputable section
namespace UnitDistance.MixedTower.Groups.Blocks
open GroupAugmentation Octic.Short


abbrev Words := ∀ j : Index, Fin (arity j) → FreeGroup Letters
abbrev Rows (P : Type) [Group P] := ∀ j : Index, Fin (arity j) → R P
abbrev Edges (P : Type) [Group P] := Letters → R P

variable {P : Type} [Group P] (g : Letters → P) (w : Words)

def gen (j : Index) (i : Fin (arity j)) := FreeGroup.lift g (w j i)

def totalAlg : Rows P →ₗ[R P] Edges P where
  toFun x := ∑ j, foxSubstitutionAlgebra K P g (w j) (x j)
  map_add' x y := by simp only [Pi.add_apply,map_add,Finset.sum_add_distrib]
  map_smul' a x := by simp only [Pi.smul_apply,map_smul,Finset.smul_sum,RingHom.id_apply]

def total : Rows P →ₗ[K] Edges P := (totalAlg g w).restrictScalars K

theorem total_eq (x : Rows P) :
    total g w x = ∑ j, foxSubstitution K P g (w j) (x j) := rfl

theorem total_smul (a : R P) (x : Rows P) :
    total g w (a • x) = a • total g w x := map_smul (totalAlg g w) _ _

def J (P : Type) [Group P] (n : ℕ) : Submodule K (Rows P) where
  carrier := {x | ∀ i : Fin 3, x (tame i) ∈ coefficientPower K P (n-1)}
  add_mem' hx hy i := Submodule.add_mem _ (hx i) (hy i)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' a x hx i := Submodule.smul_mem _ a (hx i)

variable [Finite P]

def source (n : ℕ) : Submodule K (Rows P) :=
  Submodule.pi Set.univ (fun j => foxKernelPower P (gen g w j) n)

def target (n : ℕ) : Submodule K (Edges P) := foxKernelPower P g n

theorem mem_source (n : ℕ) (x : Rows P) :
    x ∈ source g w n ↔ ∀ j : Index, x j ∈ foxKernelPower P (gen g w j) n := by
  simp [source,Submodule.mem_pi]

theorem mem_succ (n : ℕ) (x : Rows P) :
    x ∈ source g w (n+1) ↔ ∀ j : Index,
      (∀ i, x j i ∈ Fil P n) ∧ foxMap K P (gen g w j) (x j) = 0 := by
  rw [mem_source]
  simp only [foxKernelPower,shiftedFoxCoefficientPower,Nat.add_sub_cancel,
    Submodule.mem_inf,mem_coefficientPower,LinearMap.mem_ker]

theorem decreasing : Antitone (source g w) := by
  intro m n h x hx
  rw [mem_source] at hx ⊢
  exact fun j => ⟨shiftedFoxCoefficientPower_antitone P h (hx j).1,(hx j).2⟩

theorem test_le (n : ℕ) : source g w n ≤ J P n := by
  intro x hx i
  exact (((mem_source g w n x).mp hx) (tame i)).1

theorem filtered (n : ℕ) : (source g w n).map (total g w) ≤ target g n := by
  rintro _ ⟨x,hx,rfl⟩
  rw [total_eq]
  apply Submodule.sum_mem
  intro j _
  have h := (mem_source g w _ _).mp hx j
  exact ⟨foxSubstitution_filtered K P g (w j) (n-1) ⟨_,h.1,rfl⟩,
    foxSubstitution_kernel_le K P g (w j) ⟨_,h.2,rfl⟩⟩

theorem onto (hspan : (foxMap K P g).ker = ⨆ j, globalFoxBlock P g (w j)) :
    (source g w 0).map (total g w) = target g 0 := by
  refine le_antisymm (filtered g w 0) ?_
  rw [target,foxKernelPower,shiftedFoxCoefficientPower_zero,top_inf_eq,hspan]
  refine iSup_le fun j => ?_
  rintro _ ⟨y,hy,rfl⟩
  refine ⟨Pi.single j y, ?_, ?_⟩
  · apply (mem_source g w 0 _).mpr
    intro k
    rw [foxKernelPower,shiftedFoxCoefficientPower_zero,top_inf_eq]
    by_cases hk : k = j
    · subst k
      rw [Pi.single_eq_same]
      exact hy
    · rw [Pi.single_eq_of_ne hk]
      exact Submodule.zero_mem _
  · rw [total_eq,Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb,map_zero]
    · simp

theorem source_end (hp : IsPGroup 2 P) : source g w (Nat.card P+1) = ⊥ := by
  apply bot_unique
  intro x hx
  change x = 0
  funext j
  have h := (((mem_source g w _ x).mp hx) j).1
  rw [shiftedFoxCoefficientPower_nilpotent P hp _ le_rfl] at h
  exact h

theorem target_end (hp : IsPGroup 2 P) : target g (Nat.card P+1) = ⊥ := by
  rw [target,foxKernelPower,shiftedFoxCoefficientPower_nilpotent P hp _ le_rfl,bot_inf_eq]

abbrev Exact := Savings.Exact (source g w) (J P) (total g w) P
theorem source_smul {n m : ℕ} {y : Rows P} (hy : y ∈ source g w (n+1))
    {x : R P} (hx : x ∈ Fil P m) : x • y ∈ source g w (m+n+1) := by
  rw [mem_succ] at hy ⊢
  intro j
  refine ⟨fun i => mul_mem_add K P hx ((hy j).1 i), ?_⟩
  change (∑ i, (x*y j i) * letter (gen g w j i)) = 0
  simp only [mul_assoc,← Finset.mul_sum]
  change x * foxMap K P (gen g w j) (y j) = 0
  rw [(hy j).2,mul_zero]

theorem cost_le (hp : IsPGroup 2 P) (hg : Subgroup.closure (Set.range g) = ⊤)
    (hspan : (foxMap K P g).ker = ⨆ j, globalFoxBlock P g (w j))
    (a : Exact g w)
    (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let h := Polynomial.eval₂ (Nat.castRingHom ℝ) t (hilbertPolynomial P)
    1 - (1-11*t)*h ≤ FilteredHilbert.value K (Rows P) (source g w) (Nat.card P+1) t -
      t^2 * (1-(t/(1+t))^4) * h := by
  let : Module.Finite K (R P) := Module.Finite.of_basis (MonoidAlgebra.basis P K)
  have hN := power_card_eq_bot P 2 hp
  have hN' : Fil P (Nat.card P+1) = ⊥ :=
    bot_unique ((power_succ_le _ _ _).trans hN.le)
  have h₁ := Savings.estimate _ _ (J P) _ (decreasing g w) (test_le g w)
    (onto g w hspan) _ (source_end g w hp) (target_end g hp) ht ht'
  have h₂ := Savings.Exact.bound hN' (decreasing g w) (source_end g w hp) ht a
  have h₃ := series_mono (Nat.card P+1) _ ht (a := fun _ => 0)
    (Savings.L_nonneg _ _ _ _ (decreasing g w) (test_le g w) (filtered g w))
  rw [show series (Nat.card P+1) t (fun _ => 0) = 0 by simp [series]] at h₃
  have h := (h₁.trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr ht') h₃))).trans
    (sub_le_sub le_rfl h₂)
  unfold target at h
  rw [value_foxKernel P g hg hp t, Graded.full_H,
    FilteredHilbert.value_extend K (R P) (Fil P) (Nat.card P) hN hN' t,
    ← hilbertPolynomial_eval] at h
  simpa only [Letters,Fintype.card_fin,Nat.cast_ofNat] using h

end UnitDistance.MixedTower.Groups.Blocks
