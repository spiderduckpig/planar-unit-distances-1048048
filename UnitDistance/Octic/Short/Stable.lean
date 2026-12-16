module

public import UnitDistance.Octic.Short.Graded

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Subspaces preserved by contractions

A contraction killing a letter commutes with right multiplication by it,
so the property passes to both the kernel and the image. This allows us to
apply the rank argument successively, including to noncommuting letters.
-/

noncomputable section
namespace UnitDistance.Octic.Short
open GroupAugmentation

variable {P : Type} [Group P]

structure Probe (P : Type) [Group P] (d : ℕ) where
  φ : R P →ₗ[K] K
  kill : Fil P (d+1) ≤ LinearMap.ker φ

namespace Probe
variable {d e : ℕ} (p : Probe P d) {g : P}

def stable (E : Graded P) : Prop :=
  ∀ n, d ≤ n → ∀ x ∈ E.sub n, Contract.op p.φ x ∈ E.sub (n-d)

theorem full : p.stable (Graded.full P) :=
  fun n _ x hx => Contract.lower p.φ n d p.kill x hx

theorem zero_lt {a : R P} (h : d < e) (ha : a ∈ Fil P e) : p.φ a = 0 :=
  p.kill (power_antitone K P (by omega : d+1 ≤ e) ha)

theorem pass (hde : d ≤ e) (hg : letter g ∈ Fil P e) (h : p.φ (letter g) = 0) (x : R P) :
    Contract.op p.φ (x * letter g) = Contract.op p.φ x * letter g := by
  rw [Contract.translate_top p.φ p.kill g (power_antitone K P hde hg), h, zero_smul, add_zero]

variable {E : Graded P}

theorem stable_ann (hst : p.stable E) (hde : d ≤ e) (hg : letter g ∈ Fil P e)
    (h : p.φ (letter g) = 0) : p.stable (E.annihilator hg) := by
  intro n hn x hx
  rw [Graded.ann_mem] at hx ⊢
  refine ⟨hst n hn x hx.1, ?_⟩
  rw [← p.pass hde hg h, show n-d+e+1 = n+e+1-d by omega]
  exact Contract.lower p.φ _ d p.kill _ hx.2

theorem stable_times (hst : p.stable E) (hde : d ≤ e) (hg : letter g ∈ Fil P e)
    (h : p.φ (letter g) = 0) : p.stable (E.times hg) := by
  intro n hn x hx
  have hbottom (z : R P) (hz : z ∈ Fil P (n+1)) :
      Contract.op p.φ z ∈ (E.times hg).sub (n-d) := by
    apply (E.times hg).lo
    rw [show n-d+1 = n+1-d by omega]
    exact Contract.lower p.φ _ d p.kill _ hz
  by_cases hne : n < e
  · rw [Graded.times_low E hg n hne] at hx
    exact hbottom x hx
  obtain ⟨m,rfl⟩ : ∃ m, n = m+e := ⟨n-e,by omega⟩
  rw [Graded.times_sub] at hx
  obtain ⟨_,⟨y,hy,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add,rightMul_apply,p.pass hde hg h]
  refine Submodule.add_mem _ ?_ (hbottom z hz)
  by_cases hm : d ≤ m
  · rw [show m+e-d = m-d+e by omega]
    exact E.times_mem hg _ (hst m hm y hy)
  · apply (E.times hg).lo
    exact power_antitone K P (by omega : m+e-d+1 ≤ e) (mul_mem_left K P e _ _ hg)

theorem recover (hg : letter g ∈ Fil P d) (h : p.φ (letter g) = 1) (x : R P) :
    x = -(Contract.op p.φ x) * letter g +
      (Contract.op p.φ (x * letter g) - x * letter g) := by
  rw [Contract.translate_top p.φ p.kill g hg,h,one_smul,neg_mul,
    show x * delta K g = x * letter g + x by rw [letter,mul_sub,mul_one,sub_add_cancel]]
  abel

theorem recover_mod (hg : letter g ∈ Fil P d) (hd : 1 ≤ d)
    {n : ℕ} {x : R P} (hx : x ∈ (E.annihilator hg).sub n) :
    Contract.op p.φ (x * letter g) - x * letter g ∈ Fil P (n+1) := by
  have hprod := ((E.ann_mem hg n x).mp hx).2
  refine Submodule.sub_mem _ ?_ (power_antitone K P (by omega : n+1 ≤ n+d+1) hprod)
  rw [show n+1 = n+d+1-d by omega]
  exact Contract.lower p.φ _ d p.kill _ hprod

theorem ann_low (hg : letter g ∈ Fil P d) (h : p.φ (letter g) = 1)
    (n : ℕ) (hn : n < d) : (E.annihilator hg).dim n = 0 := by
  suffices he : (E.annihilator hg).sub n ≤ Fil P (n+1) by
    rw [Graded.dim,le_antisymm he ((E.annihilator hg).lo n),sub_self]
  intro x hx
  rw [p.recover hg h x]
  exact Submodule.add_mem _ (power_antitone K P (by omega : n+1 ≤ d) (mul_mem_left _ _ _ _ _ hg))
    (p.recover_mod hg (by omega) hx)

theorem ann_le_times (hst : p.stable E) (hd : 1 ≤ d) (hg : letter g ∈ Fil P d)
    (h : p.φ (letter g) = 1) (n : ℕ) :
    (E.annihilator hg).sub (n+d) ≤ (E.times hg).sub (n+d) := by
  intro x hx
  have hD := hst (n+d) (by omega) x ((E.ann_mem hg _ _).mp hx).1
  rw [Nat.add_sub_cancel] at hD
  rw [p.recover hg h x]
  exact Submodule.add_mem _ (E.times_mem hg n (Submodule.neg_mem _ hD))
    ((E.times hg).lo _ (p.recover_mod hg hd hx))

end Probe
end UnitDistance.Octic.Short
