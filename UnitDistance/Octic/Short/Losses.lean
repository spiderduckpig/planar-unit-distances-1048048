module

public import UnitDistance.Octic.Short.Four
public import UnitDistance.Octic.Short.Three
public import UnitDistance.Octic.Short.Savings

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # From projected relations to the two numerical savings -/

noncomputable section
namespace UnitDistance.Octic.Short.Savings
open FilteredHilbert

variable {P V W : Type} [Group P] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (F : ℕ → Submodule K V) (G : ℕ → Submodule K W)
  (J : ℕ → Submodule K V) (T : V →ₗ[K] W)

structure Exact (P : Type) [Group P] where
  s : Four P
  m : R P →ₗ[K] V
  range : ∀ n, (Fil P n).map m ≤ exactPart F T (n+2)
  detect : ∀ n, Fil P n ⊓ (J (n+3)).comap m ≤ s.common.sub n

structure GradedRows (P : Type) [Group P] where
  s : Three P
  π : V →ₗ[K] R P
  ρ : V →ₗ[K] R P
  inside : ∀ n, F (n+2) ≤ extra F G J T (n+1)
  low : ∀ n, F (n+2) ≤ (Fil P (n+1)).comap π ⊓ (Fil P (n+1)).comap ρ
  first : ∀ n, s.both.sub n ≤
    (extra F G J T (n+1)).map π ⊔ Fil P (n+1)
  second : ∀ n, s.V.sub n ≤
    (extra F G J T (n+1) ⊓ (Fil P (n+1)).comap π).map ρ ⊔ Fil P (n+1)

variable [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K (R P)]
variable {F G J T}

theorem Exact.stage (a : Exact F J T P) (n : ℕ) :
    (Graded.full P).dim n - a.s.common.dim n ≤ D F J T (n+2) := by
  let X := exactPart F T (n+2)
  let Y := J (n+3)
  have h := rd_mono (sup_le_sup_right (a.range n) Y)
  have h₁ : rd ((Fil P n).map a.m ⊔ Y) - rd Y ≤ rd (X ⊔ Y) - rd Y :=
    sub_le_sub h le_rfl
  rw [rd_relative] at h₁
  have h₂ := rd_mono (a.detect n)
  change rd (Fil P n ⊓ Y.comap a.m) ≤ _ at h₂
  change (rd (Fil P n) - rd (Fil P (n+1))) - _ ≤ rd X - rd (X ⊓ Y)
  rw [Graded.dim]
  linarith [rd_sup X Y]

theorem GradedRows.stage (b : GradedRows F G J T P) (n : ℕ) :
    b.s.both.dim n + b.s.V.dim n ≤ L F G J T (n+1) := by
  let X := extra F G J T (n+1)
  let Y := Fil P (n+1)
  have h₁ : b.s.both.dim n ≤ rd (X.map b.π ⊔ Y) - rd Y :=
    sub_le_sub (rd_mono (b.first n)) le_rfl
  have h₂ : b.s.V.dim n ≤ rd ((X ⊓ Y.comap b.π).map b.ρ ⊔ Y) - rd Y :=
    sub_le_sub (rd_mono (b.second n)) le_rfl
  rw [rd_relative] at h₁ h₂
  have h₃ : F (n+2) ≤ (X ⊓ Y.comap b.π) ⊓ Y.comap b.ρ := by
    rw [inf_assoc]
    exact le_inf (b.inside n) (b.low n)
  change _ ≤ rd X - rd (F (n+2))
  linarith [rd_mono h₃]

variable {N : ℕ} (hN : Fil P N = ⊥) (hF : Antitone F) (hFN : F N = ⊥)
  {t : ℝ} (ht : 0 ≤ t)

include hN hF hFN ht

theorem Exact.bound (a : Exact F J T P) :
    t^2 * (1-(t/(1+t))^4) * (Graded.full P).H N t ≤ series N t (D F J T) := by
  refine (a.s.saving N hN t ht).trans ?_
  unfold Graded.H
  rw [← series_sub]
  refine series_shift_lower _ _ ht 2 ?_ (D_nonneg _ _ _) a.stage
  intro n hn
  rw [D,exactPart,bot_unique ((hF hn).trans hFN.le),bot_inf_eq,bot_inf_eq,sub_self]

theorem GradedRows.bound (b : GradedRows F G J T P) (hJ : ∀ n, F n ≤ J n)
    (hTG : ∀ n, (F n).map T ≤ G n) :
    Three.fraction t * (Graded.full P).H N t ≤ series N t (L F G J T) := by
  refine (b.s.saving hN ht).trans ?_
  unfold Graded.H
  rw [← series_add]
  have he := series_shift_lower N t (a := L F G J T) ht 1
    (by
      intro n hn
      have hz := bot_unique ((hF hn).trans hFN.le)
      have hz' := bot_unique ((hF (by omega : N ≤ n+1)).trans hFN.le)
      rw [L,extra,leading,hz,hz',bot_inf_eq,bot_inf_eq,sub_self])
    (L_nonneg _ _ _ _ hF hJ hTG) b.stage
  rwa [pow_one] at he

theorem combined (a : Exact F J T P) (b : GradedRows F G J T P)
    (hJ : ∀ n, F n ≤ J n) (hTG : ∀ n, (F n).map T ≤ G n)
    (hT : (F 0).map T = G 0) (hGN : G N = ⊥) (ht' : t ≤ 1) :
    value K W G N t ≤ value K V F N t -
      t^2 * (1-(t/(1+t))^4) * (Graded.full P).H N t -
      (1-t) * (Three.fraction t * (Graded.full P).H N t) := by
  refine (estimate F G J T hF hJ hT N hFN hGN ht ht').trans ?_
  exact sub_le_sub (sub_le_sub le_rfl (Exact.bound hN hF hFN ht a))
    (mul_le_mul_of_nonneg_left (GradedRows.bound hN hF hFN ht b hJ hTG) (sub_nonneg.mpr ht'))

end UnitDistance.Octic.Short.Savings
