module

public import UnitDistance.Octic.Short.Rank

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Separate exact and leading losses by projection at every cutoff

We use a filtration J on the source which only tests selected coordinates.
At degree n the exact loss is the graded rank seen on those coordinates.
Among the vectors invisible there, we count every leading cancellation.
The proof works with the actual spaces, so no compatible choices of lifts
or complements are necessary.
-/

noncomputable section
namespace UnitDistance.Octic.Short.Savings
open FilteredHilbert

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable (F : ℕ → Submodule K V) (G : ℕ → Submodule K W)
  (J : ℕ → Submodule K V) (T : V →ₗ[K] W)

def exactPart (n : ℕ) := F n ⊓ T.ker
def leading (n : ℕ) := F n ⊓ (G (n+1)).comap T
def extra (n : ℕ) := leading F G T n ⊓ J (n+1)

def D (n : ℕ) : ℝ := rd (exactPart F T n) - rd (exactPart F T n ⊓ J (n+1))
def L (n : ℕ) : ℝ := rd (extra F G J T n) - rd (F (n+1))

variable [FiniteDimensional K V] [FiniteDimensional K W]

theorem exact_le (n : ℕ) : exactPart F T n ≤ leading F G T n := by
  intro x hx
  have hz : T x = 0 := hx.2
  exact ⟨hx.1, show T x ∈ G (n+1) by rw [hz]; exact Submodule.zero_mem _⟩

theorem D_nonneg (n : ℕ) : 0 ≤ D F J T n := sub_nonneg.mpr (rd_mono inf_le_left)

theorem L_nonneg (hF : Antitone F) (hJ : ∀ n, F n ≤ J n)
    (hTG : ∀ n, (F n).map T ≤ G n) (n : ℕ) : 0 ≤ L F G J T n := by
  apply sub_nonneg.mpr
  apply rd_mono
  intro x hx
  exact ⟨⟨hF (Nat.le_succ n) hx, hTG _ ⟨x,hx,rfl⟩⟩,hJ _ hx⟩

theorem stage (hF : Antitone F) (hJ : ∀ n, F n ≤ J n)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (n : ℕ) :
    D F J T n + (1-t)*L F G J T n ≤
      rd (exactPart F T n) - t * rd (exactPart F T (n+1)) -
        (1-t)*(rd (F (n+1)) - rd (G (n+1))) := by
  have hle : exactPart F T (n+1) ≤ exactPart F T n ⊓ J (n+1) :=
    le_inf (inf_le_inf_right _ (hF (Nat.le_succ n))) (inf_le_left.trans (hJ _))
  have ha : D F J T n ≤ rd (exactPart F T n) - rd (exactPart F T (n+1)) :=
    sub_le_sub le_rfl (rd_mono hle)
  have he := exact_le F G T n
  have hb : D F J T n + rd (extra F G J T n) ≤ rd (leading F G T n) := by
    have hu := rd_mono (sup_le he (show extra F G J T n ≤ leading F G T n from inf_le_left))
    have hi := rd_sup (exactPart F T n) (extra F G J T n)
    have hh : exactPart F T n ⊓ extra F G J T n = exactPart F T n ⊓ J (n+1) := by
      rw [extra, ← inf_assoc, inf_eq_left.mpr he]
    rw [hh] at hi
    unfold D
    linarith
  have hc : rd (leading F G T n) ≤ rd (G (n+1)) + rd (exactPart F T n) := by
    have hm : (leading F G T n).map T ≤ G (n+1) := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    rw [← rd_map T (leading F G T n)]
    exact add_le_add (rd_mono hm) (rd_mono (show leading F G T n ⊓ T.ker ≤ exactPart F T n from inf_le_inf inf_le_left le_rfl))
  unfold L
  linarith only [mul_le_mul_of_nonneg_left ha ht,
    mul_le_mul_of_nonneg_left (hb.trans hc) (sub_nonneg.mpr ht')]

private theorem series_smul (N : ℕ) (t c : ℝ) (a : ℕ → ℝ) :
    series N t (fun n => c * a n) = c * series N t a := by
  simp only [series,Finset.mul_sum,mul_assoc]

theorem estimate (hF : Antitone F) (hJ : ∀ n, F n ≤ J n)
    (hT : (F 0).map T = G 0)
    (N : ℕ) (hFN : F N = ⊥) (hGN : G N = ⊥)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    value K W G N t ≤ value K V F N t -
      series N t (D F J T) - (1-t) * series N t (L F G J T) := by
  have hb := series_mono N t ht (stage F G J T hF hJ ht ht')
  rw [series_add,series_smul,series_sub,series_sub,series_smul,
    series_smul,series_sub] at hb
  have hz : ∀ n, N ≤ n → rd (exactPart F T n) = 0 := by
    intro n hn
    rw [exactPart,bot_unique ((hF hn).trans hFN.le), bot_inf_eq,rd_bot]
  have hshift := series_shift N t 1 (a := fun i => rd (exactPart F T i)) hz
  rw [pow_one] at hshift
  have hg := rd_map T (F 0)
  rw [hT] at hg
  have he : series 1 t (fun i => rd (exactPart F T i)) = rd (F 0) - rd (G 0) := by
    simp only [series,Finset.sum_range_one,pow_zero,mul_one,exactPart]
    linarith
  rw [he] at hshift
  rw [value_eq_cumulative K W G N hGN,value_eq_cumulative K V F N hFN]
  change rd (G 0) - (1-t) * series N t (fun n => rd (G (n+1))) ≤
    rd (F 0) - (1-t) * series N t (fun n => rd (F (n+1))) -
      series N t (D F J T) - (1-t) * series N t (L F G J T)
  linarith only [hb,hshift]

end UnitDistance.Octic.Short.Savings
