module

public import UnitDistance.BinaryTower.DirectFamily

@[expose] public section

/-! Pass from the rational projected mass to the real finite-level cost.
The last term of the finite cost is included by monotonicity and a limit.
No convergence assumption is needed on any tower of groups. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Filter Finset SixGrowth
open scoped Topology

theorem endpoint (P : Plan) {d : ℕ → ℝ} {r : ℕ → ℕ} {C : ℚ}
    (hd : Monotone d) (hr : ∀ n, d n ≤ r n)
    (hb : ∀ n, Filtered.mass P.t n r ≤ C) (M : ℕ) :
    weighted P M d ≤ (C:ℝ) := by
  let t : ℝ := P.t
  have hp : 0 < t := (Rat.cast_pos (K:=ℝ)).mpr P.pos
  have hl : t < 1 := by unfold t; exact_mod_cast P.lt
  have he (N : ℕ) (hn : M ≤ N) :
      weighted P M d ≤ (1-t)*(∑ i ∈ range N, t^i*d i) + t^N*d M := by
    induction N,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ N hn ih =>
      rw [sum_range_succ,pow_succ]
      have hh := mul_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (pow_nonneg hp.le N))
        (sub_nonneg.mpr (hd hn))
      exact ih.trans (by linarith only [hh])
  have hh : ∀ᶠ n : ℕ in atTop, weighted P M d ≤ (C:ℝ) + t^n*d M := by
    filter_upwards [eventually_ge_atTop M] with n hn
    apply (he n hn).trans
    apply add_le_add_left
    have hu := (Rat.cast_le (K:=ℝ)).mpr (hb n)
    unfold Filtered.mass at hu
    push_cast at hu
    apply le_trans _ hu
    exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hr i) (pow_nonneg hp.le _))) (sub_nonneg.mpr hl.le)
  have ht : Tendsto (fun n : ℕ => (C:ℝ)+t^n*d M) atTop (𝓝 (C:ℝ)) := by
    simpa using (tendsto_const_nhds (x:=(C:ℝ))).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hl).mul_const (d M))
  exact ge_of_tendsto ht hh

theorem increasing {V : Type} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {W : ℕ → Submodule k V} (h : Antitone W) (U : Submodule k V) :
    Monotone (seen W U) := by
  intro m n hmn
  have hi := Submodule.finrank_mono
    (show U ⊓ W n ≤ U ⊓ W m from inf_le_inf_left _ (h hmn))
  have hr := Nat.cast_le (α:=ℝ) |>.mpr hi
  linarith only [seen_rank W U n,seen_rank W U m,hr]

end UnitDistance.BinaryTower.DirectGrowth
