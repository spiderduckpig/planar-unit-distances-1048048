-- Adapted from verification/Exact84a.lean in the same project, 424e6b52.
module

public import UnitDistance.BinaryTower.ProfileSix.Target
public import UnitDistance.Counting

@[expose] public section

/-!
# The Erdős unit distance exponent in real coordinates

Identify the complex plane with pairs of real coordinates. The distance
below uses the square root formula explicitly. Count non-diagonal elements
of the symmetric square, take the maximum at each fixed size and then form
the real limsup of logarithmic ratios. The only input about the construction
is `UnitDistance.BinaryTower.ProfileSix.Target`.
-/
open Filter
open scoped Classical
noncomputable section
namespace UnitDistance.BinaryTower.ProfileSix.Exponent

abbrev Point := ℝ × ℝ
def xy : ℂ ↪ Point := Complex.equivRealProd.toEmbedding

def euclidean (a b : Point) : ℝ :=
  Real.sqrt ((a.1 - b.1)^2 + (a.2 - b.2)^2)

theorem metric (z w : ℂ) : euclidean (xy z) (xy w) = dist z w :=
  (Complex.dist_eq_re_im z w).symm

def pairs (P : Finset Point) : Finset (Sym2 Point) :=
  P.sym2.filter fun p => ¬p.IsDiag ∧
    Sym2.lift ⟨fun a b : Point => euclidean a b = 1, by
      intro a b
      have hs : (a.1 - b.1)^2 + (a.2 - b.2)^2 =
          (b.1 - a.1)^2 + (b.2 - a.2)^2 := by ring
      simp only [euclidean, hs]⟩ p

def orders (U : Finset ℂ) : Finset (ℂ × ℂ) :=
  (U ×ˢ U).filter fun e => dist e.1 e.2 = 1

theorem mem_orders {U : Finset ℂ} {a b : ℂ} :
    (a,b) ∈ orders U ↔ a ∈ U ∧ b ∈ U ∧ dist a b = 1 := by
  simp [orders, and_assoc]

theorem mem_pairs {U : Finset ℂ} {a b : ℂ} :
    Sym2.mk (xy a) (xy b) ∈ pairs (U.map xy) ↔ a ∈ U ∧ b ∈ U ∧ dist a b = 1 := by
  simp only [pairs, Finset.mem_filter, Finset.mk_mem_sym2_iff, Finset.mem_map',
    Sym2.mk_isDiag_iff, Sym2.lift_mk, metric, xy.injective.eq_iff]
  constructor
  · tauto
  · rintro ⟨ha, hb, hd⟩
    refine ⟨⟨ha,hb⟩, ?_, hd⟩
    intro hab
    subst b
    simp at hd

theorem two_orders (U : Finset ℂ) :
    (orders U).card = 2 * (pairs (U.map xy)).card := by
  let forget : ℂ × ℂ → Sym2 Point := fun e => Sym2.mk (xy e.1) (xy e.2)
  have into : Set.MapsTo forget (orders U) (pairs (U.map xy)) := by
    rintro ⟨a,b⟩ h
    exact mem_pairs.mpr (mem_orders.mp h)
  have fiber : ∀ p ∈ pairs (U.map xy),
      ({e ∈ orders U | forget e = p}).card = 2 := by
    intro p
    induction p using Sym2.inductionOn with
    | hf a b =>
      intro hp
      have h := Finset.mk_mem_sym2_iff.mp (Finset.mem_filter.mp hp).1
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp h.1
      obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp h.2
      obtain ⟨hx,hy,hd⟩ := mem_pairs.mp hp
      have hxy : x ≠ y := by
        intro he
        subst y
        simp at hd
      have eq : {e ∈ orders U | forget e = Sym2.mk (xy x) (xy y)} =
          {(x,y),(y,x)} := by
        ext ⟨s,t⟩
        simp only [Finset.mem_filter, mem_orders, forget,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro he
          have q := (Sym2.mk_eq_mk_iff (p := (xy s,xy t)) (q := (xy x,xy y))).mp he.2
          simpa only [Prod.swap_prod_mk, Prod.mk.injEq, xy.injective.eq_iff] using q
        · rintro (he | he) <;> cases he
          · exact ⟨⟨hx,hy,hd⟩, rfl⟩
          · exact ⟨⟨hy,hx,(dist_comm _ _).trans hd⟩, Sym2.eq_swap⟩
      rw [eq]
      simp [hxy]
  rw [Finset.card_eq_sum_card_fiberwise into, Finset.sum_congr rfl fiber]
  simp [Nat.mul_comm]

def counts (n : ℕ) : Set ℕ :=
  {k | ∃ P : Finset Point, P.card = n ∧ (pairs P).card = k}

def u (n : ℕ) : ℕ := sSup (counts n)

theorem counts_nonempty (n : ℕ) : (counts n).Nonempty := by
  let f : ℕ ↪ Point := ⟨fun k => (k,0), by
    intro a b h
    have he : (a : ℝ) = (b : ℝ) := congrArg Prod.fst h
    exact_mod_cast he⟩
  exact ⟨_, (Finset.range n).map f, by simp, rfl⟩

theorem counts_bounded (n : ℕ) : n^2 ∈ upperBounds (counts n) := by
  rintro k ⟨P,rfl,rfl⟩
  apply le_trans (Finset.card_filter_le _ _)
  rw [Finset.card_sym2, Nat.choose_two_right]
  cases h : P.card with
  | zero => norm_num
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have hh : (m+1+1)*(m+1) ≤ 2*(m+1)^2 := by nlinarith
    omega

theorem attained (n : ℕ) : ∃ P : Finset Point, P.card = n ∧ (pairs P).card = u n :=
  Nat.sSup_mem (counts_nonempty n) ⟨_, counts_bounded n⟩

theorem at_most (P : Finset Point) : (pairs P).card ≤ u P.card :=
  le_csSup ⟨_,counts_bounded P.card⟩ (show (pairs P).card ∈ counts P.card from ⟨P,rfl,rfl⟩)

theorem u_le (n : ℕ) : u n ≤ n^2 :=
  csSup_le (counts_nonempty n) (counts_bounded n)

def slope (n : ℕ) : ℝ := Real.log (u n : ℝ) / Real.log (n : ℝ)

theorem bounded : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) slope := by
  apply isBoundedUnder_of_eventually_le (a := (2 : ℝ))
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have h : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  apply (div_le_iff₀ (Real.log_pos h)).mpr
  by_cases hu : u n = 0
  · rw [hu, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by norm_num) (Real.log_pos h).le
  · have hp : 0 < (u n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hu
    have hm : (u n : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast u_le n
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hp hm

theorem as_written (h : Target) :
    ∃ P : ℕ → Finset Point,
      Tendsto (fun j => (P j).card) atTop atTop ∧
      Tendsto (fun j => ((pairs (P j)).card : ℝ) /
        ((P j).card : ℝ) ^ (1.04641 : ℝ)) atTop atTop := by
  obtain ⟨U,hs,hr⟩ := h
  refine ⟨fun j => (U j).map xy, by simpa only [Finset.card_map] using hs, ?_⟩
  have he : exponent = 1.04641 := by norm_num [exponent]
  have hc (W : Finset ℂ) : ((orders W).card : ℝ) / 2 =
      ((pairs (W.map xy)).card : ℝ) := by
    rw [two_orders]
    push_cast
    ring
  change Tendsto (fun j => ((orders (U j)).card : ℝ) / 2 /
    ((U j).card : ℝ) ^ exponent) atTop atTop at hr
  simpa only [Finset.card_map, he, hc] using hr

/-- Arbitrarily large sizes with arbitrarily large multiples of the power. -/
theorem frequent_max (h : Target) (A : ℝ) :
    ∃ᶠ n : ℕ in atTop, 1 < (n : ℝ) ∧
      A * (n : ℝ) ^ (1.04641 : ℝ) < (u n : ℝ) := by
  obtain ⟨P,hs,hr⟩ := as_written h
  rw [frequently_atTop]
  intro k
  obtain ⟨j,hk,h₂,hA⟩ :=
    ((hs.eventually (eventually_ge_atTop k)).and
     ((hs.eventually (eventually_ge_atTop (2 : ℕ))).and
      (hr.eventually (eventually_gt_atTop A)))).exists
  let n := (P j).card
  have hn : 1 < (n : ℝ) := by
    exact_mod_cast (show 1 < n from h₂)
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans hn) (1.04641 : ℝ)
  have hu : ((pairs (P j)).card : ℝ) ≤ (u n : ℝ) := by
    exact_mod_cast (at_most (P j))
  exact ⟨n, hk, hn, ((lt_div_iff₀ hp).mp hA).trans_le hu⟩

/-- The real limsup in problem 84a. -/
theorem lower_bound (h : Target) :
    (1.04641 : ℝ) ≤
      limsup (fun n : ℕ => Real.log (u n : ℝ) / Real.log (n : ℝ)) atTop := by
  apply le_limsup_of_frequently_le _ bounded
  refine (frequent_max h 1).mono ?_
  rintro n ⟨hn, hu⟩
  rw [one_mul] at hu
  have hpos : 0 < (n : ℝ) := zero_lt_one.trans hn
  have hp := Real.rpow_pos_of_pos hpos (1.04641 : ℝ)
  have hl := Real.log_le_log hp hu.le
  rw [Real.log_rpow hpos] at hl
  exact (le_div_iff₀ (Real.log_pos hn)).mpr hl

end UnitDistance.BinaryTower.ProfileSix.Exponent
