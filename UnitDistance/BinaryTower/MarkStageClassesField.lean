module

public import UnitDistance.BinaryTower.MarkStageClassesDigit
public import UnitDistance.MixedTower.Base.Labels.Completion

@[expose] public section

/-!
A field square class is specified by the parity of its valuation,
a first residue digit and an Artin–Schreier class.
-/

noncomputable section
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open ValuationTheory.DiscreteValuationField
open scoped Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace DyadicClasses
variable {K : Type} [Field K]

abbrev Classes (K : Type) [Field K] :=
  Kˣ ⧸ (powMonoidHom 2 : Kˣ →* Kˣ).range

def proj : Kˣ →* Classes K := QuotientGroup.mk' _

theorem proj_sq (x : Kˣ) : proj x ^ 2 = 1 := by
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩

def value (a : K) : Classes K :=
  if h : a ≠ 0 then proj (Units.mk0 a h) else 1

theorem value_square (u : Kˣ) (a z : K) (he : (u : K) = a * z ^ 2) :
    value a = proj u := by
  have ha : a ≠ 0 := by intro h; exact u.ne_zero (by simp [he, h])
  have hz : z ≠ 0 := by intro h; exact u.ne_zero (by simp [he, h])
  have hu : u = Units.mk0 a ha * (Units.mk0 z hz) ^ 2 := by
    ext
    rw [Units.val_mul, Units.val_pow_eq_pow_val]
    exact he
  rw [value, dite_eq_left ha, hu, map_mul, map_pow, proj_sq]
  exact (_root_.mul_one (proj (Units.mk0 a ha))).symm

theorem parity_aux {G : Type} [CommGroup G] (x : G) (hx : x ^ 2 = 1) (n : ℤ) :
    ∃ b : Bool, (if b then x else 1) = x ^ n := by
  have h (z : ℤ) : x ^ (2 * z) = 1 := by
    rw [_root_.zpow_mul, show (2 : ℤ) = ↑(2 : ℕ) from rfl, zpow_natCast, hx, one_zpow]
  rcases Int.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨false, by rw [← two_mul, h]; rfl⟩
  · exact ⟨true, by rw [zpow_add, h, zpow_one, _root_.one_mul]; rfl⟩

theorem parity (u : Kˣ) (n : ℤ) :
    ∃ b : Bool, (if b then proj u else 1) = proj (u ^ n) := by
  rw [map_zpow]
  exact parity_aux (proj u) (proj_sq u) n

variable (F : CompleteDVF.{0, 0} K)

theorem uniformizer_part (π : Kˣ) (hπ : F.valuation.IsUniformizer (π : K)) (x : Kˣ) :
    ∃ n : ℤ, F.valuation (↑(x / π ^ n) : K) = 1 := by
  let z := Units.map F.valuation.toMonoidHom x
  have hz : z ∈ F.valuation.valueGroup := by
    apply MonoidWithZeroHom.mem_valueGroup
    exact ⟨(x : K), rfl⟩
  rw [hπ.zpowers_eq_valueGroup, Subgroup.mem_zpowers_iff] at hz
  obtain ⟨n, hn⟩ := hz
  have he : F.valuation (↑(π ^ n) : K) = F.valuation (x : K) := by
    change ↑(Units.map F.valuation.toMonoidHom (π ^ n)) = (z : F.ValueGroup)
    rw [map_zpow]
    have hp : Units.map F.valuation.toMonoidHom π =
        Units.mk0 (F.valuation (π : K)) hπ.val_ne_zero := Units.ext rfl
    rw [hp, hn]
  refine ⟨n, ?_⟩
  rw [Units.val_div_eq_div_val, map_div₀, he, div_self (by simp)]

theorem count (h₂ : F.valuation.IsUniformizer 2)
    (m : ℕ) (hc : Nat.card F.residueField = 2 * m + 2) :
    Finite (Classes K) ∧ Nat.card (Classes K) ≤ 4 * Nat.card F.residueField := by
  let : Finite F.residueField := Nat.finite_of_card_ne_zero (by rw [hc]; omega)
  let : Fintype F.residueField := Fintype.ofFinite _
  have hπ : F.valuation.IsUniformizer ((2 : F.valuationSubring) : K) := by
    change F.valuation.IsUniformizer (F.valuation.valuationSubring.subtype 2)
    rw [map_ofNat]
    exact h₂
  let : HenselianRing F.valuationSubring F.maximalIdeal := F.henselianRing
  obtain ⟨I, hI, p, hp, hrep⟩ := principal_unit_reps (F.maximalIdeal_eq_span_uniformizer hπ)
  let π : Kˣ := Units.mk0 2 (by
    intro h
    exact h₂.val_ne_zero (by rw [h, map_zero]))
  let g : Bool × I → Classes K := fun c =>
    (if c.1 then proj π else 1) * value (p c.2 : K)
  have hs : Function.Surjective g := by
    intro a
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (powMonoidHom 2 : Kˣ →* Kˣ).range a
    change proj x = a at hx
    obtain ⟨n, hn⟩ := uniformizer_part F π h₂ x
    obtain ⟨b, hb⟩ := parity π n
    let u := x / π ^ n
    let w : F.valuationSubring := ⟨(u : K), hn.le⟩
    have hr : F.residueMap w ≠ 0 := by
      rw [ne_eq, F.residue_eq_zero_iff, F.mem_maximalIdeal_iff]
      exact hn.not_lt
    have hw : F.residueMap (w ^ (2 * m + 1)) = 1 := by
      rw [map_pow]
      have he := FiniteField.pow_card_sub_one_eq_one (F.residueMap w) hr
      rw [← Nat.card_eq_fintype_card, hc] at he
      exact he
    obtain ⟨i, z, hz⟩ := hrep _ hw
    have he : (↑(u ^ (2 * m + 1)) : K) = (p i : K) * (z : K) ^ 2 := by
      rw [Units.val_pow_eq_pow_val]
      exact congrArg Subtype.val hz
    have hv := value_square _ _ _ he
    rw [map_pow, pow_succ, pow_mul, proj_sq, one_pow, _root_.one_mul] at hv
    refine ⟨(b, i), ?_⟩
    change (if b then proj π else 1) * value (p i : K) = a
    rw [hb, hv, ← map_mul, show π ^ n * u = x by unfold u; exact mul_div_cancel _ _, hx]
  refine ⟨Finite.of_surjective g hs, (Nat.card_le_card_of_surjective g hs).trans ?_⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  change Nat.card I ≤ Nat.card F.residueField * 2 at hp
  omega

end DyadicClasses
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
