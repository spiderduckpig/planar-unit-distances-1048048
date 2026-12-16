module

public import Mathlib.RingTheory.Henselian
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
In a Henselian local ring with maximal ideal (2), principal units have
representatives 1 + 2a + 4b modulo squares. The first digit ranges over
the residue field and the second ranges over its Artin–Schreier quotient.
-/

noncomputable section
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open IsLocalRing Polynomial

def artinSchreierMap {k : Type} [Field k] (h : (2 : k) = 0) : k →+ k where
  toFun x := x ^ 2 + x
  map_zero' := by simp
  map_add' x y := by linear_combination x * y * h

theorem artinSchreier_bound {k : Type} [Field k] [Finite k] (h : (2 : k) = 0) :
    Nat.card (k ⧸ (artinSchreierMap h).range) ≤ 2 := by
  classical
  let f := artinSchreierMap h
  change f.range.index ≤ 2
  rw [AddSubgroup.index_range]
  have hk (x : f.ker) : (x : k) = 0 ∨ (x : k) = -1 := by
    have he : (x : k) ^ 2 + x = 0 := x.property
    rw [sq] at he
    have hh : (x : k) * (x + 1 : k) = 0 := by simpa only [mul_add, mul_one] using he
    exact (mul_eq_zero.mp hh).imp_right eq_neg_of_add_eq_zero_left
  let g : f.ker → Fin 2 := fun x => if (x : k) = 0 then 0 else 1
  have hi : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    rcases hk x with hx | hx <;> rcases hk y with hy | hy <;> simp_all [g]
  simpa using Nat.card_le_card_of_injective g hi

variable {S : Type} [CommRing S] [IsLocalRing S]
  [HenselianRing S (maximalIdeal S)]

theorem lift_artinSchreier (h : (2 : ResidueField S) = 0)
    (c : S) (t : ResidueField S) (ht : t ^ 2 + t = residue S c) :
    ∃ z : S, z ^ 2 + z = c := by
  obtain ⟨a, ha⟩ := residue_surjective t
  let f := (X ^ 2 + X - C c : S[X])
  have hm : f.Monic := by
    apply Monic.sub_of_left
    · apply Monic.add_of_left (monic_X_pow _)
      simp
    · exact lt_of_le_of_lt degree_C_le
        (by rw [degree_add_eq_left_of_degree_lt (by simp)]; simp)
  have hr : f.eval a ∈ maximalIdeal S := by
    rw [← residue_eq_zero_iff]
    simp [f, ha, ht]
  have hs : IsUnit (Ideal.Quotient.mk (maximalIdeal S) (f.derivative.eval a)) := by
    change IsUnit (residue S (f.derivative.eval a))
    have h' : (1 : ResidueField S) + 1 = 0 := by rw [one_add_one_eq_two, h]
    simp [f, h']
  obtain ⟨z, hz, _⟩ := HenselianRing.is_henselian f hm a hr hs
  exact ⟨z, by simpa [f, IsRoot.def, sub_eq_zero] using hz⟩

theorem principal_unit_reps [Finite (ResidueField S)]
    (hm : maximalIdeal S = Ideal.span {(2 : S)}) :
    ∃ (I : Type) (_ : Finite I) (p : I → S),
      Nat.card I ≤ Nat.card (ResidueField S) * 2 ∧
      ∀ u : S, residue S u = 1 → ∃ i z, u = p i * z ^ 2 := by
  let k := ResidueField S
  let r := residue S
  have h : (2 : k) = 0 := by
    rw [← map_ofNat r, residue_eq_zero_iff, hm]
    exact Ideal.mem_span_singleton_self _
  let f := artinSchreierMap h
  let Q := k ⧸ f.range
  let q := QuotientAddGroup.mk' f.range
  choose s hs using (residue_surjective (R := S))
  choose t ht using (QuotientAddGroup.mk'_surjective f.range)
  let p : k × Q → S := fun i => 1 + 2 * s i.1 + 4 * s (t i.2)
  refine ⟨k × Q, inferInstance, p, ?_, ?_⟩
  · rw [Nat.card_prod]
    exact Nat.mul_le_mul_left _ (artinSchreier_bound h)
  intro u hu
  have hd (x : S) (hx : r x = 0) : ∃ y : S, x = 2 * y := by
    have hh := (residue_eq_zero_iff _).mp hx
    rw [hm, Ideal.mem_span_singleton] at hh
    exact hh
  obtain ⟨a, ha⟩ := hd (u - 1) (by rw [map_sub, map_one, show r u = 1 from hu, sub_self])
  obtain ⟨b, hb⟩ := hd (a - s (r a)) (by rw [map_sub, show r (s (r a)) = r a from hs _, sub_self])
  let i : k × Q := (r a, q (r b))
  let w := p i
  have hw : r w = 1 := by
    have h4 : (4 : k) = 0 := by linear_combination 2 * h
    have h2r : r 2 = 0 := (map_ofNat r 2).trans h
    have h4r : r 4 = 0 := (map_ofNat r 4).trans h4
    simp only [w, p, map_add, map_mul, map_one, h2r, h4r, zero_mul, add_zero]
  have hw' : IsUnit w := (residue_ne_zero_iff_isUnit w).mp (hw.trans_ne one_ne_zero)
  obtain ⟨c, hc⟩ := (show w ∣ b - s (t i.2) from hw'.dvd)
  have hq : q (r b) = q (t i.2) := (ht i.2).symm
  obtain ⟨y, hy⟩ := QuotientAddGroup.eq_iff_sub_mem.mp hq
  have hy' : y ^ 2 + y = residue S c := by
    have he := congrArg r hc
    rw [map_sub, map_mul, hw, one_mul, show r (s (t i.2)) = t i.2 from hs _] at he
    exact hy.trans he
  obtain ⟨z, hz⟩ := lift_artinSchreier h c y hy'
  refine ⟨i, 1 + 2 * z, ?_⟩
  have he : u - w = 4 * (b - s (t i.2)) := by
    change u - (1 + 2 * s (r a) + 4 * s (t i.2)) = _
    linear_combination ha + 2 * hb
  rw [hc, ← hz] at he
  change u = w * _
  linear_combination he

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
