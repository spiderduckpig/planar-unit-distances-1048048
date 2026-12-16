module

public import UnitDistance.BinaryTower.DirectSignature
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

@[expose] public section

/-! A simple size bound for ordinary square classes from Dirichlet's theorem and cyclic torsion. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

namespace Square
open NumberField.Units

variable (K : Type) [Field K]
abbrev classes := (𝓞 K)ˣ ⧸ (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range

def project : (𝓞 K)ˣ →* classes K := QuotientGroup.mk' _

theorem sq_project (a : (𝓞 K)ˣ) : project K a * project K a = 1 := by
  rw [← map_mul]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact ⟨a,sq a⟩

theorem square {a : (𝓞 K)ˣ} (h : project K a = 1) : IsSquare a := by
  obtain ⟨b,hb⟩ := (QuotientGroup.eq_one_iff a
    (N:=(powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range)).mp h
  change b^2 = a at hb
  exact ⟨b,by rw [← hb,sq]⟩

theorem bit {G : Type} [CommGroup G] (x : G) (hx : x*x = 1) (m : ℤ) :
    ∃ b : Bool, (if b then x else 1) = x ^ m := by
  have h (t : ℤ) : x ^ (2*t) = 1 := by
    rw [_root_.zpow_mul,show (2:ℤ) = (↑(2:ℕ):ℤ) from rfl,zpow_natCast,sq,hx,one_zpow]
  rcases Int.even_or_odd m with ⟨t,rfl⟩|⟨t,rfl⟩
  · exact ⟨false,by rw [← two_mul,h]; rfl⟩
  · exact ⟨true,by rw [zpow_add,h,zpow_one,_root_.one_mul]; rfl⟩

theorem parity (a : (𝓞 K)ˣ) (m : ℤ) :
    ∃ b : Bool, (if b then project K a else 1) = project K a ^ m :=
  bit (project K a) (sq_project K a) m

variable [NumberField K]

abbrev codes := Bool × (Fin (rank K) → Bool)

theorem cover : ∃ f : codes K → classes K, Function.Surjective f := by
  obtain ⟨ζ,hζ⟩ := IsCyclic.exists_generator (α:=torsion K)
  refine ⟨fun c => (if c.1 then project K ζ.val else 1) *
    ∏ i, (if c.2 i then project K (fundSystem K i) else 1),?_⟩
  intro y
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective
    (powMonoidHom 2 : (𝓞 K)ˣ →* (𝓞 K)ˣ).range y
  change project K u = y at hu
  obtain ⟨⟨t,e⟩,he,_⟩ := exist_unique_eq_mul_prod K u
  obtain ⟨n,hn⟩ := hζ t
  obtain ⟨b,hb⟩ := parity K ζ.val n
  choose c hc using fun i => parity K (fundSystem K i) (e i)
  refine ⟨(b,c),?_⟩
  rw [← hu,he]
  change (if b then project K ζ.val else 1) *
    (∏ i, (if c i then project K (fundSystem K i) else 1)) =
      project K (t.val * ∏ i, (fundSystem K i)^e i)
  rw [hb,← hn,Subgroup.coe_zpow,map_mul,map_zpow,map_prod]
  simp only [map_zpow,hc]

instance finite_classes : Finite (classes K) := by
  obtain ⟨f,hf⟩ := cover K
  exact Finite.of_surjective f hf

theorem card_upper : Nat.card (classes K) ≤ 2 * 2^(rank K) := by
  obtain ⟨f,hf⟩ := cover K
  have h := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_eq_fintype_card (α:=codes K),Fintype.card_prod,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin] at h
  exact h

theorem upper_A : Nat.card (classes A) ≤ 32 := by
  have h := card_upper A
  rw [rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,signature_A.1,signature_A.2] at h
  exact h

theorem upper_B : Nat.card (classes B) ≤ 512 := by
  have h := card_upper B
  rw [rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,signature_B,
    IsTotallyComplex.nrRealPlaces_eq_zero] at h
  exact h

end Square

end

end UnitDistance.BinaryTower.Direct
