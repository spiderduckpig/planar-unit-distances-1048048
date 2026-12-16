module

public import UnitDistance.BinaryTower.DirectInjection

@[expose] public section

/-! All 512 unit square classes, with the action of the involution visible in coordinates. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

namespace Square

abbrev BitsA := Finset (Fin 5)
abbrev BitsN := Finset (Fin 4)

def reprB (p : BitsA × BitsN) : (𝓞 B)ˣ :=
  up (∏ i ∈ p.1, unitA i) * ∏ j ∈ p.2, unitB j

def wordB (p : BitsA × BitsN) := project B (reprB p)

theorem down_repr (s : BitsA) (t : BitsN) :
    project A (down (reprB (s,t))) = word unitA (t.map (Fin.succEmb 4)) := by
  change project A (down (up (∏ i ∈ s, unitA i) * ∏ j ∈ t, unitB j)) = _
  rw [map_mul,down_up,map_prod]
  simp only [down_unit]
  rw [map_mul,sq,map_mul,sq_project,word_eq,Finset.prod_map]
  have aux {G : Type} [CommGroup G] (x : G) : 1*x = x := _root_.one_mul x
  exact aux _

theorem word_inj : Function.Injective wordB := by
  rintro ⟨s,t⟩ ⟨s',t'⟩ h
  have hn := down_eq h
  rw [down_repr,down_repr] at hn
  have ht := Finset.map_injective _ (basisA.injective hn)
  subst t'
  change project B (up (∏ i ∈ s, unitA i) * ∏ j ∈ t, unitB j) =
    project B (up (∏ i ∈ s', unitA i) * ∏ j ∈ t, unitB j) at h
  rw [map_mul,map_mul] at h
  have aux {G : Type} [CommGroup G] {x y z : G} (e : x*z = y*z) : x = y :=
    mul_right_cancel e
  have he := up_inj (aux h)
  rw [← word_eq,← word_eq] at he
  exact Prod.ext (basisA.injective he) rfl

theorem basisB : Function.Bijective wordB := by
  apply bijective_of_bound word_inj
  rw [Nat.card_eq_fintype_card (α:=BitsA × BitsN),Fintype.card_prod,
    Fintype.card_finset,Fintype.card_finset,Fintype.card_fin,Fintype.card_fin]
  exact upper_B

theorem sizeB : Nat.card (classes B) = 512 := by
  rw [← Nat.card_congr (Equiv.ofBijective _ basisB),Nat.card_eq_fintype_card,
    Fintype.card_prod,Fintype.card_finset,Fintype.card_finset,Fintype.card_fin,Fintype.card_fin]
  decide

theorem repB (u : (𝓞 B)ˣ) : ∃ p, ∃ z : (𝓞 B)ˣ, u = z^2 * reprB p := by
  obtain ⟨p,hp⟩ := basisB.surjective (project B u)
  change project B (reprB p) = _ at hp
  obtain ⟨z,hz⟩ := square B (a:=u / reprB p) (by rw [_root_.map_div,hp,div_self'])
  exact ⟨p,z,(div_eq_iff_eq_mul.mp (hz.trans (sq z).symm))⟩

end Square

end

end UnitDistance.BinaryTower.Direct
