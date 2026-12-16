module

public import UnitDistance.BinaryTower.DirectBasisB

@[expose] public section

/-! The involution fixes precisely the 32 classes from the smaller field. -/
namespace UnitDistance.BinaryTower.Direct
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open NumberField Polynomial
noncomputable section

namespace Square
open Descent

def conjUnit : (𝓞 B)ˣ →* (𝓞 B)ˣ := Units.map c.toMonoidHom

theorem up_down (u : (𝓞 B)ˣ) : up (down u) = u * conjUnit u := Units.ext (norm_mul u.val)

theorem fixed_iff (u : (𝓞 B)ˣ) :
    project B (conjUnit u) = project B u ↔ project A (down u) = 1 := by
  constructor
  · intro h
    have he : project B (up (down u)) = project B (up 1) := by
      rw [up_down,map_mul,h,sq_project,map_one,map_one]
    exact (up_inj he).trans (map_one _)
  intro h
  have he : project B (up (down u)) = 1 := kill_sq ((square A h).map up)
  rw [up_down,map_mul] at he
  have aux {G : Type} [CommGroup G] {x y : G} (h : x * y = x * x) : y = x :=
    mul_left_cancel h
  exact aux (he.trans (sq_project B u).symm)

theorem fixed_bits {u : (𝓞 B)ˣ} {s : BitsA} {t : BitsN} (h : wordB (s,t) = project B u) :
    project B (conjUnit u) = project B u ↔ t = ∅ := by
  rw [fixed_iff,← down_eq h,down_repr]
  have he : word unitA ∅ = 1 := Finset.prod_empty
  rw [← he,basisA.injective.eq_iff,Finset.map_eq_empty]

def invariants : Set (classes B) :=
  {x | ∃ u, project B u = x ∧ project B (conjUnit u) = project B u}

theorem fixed_image : invariants = Set.range (fun s => wordB (s,∅)) := by
  ext x
  constructor
  · rintro ⟨u,rfl,h⟩
    obtain ⟨⟨s,t⟩,he⟩ := basisB.surjective (project B u)
    have ht := (fixed_bits he).mp h
    exact ⟨s,ht ▸ he⟩
  · rintro ⟨s,rfl⟩
    exact ⟨reprB (s,∅),rfl,(fixed_bits (s:=s) (t:=∅) rfl).mpr rfl⟩

theorem fixed_count : Nat.card invariants = 32 := by
  rw [fixed_image,Nat.card_range_of_injective (show Function.Injective (fun s => wordB (s,∅))
      from fun _ _ h => congrArg Prod.fst (basisB.injective h)),
    Nat.card_eq_fintype_card,Fintype.card_finset,Fintype.card_fin]
  decide

end Square

end

end UnitDistance.BinaryTower.Direct
