module

public import UnitDistance.BinaryTower.CoinFiveCoverCut
public import UnitDistance.BinaryTower.DirectPush
public import UnitDistance.BinaryTower.DirectRowImage

@[expose] public section

/-!
Retain the first nine coordinates of a Fox row. The remaining two
valuation coordinates and the dummy coordinate are covered by three
stable row ranges.
-/

noncomputable section
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage

open SixGrowth GroupAugmentation
open DirectRelations.Eleven.Presentation (Stable)
local notation "k" => ZMod 2
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {G : Type} [Group G]

def trim (v : V G) : V G := fun i => if i.val < 9 then v i else 0

def spareCoord : Fin 3 → Fin 12 := ![9, 10, 11]

def spareRow (G : Type) [Group G] (i : Fin 3) : V G := Pi.single (spareCoord i) 1

def spare (G : Type) [Group G] : Submodule k (V G) :=
  ⨆ i, LinearMap.range (row (spareRow G i))

theorem single_mem_spare (i : Fin 3) (a : A k G) : Pi.single (spareCoord i) a ∈ spare G := by
  apply Submodule.mem_iSup_of_mem i
  refine ⟨a, ?_⟩
  funext j
  change a * spareRow G i j = _
  simp [spareRow, Pi.single_apply, mul_ite]

theorem mem_spare (v : V G) : v - trim v ∈ spare G := by
  have he : v - trim v =
      Pi.single (spareCoord 0) (v 9) + Pi.single (spareCoord 1) (v 10) +
        Pi.single (spareCoord 2) (v 11) := by
    funext i
    fin_cases i <;> norm_num [trim, spareCoord, Pi.single_apply, Fin.ext_iff]
  rw [he]
  exact (spare G).add_mem
    ((spare G).add_mem (single_mem_spare _ _) (single_mem_spare _ _)) (single_mem_spare _ _)

theorem dummy_mem : CoinFive.Cover.dummy G 11 ∈ spare G := by
  have he : CoinFive.Cover.dummy G 11 = Pi.single (Fin.last 11) 1 := by
    funext i
    cases i using Fin.lastCases with
    | last => rw [CoinFive.Cover.dummy, Fin.snoc_last, Pi.single_eq_same]
    | cast j => rw [CoinFive.Cover.dummy, Fin.snoc_castSucc, Pi.single_eq_of_ne j.castSucc_ne_last]
  rw [he]
  exact single_mem_spare (G := G) 2 1

theorem stable_of_cover {T : Submodule k (V G)} (h : CoinFive.Cover.Stable T) :
    Stable T := by
  rintro v hv _ ⟨a, rfl⟩
  exact h v hv a

theorem stable_spare : Stable (spare G) :=
  stable_of_cover (CoinFive.Cover.Stable.iSup fun i => CoinFive.Cover.stable_row (spareRow G i))

theorem stable_add (a b : Submodule k (V G)) (ha : Stable a) (hb : Stable b) :
    Stable (a ⊔ b) :=
  stable_of_cover ((CoinFive.Cover.stable_of_range ha).sup (CoinFive.Cover.stable_of_range hb))

theorem spare_cost [Fintype G] (P : Plan) (M : ℕ) :
    cost P (W G) (spare G) M ≤ 3 * (P.t : ℝ) * hilbert P G M := by
  simpa only [Nat.cast_ofNat, spare] using DirectGrowth.spare_price P (spareRow G) M

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
