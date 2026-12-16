module

public import UnitDistance.BinaryTower.DirectRules
public import UnitDistance.BinaryTower.DirectTable8
public import UnitDistance.BinaryTower.DirectTable10

@[expose] public section

namespace UnitDistance.BinaryTower.DirectCode
open DirectGrowth

/-- Consecutive pairs of place-specific templates share one local column. -/
def column (i : ℕ) := min i ((i+5)/2)

theorem column_le_tag (i : ℕ) : column i ≤ i := min_le_left _ _

def accepts (f : ℕ) (x : Row) (m : List ℕ) (q : Identity) : Bool :=
  decide (column q.tag = x.1 ∧ degree q.tag = x.2.2.1 ∧
    q.start + x.2.1 ≤ q.limit + 1 ∧ q.mask = m) && q.supports f

end UnitDistance.BinaryTower.DirectCode
