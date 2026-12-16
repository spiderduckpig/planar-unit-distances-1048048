module

public import UnitDistance.BinaryTower.JetFour
public import UnitDistance.BinaryTower.JetThreeRaw
public import UnitDistance.BinaryTower.WordPowers

/-! The three scale-four relations computed before reduction by the clock.
Cancellation takes place on the full ordered words in characteristic two. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

open Slope Slope.Weights
noncomputable section

namespace Quartic
open DirectGrowth.Jet (QuadOK square4 cubic4 quartic4)

open Trace.Raw Trace.Raw.Code

def cancel : List (List ℕ) → List (List ℕ)
  | [] => []
  | a::l =>
    let r := cancel l
    if a ∈ r then r.erase a else a::r

theorem square_words :
    ∀ w ∈ cancel ((raw 66 (2^4) 32 4).map letters), w ∈ square4 := by
  decide +kernel

theorem cubic_words :
    ∀ w ∈ cancel ((raw 226 (2^6) 112 4).map letters), w ∈ cubic4 := by
  decide +kernel

theorem quartic_words :
    ∀ w ∈ cancel ((raw 866 (2^8) 432 4).map letters), w ∈ quartic4 := by
  decide +kernel

variable {R : Type} [Ring R] [CharP R 2] {W : ℕ → AddSubgroup R} {x : ℕ → R}

theorem cancel_sum (f : List ℕ → R) (l : List (List ℕ)) :
    (l.map f).sum = ((cancel l).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,cancel]
    split
    next h =>
      have he : ((cancel l).map f).sum = f a + (((cancel l).erase a).map f).sum :=
        ((List.perm_cons_erase h).map f).sum_eq
      rw [he,← add_assoc,Slope.twice,zero_add]
    · rfl

theorem expansion (g : Weights W x) (i b d : ℕ) (hu : b < 2^32)
    (hd : rank (2^i) b < d) :
    ((cancel ((raw d (2^i) b 4).map letters)).map (word x)).sum -
      qc x (2^i) b ∈ W 5 := by
  have h := raw_value g i b 4 d hu hd
  rw [qc_value x (by positivity : 0 < (2:ℕ)^i),Cubic.decode] at h
  rw [← cancel_sum]
  exact h

end Quartic
end

end UnitDistance.BinaryTower.Presentation.Cycling
