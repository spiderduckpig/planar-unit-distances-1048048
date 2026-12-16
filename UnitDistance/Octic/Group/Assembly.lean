module

public import UnitDistance.Octic.Group.Correction
public import UnitDistance.Octic.Group.Detect
public import UnitDistance.Octic.Group.Quotient
public import UnitDistance.Octic.Group.Cubics
public import UnitDistance.Octic.Group.Quadratics

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# A test group for every choice of lifts of the octic columns

The only information used about a completed local generator is its
elementary image. Higher terms are retained in the correction map.
-/

noncomputable section
namespace UnitDistance.Octic.Test.Table
open Sqrt241.Magnus

def certificate : Cert where
  inputs := inputs
  label := label
  row := row
  inv := LinearMap.pi inv
  third := LinearMap.pi third
  hrow := row_eq
  hinv i := funext (inverse i)
  hl i j := funext fun k => (products j i k).1
  hr i j := funext fun k => (products j i k).2
  dy := coverDy
  tame := coverTame
  cyc := coverCyc
  cross i j k := funext (cross i j k)

variable (X : Pattern M) (hX : X.map (fun x => x.first) = inputs)

abbrev d := certificate.data X
abbrev dy (i : Fin 2) := certificate.seed X hX i

include hX in
theorem first_p (i : Fin 2) : (X.p i).first = inputs.p i :=
  congrArg (fun v : Pattern V => v.p i) hX

include hX in
theorem first_a (i : Fin 2) (j : Fin 4) : (X.a i j).first = inputs.a i j :=
  congrArg (fun v : Pattern V => v.a i j) hX

theorem second_vanish (i : Fin 2) (j : Fin 5) (y : U) (hy : y ∈ (d X).S) :
    second i j y = 0 := vanish (second i j) row (second_row i j) y hy

def probes (i : Fin 2) : (dy X hX i).Probes where
  a j := dyadic i j.succ
  p := dyadic i 0
  b j := second i j.succ
  r := second i 0
  c := slot i
  aa j k := by
    change dyadic i k.succ (X.a i j).first = _
    rw [first_a X hX]
    exact dy_a i j k
  ap j := by
    change dyadic i j.succ (X.p i).first = _
    rw [first_p X hX]
    exact dy_ap i j
  pp := by
    change dyadic i 0 (X.p i).first = _
    rw [first_p X hX]
    exact dy_pp i
  bb j k := by
    change second i k.succ (quadraticBracket (X.p i).first (X.a i j).first) = _
    rw [first_p X hX, first_a X hX]
    exact dy_b i j k
  br j := by
    change second i j.succ (squareTensor (X.p i).first) = _
    rw [first_p X hX]
    exact dy_br i j
  rr := by
    change second i 0 (squareTensor (X.p i).first) = _
    rw [first_p X hX]
    exact dy_rr i
  bs j := second_vanish X i j.succ
  rs := second_vanish X i 0
  cc j k := by
    change third (slot i k)
      (bracket (X.p i).first (quadraticBracket (X.p i).first (X.a i j).first)) = _
    rw [first_p X hX,first_a X hX]
    exact cubes i j k

def maps : ∀ j, Fox.LocalGroup j →* (d X).Q
  | .inl i => (dy X hX i).frame.hom
  | .inr (.inl i) => Word.elementary (fun k => (d X).q (X.t i k))
      (certificate.tame_sq X hX i) (certificate.tame_comm X hX i)
  | .inr (.inr i) => Word.elementary (fun _ : Fin 1 => (d X).q (X.c i))
      (fun _ => certificate.cyclic_sq X hX i) (fun _ _ => Commute.refl _)

include hX

theorem detected : Fox.Detected (maps X hX) where
  dyadic i := (dy X hX i).detected (probes X hX i)
  tame i := by
    apply detects_elementary (d X) (X.t i) (certificate.tame_sq X hX i)
      (certificate.tame_comm X hX i) (tame i)
    intro j k
    have ht : (X.t i j).first = inputs.t i j := congrArg (fun v : Pattern V => v.t i j) hX
    rw [ht]
    exact tame_t i j k
  cyclic i := by
    apply detects_elementary (d X) (fun _ : Fin 1 => X.c i)
      (fun _ => certificate.cyclic_sq X hX i) (fun _ _ => Commute.refl _) (fun _ => cyclic i)
    intro j k
    have hc : (X.c i).first = inputs.c i := congrArg (fun v : Pattern V => v.c i) hX
    rw [hc,ite_eq_left (Subsingleton.elim j k)]
    exact cyclic_c i

theorem maps_gen (j : Fox.Index) (k : Fin (Fox.arity j)) :
    maps X hX j (Fox.localGen j k) = (d X).q (X.val j k) := by
  rcases j with i | i | i
  · change Fin 5 at k
    fin_cases k
    · exact (dy X hX i).frame.fn_phi
    · exact (dy X hX i).frame.fn_X 0
    · exact (dy X hX i).frame.fn_X 1
    · exact (dy X hX i).frame.fn_X 2
    · exact (dy X hX i).frame.fn_X 3
  · exact Word.elementary_gen (fun k => (d X).q (X.t i k))
      (certificate.tame_sq X hX i) (certificate.tame_comm X hX i) k
  · exact Word.elementary_gen (fun _ : Fin 1 => (d X).q (X.c i))
      (fun _ => certificate.cyclic_sq X hX i) (fun _ _ => Commute.refl _) k

end UnitDistance.Octic.Test.Table
