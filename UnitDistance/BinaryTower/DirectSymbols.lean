module

public import UnitDistance.BinaryTower.DirectColumn
public import UnitDistance.BinaryTower.DirectRawValue

@[expose] public section

/-! Leading products after taking associated graded. The seven
consecutive classes are followed by their 21 brackets in reverse
lexicographic order. Thirteen cubic and fourteen quartic factors follow. -/
namespace UnitDistance.BinaryTower.DirectCode.Symbols
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace.Raw.Code

abbrev Word := List ℕ
abbrev Poly := List Word
abbrev Factors := List Word

def bracket : Word → Poly
  | [] => []
  | [a] => [[a]]
  | a::b::l =>
    let p := bracket (b::l)
    (p.map (a :: ·)) ++ (p.map (· ++ [a]))

def multiply (p q : Poly) := p.flatMap fun x => q.map (x ++ ·)

def product : Factors → Poly
  | [] => [[]]
  | x::xs => multiply (bracket x) (product xs)

/-- In a leading or tied mask, an alternating four-letter word
encodes the restricted square of its initial bracket. Shorter products
in a certificate keep their ordinary right-normed interpretation. -/
def squareCode (w : Word) : Bool :=
  decide (w.length = 4 ∧ w.take 2 = w.drop 2)

theorem squareSize {w : Word} (h : squareCode w = true) :
    (w.take 2).length + (w.take 2).length = w.length := by
  simp only [squareCode,decide_eq_true_eq] at h
  simp only [List.length_take,h.1] <;> decide

def atomPoly (w : Word) : Poly :=
  if squareCode w then multiply (bracket (w.take 2)) (bracket (w.take 2)) else bracket w

def atomProduct : Factors → Poly
  | [] => [[]]
  | x::xs => multiply (atomPoly x) (atomProduct xs)

def repeated : Word → Bool
  | [] | [_] => false
  | a::b::l => a == b || repeated (b::l)

def clears : ℕ → Poly → Bool
  | 0, l => l.isEmpty
  | _+1, [] => true
  | n+1, a::l =>
    if repeated a then clears n l else decide (a ∈ l) && clears n (l.erase a)

def ranks (a : ℕ) := if a < 7 ∨ 28 ≤ a then a else 34-a

def pairTable : List Word := [
  [5,6],[4,6],[4,5],[3,6],[3,5],[3,4],[2,6],[2,5],[2,4],[2,3],
  [1,6],[1,5],[1,4],[1,3],[1,2],[0,6],[0,5],[0,4],[0,3],[0,2],[0,1],
  [5,1,0],[4,1,0],[2,5,1],[2,4,1],[4,2,1],[3,2,4],[4,3,5],
  [5,3,2],[2,0,39],[1,39,38],[5,2,1],[3,1,0],[2,1,3],
  [3,1,38,39],[3,1,2,3],[1,0,1,3],[2,3,0,1],[0,38,35,36],[1,39,36,37],[4,2,39,0],[4,2,3,4],[2,1,2,4],[3,4,1,2],[2,0,37,38],
  [1,3,1,3],[2,4,2,4],[39,37,34,35]]

def factor (a : ℕ) : Word := if a < 7 then [a] else (pairTable[a-7]?).getD []
def factors (l : Word) := l.map factor
def key (l : Word) : ℕ := (l.map (fun i => 2^i)).sum
def ordered (l : Word) : Bool :=
  decide (l.Pairwise (· > ·)) && l.all fun i => decide (i < 55)
def size (r : Factors) : ℕ := (r.map List.length).sum

/-- The encoded start includes the bias of seven. -/
def chartStart (i : ℕ) := min 16 (([6,7,9,8,10,11,10,13,13,15,13,15,16,15,16][i]?).getD 7)

/-- A single period 40 represents both dyads, including the
negative chart digits of the higher brackets. -/
def index (_f i a : ℕ) : ℕ := (a + 40 - chartStart i) % 40

def localHead (f : ℕ) (q : Identity) :=
  q.head.map fun w => (letters w).map (index f q.tag)

def highest (q : Identity) : Word :=
  ((q.mask.filter (fun a => decide (28 ≤ a))).reverse ++
    ((q.mask.filter (fun a => decide (7 ≤ a ∧ a < 28))).map ranks)) ++
    (q.mask.filter (fun a => decide (a < 7))).reverse

structure Certificate where
  number : ℕ
  tied : List Word
  small : List Factors

def expansion (c : Certificate) (q : Identity) (f : ℕ) : Poly :=
  localHead f q ++ atomProduct (factors (highest q)) ++
    (c.tied.flatMap fun m => atomProduct (factors m)) ++ (c.small.flatMap product)

def valid (c : Certificate) (q : Identity) (f : ℕ) : Bool :=
  let top := highest q
  let p := expansion c q f
  q.supports f && ordered top &&
    decide (size (factors top) + degree q.tag = q.start) &&
    ((localHead f q).all fun w => w.all fun i => decide (i < 40)) &&
    (c.tied.all fun m => ordered m && decide (size (factors m) + degree q.tag = q.start ∧
      m.length = top.length ∧ key m < key top)) &&
    (c.small.all fun r =>
      decide (size r + degree q.tag = q.start ∧ r.length < top.length) &&
      r.all fun a => decide (a ≠ []) && a.all fun i => decide (i < 7)) &&
    clears p.length p

def Realized (f : ℕ) (L : List Row) : Prop :=
  ∀ x ∈ L, ∀ m ∈ x.2.2.2, ∃ (q : Identity) (c : Certificate),
    q.check rules = true ∧ valid c q f = true ∧
    column q.tag = x.1 ∧ degree q.tag = x.2.2.1 ∧
      q.start+x.2.1 ≤ q.limit+1 ∧ q.mask = m

end UnitDistance.BinaryTower.DirectCode.Symbols
