module

public import UnitDistance.BinaryTower.DirectPolynomial
public import UnitDistance.BinaryTower.Unroll

@[expose] public section

/-! A 46-bit dictionary for normalized coefficients through length
nine. The queries and recurrence are exactly Trace.Raw.step. -/
namespace UnitDistance.BinaryTower.DirectCode.Wide
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace (Poly Block)
open Trace.Raw

structure Entry where
  a : ℕ
  b : ℕ
  n : ℕ
  result : Block
  tab : ℕ
  path : ℕ

def Entry.value (e : Entry) := Block.read e.result 46

inductive Tree where
  | tip (e : Entry)
  | fork (pivot : ℕ) (l r : Tree)

def address (a b n : ℕ) := (a * 134217728 + b) * 11 + n

def Tree.find (a b n : ℕ) : Tree → Option Entry
  | .tip e => if e.a = a ∧ e.b = b ∧ e.n = n then some e else none
  | .fork k l r =>
    if address a b n < k then l.find a b n else r.find a b n

def Tree.every (P : Entry → Bool) : Tree → Bool
  | .tip e => P e
  | .fork _ l r => l.every P && r.every P

def Tree.get (T : Tree) (a b n : ℕ) : Option Poly :=
  match base a b n with
  | some p => some p
  | none => (T.find a b n).map Entry.value

def Entry.check (get : Query) (e : Entry) : Bool :=
  match step get e.a e.b e.n with
  | none => false
  | some q => DirectCode.matchesUsing DirectCode.label41 (q ++ e.value) e.tab e.path

def Correct (T : Tree) := T.every (Entry.check T.get) = true

theorem Tree.join {l r : Tree} {P : Entry → Bool} (k : ℕ)
    (hl : l.every P = true) (hr : r.every P = true) :
    (fork k l r).every P = true := by simp only [every, hl, hr, Bool.and_self]

theorem Tree.found {a b n : ℕ} {T : Tree} {P : Entry → Bool} {e : Entry}
    (h : T.every P = true) (hf : T.find a b n = some e) :
    e.a = a ∧ e.b = b ∧ e.n = n ∧ P e = true := by
  induction T with
  | tip u =>
    simp only [every] at h
    simp only [find] at hf
    split at hf
    next he => cases hf; exact ⟨he.1,he.2.1,he.2.2,h⟩
    next => contradiction
  | fork k l r il ir =>
    simp only [every, Bool.and_eq_true] at h
    rw [find] at hf
    split at hf
    · exact il h.1 hf
    · exact ir h.2 hf

theorem Correct.equation {T : Tree} (h : Correct T) {a b n : ℕ} {p : Poly}
    (hg : T.get a b n = some p) :
    base a b n = some p ∨
      (base a b n = none ∧ ∃ q, step T.get a b n = some q ∧ EqualModTwo q p) := by
  unfold Tree.get at hg
  cases hb : base a b n with
  | some v => simp [hb] at hg; exact .inl (by rw [hg])
  | none =>
    simp only [hb] at hg
    obtain ⟨e,he,rfl⟩ := Option.map_eq_some_iff.mp hg
    obtain ⟨rfl,rfl,rfl, hc⟩ := Tree.found h he
    unfold Entry.check at hc
    cases hs : step T.get e.a e.b e.n with
    | none => simp [hs] at hc
    | some q =>
      simp only [hs] at hc
      refine .inr ⟨rfl,q,rfl,?_⟩
      intro A _ twice f
      have hz := DirectCode.matches_sound twice f hc
      rw [List.map_append,List.sum_append] at hz
      rw [← add_zero (q.map f).sum, ← twice (e.value.map f).sum, ← add_assoc, hz, zero_add]

end UnitDistance.BinaryTower.DirectCode.Wide
