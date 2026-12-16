module

public import UnitDistance.BinaryTower.DirectPeriod

@[expose] public section

/-! Shift every equation to a common list of f coordinates. Only the
letters in the target algebra are reduced periodically to first order.
The full equation still uses the twisted Frobenius shift. -/
namespace UnitDistance.BinaryTower.DirectCode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Slope Slope.Weights Trace.Raw
open Wide (datum)
noncomputable section

variable {A : Type} [Ring A] {x y : ℕ → A} {u : A} {f L B : ℕ}
open Trace.Raw.Code Symbols

variable {W : ℕ → AddSubgroup A}
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    {F : ℕ → AddSubgroup V}
variable {H : ℕ → AddSubgroup R} {D : Fox W F R}

structure Chart (D : Fox W F R) (H : ℕ → AddSubgroup R) (x : ℕ → A) (u : A)
    (L f : ℕ) : Prop where
  weight : Weights W x
  image : Weights H (D.ev ∘ x)
  large : 10 ≤ L
  dyad : f = 8 ∨ f = 10
  unit : u-1 ∈ W 1
  first : D.ev u-1 ∈ H 1
  twist : ∀ i, u*x i=x (i+f)*u
  vanish : ∀ i, available f i = true → ∀ k, D.ev (equation x L i k)=0

def origin (L f i k : ℕ) := L+(datum i).1+k+8*f
def loc (B L i h : ℕ) := B+7-h-L-(datum i).1

def primary (D : Fox W F R) (x : ℕ → A) (u : A) (B : ℕ) (q : Identity) :=
  D.ev (evaluate (flipAt x B) q.head) * D.ev u ^ 8

def coefficient (D : Fox W F R) (x : ℕ → A) (u : A) (B L f a : ℕ) :=
  D.ev (Code.read (flipAt x B) (left a)) * D.ev u ^ (loc B L (row a) (shift a)/f)

def other (D : Fox W F R) (x : ℕ → A) (u : A) (B L f a : ℕ) : V :=
  if right a = 1 then coefficient D x u B L f a •
    D.d (equation x L (row a) (loc B L (row a) (shift a)%f)) else 0

namespace Chart

variable (p : Chart D H x u L f)
include p

theorem far (i k : ℕ) : L+60 ≤ origin L f i k := by
  have := p.dyad
  unfold origin
  omega

theorem kill (B i : ℕ) (hi : available f i = true) (h : ℕ) :
    D.ev (placed x B L i h) = 0 := p.vanish i hi _

theorem cycle (i : ℕ) : (D.ev ∘ x) (i+f)-(D.ev ∘ x) i ∈ H 2 := by
  have hh := (H 2).sub_mem (p.image.mul p.first (p.image.letters i))
    (p.image.mul (p.image.letters (i+f)) p.first)
  have he := congrArg D.ev (p.twist i)
  rw [map_mul,map_mul] at he
  simp only [Function.comp_apply,sub_mul,mul_sub,one_mul,mul_one,he,
    sub_sub_sub_cancel_left] at hh
  exact hh

theorem squares (k : ℕ) : atScale (shiftLetters (D.ev ∘ x) k) L 0 2 = 0 := by
  have he := p.vanish 0 (available_zero p.dyad) k
  rw [equation,atScale,map_qc] at he
  exact he

theorem power_first (n : ℕ) : D.ev u ^ n-1 ∈ H 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hh := (H 1).add_mem ((H 1).add_mem
      (p.image.anti (by decide : 1 ≤ 1+1) (p.image.mul ih p.first)) ih) p.first
    rw [mul_sub,sub_mul,one_mul,mul_one,sub_add_cancel,sub_add_sub_cancel,← pow_succ] at hh
    exact hh

theorem power_zero (n : ℕ) : D.ev u ^ n ∈ H 0 := by
  simpa only [sub_add_cancel] using (H 0).add_mem
    (p.image.anti (by decide : 0 ≤ 1) (p.power_first n)) p.image.unit

theorem coeff (B a : ℕ) : coefficient D x u B L f a ∈ H (len (left a)) := by
  have he : D.ev (Code.read (flipAt x B) (left a)) =
      Code.read (flipAt (D.ev ∘ x) B) (left a) := by
    simp only [Code.read,map_list_prod,List.map_map]
    rfl
  rw [coefficient,he]
  exact p.image.mul (read_mem (flipped p.image B) _) (p.power_zero _)

variable [CharP A 2]

theorem reduced (B a : ℕ) (ha : available f (row a) = true) :
    D.lower x B L a = other D x u B L f a := by
  rw [Fox.lower,other]
  split
  · rw [as_placed,D.residue p.weight p.unit p.twist (p.vanish _ ha),← mul_smul]
    rfl
  rfl

theorem row_sum {q : Identity} (hc : q.check rules = true) (hs : q.supports f = true)
    (k : ℕ) :
    let b := origin L f q.tag k
    primary D x u b q • D.d (equation x L q.tag k) +
      (q.rest.map (other D x u b L f)).sum ∈ F q.limit := by
  let b := origin L f q.tag k
  have hB := p.far q.tag k
  have hh := D.rows p.weight p.large (B:=b) (by unfold b; omega) hc hs
    (fun i hi h _ => p.kill b i hi h)
  simp only [Identity.supports,Bool.and_eq_true,List.all_eq_true] at hs
  have hr : q.rest.map (D.lower x b L) = q.rest.map (other D x u b L f) :=
    List.map_congr_left (fun a ha => p.reduced b a (hs.2 _ ha))
  rw [hr,as_placed,show b+7-7-L-(datum q.tag).1=k+8*f by unfold b origin; omega,
    D.period p.weight p.unit p.twist (p.vanish _ hs.1),← mul_smul] at hh
  exact hh

end Chart
end

end UnitDistance.BinaryTower.DirectCode
