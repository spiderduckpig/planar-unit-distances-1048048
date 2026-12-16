module

public import UnitDistance.BinaryTower.DirectFiltered

@[expose] public section

/-! Push the identities through a left Fox derivative. A term having
a positive-length suffix drops out because its middle relation maps to
zero. This is where imposing the actual equations is essential. -/
namespace UnitDistance.BinaryTower.DirectCode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace (Poly)
open Trace.Raw Trace.Raw.Code Slope Slope.Weights
open Wide (datum center)
noncomputable section

variable {A : Type} [Ring A] {W : ℕ → AddSubgroup A} {x : ℕ → A} {B L : ℕ}

theorem terminal (v : ℕ) (hv : goodWord v = true) (hne : v ≠ 1) :
    1 ≤ len v := by
  by_contra! h
  exact hne ((word_ok hv).empty (by omega))

theorem listed {i : ℕ} (hi : i < 15) : 1 ≤ degree i ∧ degree i ≤ cap i := by
  have ha : (List.range 15).all (fun j => decide (1 ≤ degree j ∧ degree j ≤ cap j)) =
    true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp ha i (List.mem_range.mpr hi))

variable [CharP A 2]

theorem placed_mem (g : Weights W x) (hL : 10 ≤ L) (hB : L+30 ≤ B)
    {i h : ℕ} (hi : i < 15) (hh : h < 32 - maxDigit i) : placed x B L i h ∈ W (degree i) := by
  obtain ⟨hd,hc⟩ := listed hi
  obtain ⟨_,_,hw,hp⟩ := Wide.requests (Wide.aligned_at i hi)
  have ht := truncated g hL hB (n:=degree i-1) hi hh (by omega)
  have he : pieces rules i (degree i-1) = [] := by
    rw [hp _ (by omega),List.filter_eq_nil_iff]
    intro a ha
    have := (hw _ ha).2.1.1
    simp only [decide_eq_true_eq]
    omega
  simpa only [he,evaluate,List.map_nil,List.sum_nil,zero_sub,
    Nat.sub_add_cancel hd,AddSubgroup.neg_mem_iff] using ht

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
    {F : ℕ → AddSubgroup V}

structure Fox (W : ℕ → AddSubgroup A) (F : ℕ → AddSubgroup V) (R : Type)
    [Ring R] [Module R V] where
  ev : A →+* R
  d : A →+ V
  mul : ∀ a b : A, b ∈ W 1 → d (a*b) = ev a • d b
  order : ∀ n a, a ∈ W (n+1) → d a ∈ F n

namespace Fox

variable (D : Fox W F R)

def lower (x : ℕ → A) (B L a : ℕ) : V :=
  if right a = 1 then D.ev (Code.read (flipAt x B) (left a)) •
    D.d (placed x B L (row a) (shift a)) else 0

theorem differentiate (g : Weights W x) (hL : 10 ≤ L) (hB : L+30 ≤ B)
    {q : Identity} {a : ℕ} (h : q.acceptable a = true)
    (hz : D.ev (placed x B L (row a) (shift a)) = 0) :
    D.d (contribution x B L a) = D.lower x B L a := by
  simp only [Identity.acceptable,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨_,hv⟩,hi,hh,_⟩,_⟩ := h
  rw [contribution,pieceValue,lower]
  split
  next he =>
    rw [he,show Code.read (flipAt x B) 1 = 1 by
      rw [Code.read,show letters 1=[] by decide]; rfl,mul_one]
    exact D.mul _ _ (g.anti (listed hi).1 (placed_mem g hL hB hi hh))
  next he =>
    rw [D.mul _ _ (g.anti (terminal _ hv he) (read_mem (flipped g B) _)),map_mul,hz,
      mul_zero,zero_smul]

theorem rows (g : Weights W x) (hL : 10 ≤ L) (hB : L+30 ≤ B)
    {f : ℕ} {q : Identity} (h : q.check rules = true) (hs : q.supports f = true)
    (hz : ∀ i, available f i = true → ∀ k < 32 - maxDigit i, D.ev (placed x B L i k) = 0) :
    D.ev (evaluate (flipAt x B) q.head) • D.d (placed x B L q.tag 7) +
      (q.rest.map (D.lower x B L)).sum ∈ F q.limit := by
  have ht := D.order _ _ (syzygy g hL hB h)
  simp only [Identity.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  simp only [Identity.supports,Bool.and_eq_true,List.all_eq_true] at hs
  have hi := h.1.1.1.2.2.1
  rw [map_add,D.mul _ _ (g.anti (listed hi).1 (placed_mem g hL hB hi (head_offset q.tag))),
    map_list_sum,List.map_map] at ht
  refine (show q.rest.map (D.d ∘ contribution x B L) = q.rest.map (D.lower x B L)
    from ?_) ▸ ht
  apply List.map_congr_left
  intro a ha
  have hh := h.1.2 a ha
  apply D.differentiate g hL hB hh
  simp only [Identity.acceptable,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact hz _ (hs.2 a ha) _ hh.1.2.2.1

end Fox
end

end UnitDistance.BinaryTower.DirectCode
