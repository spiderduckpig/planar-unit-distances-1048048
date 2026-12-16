module

public import UnitDistance.BinaryTower.DirectPrimary
public import UnitDistance.BinaryTower.DirectRepeatedPrice

@[expose] public section

/-! Properties of a filtered ordered basis at each coordinate.
These conditions involve ordinary monomials, their degrees, and lengths
of Lie products, independently of any Taylor cancellation. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Bill DirectCode DirectCode.Symbols
open Trace.Raw (len)
noncomputable section

variable {A R V : Type} [Ring A] [Ring R] [AddCommGroup V] [Module R V]
variable {W : ℕ → AddSubgroup A} {H : ℕ → AddSubgroup R} {F : ℕ → AddSubgroup V}
variable {x : ℕ → A} {L f : ℕ} {u : A} {D : Fox W F R}
variable {K : Type} [Field K] [Module K V] {J S : Finset ℕ}
variable {a w : ℕ → ℕ} {v : Col J S → V}

def slot (f i k : ℕ) := column i * f + k

def baseRow (D : Fox W F R) (x : ℕ → A) (L i k : ℕ) :=
  D.d (equation x L i k)

def smallRow (D : Fox W F R) (x : ℕ → A) (L f i k : ℕ) (r : Factors) :=
  (r.map (lie (localBasis D x L f i k))).prod • baseRow D x L i k

def actionRow (D : Fox W F R) (x : ℕ → A) (L f i k : ℕ) (r : Factors) :=
  (r.map (atomLie (localBasis D x L f i k))).prod • baseRow D x L i k

def rankKey (f i k : ℕ) (m : Word) : Key :=
  ⟨size (factors m)+DirectCode.degree i,slot f i k,m.length,key m⟩

structure Ordered (D : Fox W F R) (H : ℕ → AddSubgroup R) (x : ℕ → A) (L f : ℕ)
    (K : Type) [Field K] [Module K V] (a w : ℕ → ℕ) (v : Col J S → V) : Prop where
  product : ∀ i, available f i = true → ∀ k < f, ∀ m, ordered m = true →
    ∃ z : Col J S, z.1.val = slot f i k ∧ z.2.val = m.toFinset ∧
      orderKey a w z = rankKey f i k m ∧ v z = actionRow D x L f i k (factors m)
  depth : ∀ i, available f i = true → ∀ k < f, ∀ n (b : R), b ∈ H n → ∀ t : Key,
    (t.filtration < n + DirectCode.degree i ∨
      t.filtration = n + DirectCode.degree i ∧ slot f i k < t.slot) →
    b • baseRow D x L i k ∈ earlierSpan (K:=K) a w v t
  length : ∀ i, available f i = true → ∀ k < f, ∀ r : Factors,
    (∀ l ∈ r, l ≠ [] ∧ ∀ j ∈ l, j < 7) → ∀ t : Key,
    t.filtration = size r + DirectCode.degree i → t.slot = slot f i k → r.length < t.factors →
    smallRow D x L f i k r ∈ earlierSpan (K:=K) a w v t

variable {q : Identity} {c : Certificate} {k : ℕ}

def target (f k : ℕ) (q : Identity) : Key :=
  ⟨q.start,slot f q.tag k,(highest q).length,key (highest q)⟩

theorem parts (h : Symbols.valid c q f = true) :
    q.supports f = true ∧ ordered (highest q) = true ∧
    size (factors (highest q)) + DirectCode.degree q.tag = q.start ∧
    (∀ m ∈ c.tied, ordered m = true ∧ size (factors m) + DirectCode.degree q.tag = q.start ∧
      m.length = (highest q).length ∧ key m < key (highest q)) ∧
    (∀ r ∈ c.small, (size r + DirectCode.degree q.tag = q.start ∧ r.length < (highest q).length) ∧
      ∀ l ∈ r, l ≠ [] ∧ ∀ j ∈ l, j < 7) := by
  simp only [Symbols.valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1,h.1.1.1.1.1.2,h.1.1.1.1.2,h.1.1.2,h.1.2⟩

theorem main_available (h : Symbols.valid c q f = true) : available f q.tag = true :=
  (Bool.and_eq_true _ _ |>.mp (parts h).1).1

namespace Ordered
variable (o : Ordered D H x L f K a w v)
include o

theorem top (h : Symbols.valid c q f = true) (hk : k < f) :
    ∃ z : Col J S, z.1.val = slot f q.tag k ∧ z.2.val = (highest q).toFinset ∧
      orderKey a w z = target f k q ∧
        v z = actionRow D x L f q.tag k (factors (highest q)) := by
  obtain ⟨_,ho,he,_⟩ := parts h
  obtain ⟨z,hz,hm,ht,hv⟩ := o.product _ (main_available h) _ hk _ ho
  rw [rankKey,he] at ht
  exact ⟨z,hz,hm,ht,hv⟩

theorem tied (h : Symbols.valid c q f = true) (hk : k < f) (m : Word) (hm : m ∈ c.tied) :
    actionRow D x L f q.tag k (factors m) ∈ earlierSpan (K:=K) a w v (target f k q) := by
  obtain ⟨ho,he,hl,hk'⟩ := (parts h).2.2.2.1 m hm
  obtain ⟨z,_,_,ht,hv⟩ := o.product _ (main_available h) _ hk _ ho
  apply Submodule.subset_span
  refine ⟨z,show (orderKey a w z).lt (target f k q) from ?_,hv⟩
  rw [ht,rankKey,he]
  exact .inr ⟨rfl,.inr ⟨rfl,.inr ⟨hl,hk'⟩⟩⟩

theorem shorter (h : Symbols.valid c q f = true) (hk : k < f)
    (r : Factors) (hr : r ∈ c.small) :
    smallRow D x L f q.tag k r ∈ earlierSpan (K:=K) a w v (target f k q) := by
  obtain ⟨⟨he,hl⟩,hd⟩ := (parts h).2.2.2.2 r hr
  exact o.length _ (main_available h) _ hk _ hd _ he.symm rfl hl

end Ordered
end

end UnitDistance.BinaryTower.DirectGrowth
