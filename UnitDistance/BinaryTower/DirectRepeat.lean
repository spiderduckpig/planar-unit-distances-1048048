module

public import UnitDistance.BinaryTower.DirectCascade
public import UnitDistance.BinaryTower.DirectSymbols

@[expose] public section

/-! Use each mask at each conjugate. The coordinate records both the
index of the base equation and the rotation. Commutators are numbered in
the order used in the leading-symbol calculation. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open DirectCode.Symbols Bill Filtered
open scoped Classical

def numberMask (m : List ℕ) : List ℕ :=
  ((m.filter (fun a => decide (28 ≤ a))).reverse ++
    ((m.filter (fun a => decide (7 ≤ a ∧ a < 28))).map ranks)) ++
    (m.filter (fun a => decide (a < 7))).reverse

def changeRow (x : Row) : Row := (x.1,x.2.1,x.2.2.1,x.2.2.2.map numberMask)
def rotate (f : ℕ) (x : Row) (k : ℕ) : Row := (x.1*f+k,x.2)

def spread (f : ℕ) (L : List Row) : List Row :=
  L.flatMap fun x => (List.range f).map (rotate f x)

def bundle (f : ℕ) (L : List Row) := spread f (L.map changeRow)

theorem unbundle {f : ℕ} {L : List Row} {y : Row} (h : y ∈ bundle f L) :
    ∃ x ∈ L, ∃ k < f, rotate f (changeRow x) k = y := by
  obtain ⟨r,hr,hy⟩ := List.mem_flatMap.mp h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  obtain ⟨k,hk,he⟩ := List.mem_map.mp hy
  exact ⟨x,hx,k,List.mem_range.mp hk,he⟩

theorem save_add (P : Plan) (L U : List Row) :
    P.saving (L ++ U) = P.saving L + P.saving U := by
  induction L with
  | nil => simp [Plan.saving]
  | cons x L ih => rw [List.cons_append,Plan.saving,ih,Plan.saving,add_assoc]

theorem copies (P : Plan) (f : ℕ) (x : Row) (l : List ℕ) :
    P.saving (l.map (rotate f x)) = l.length * P.charge x := by
  induction l with
  | nil => simp [Plan.saving]
  | cons a l ih =>
    rw [List.map_cons,Plan.saving,ih,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul,add_comm]
    rfl

theorem saved (P : Plan) (f : ℕ) (L : List Row) :
    P.saving (spread f L) = f * P.saving L := by
  induction L with
  | nil => simp [spread,Plan.saving]
  | cons x L ih =>
    unfold spread at ih ⊢
    rw [List.flatMap_cons,save_add,copies,List.length_range,ih,Plan.saving,mul_add]

/-- Only the prefix with an actual reduction certificate enters the savings.
The nominal sum continues to count every equation. -/
def priced (f : ℕ) (C : Cut) : List ℕ :=
  (directOriginal C).take (if f = 8 ∨ f = 10 then 10 else 0)

def compatible (f : ℕ) (C : Cut) (L : List Row) : Bool :=
  decide (((bundle f L).map ticket).Nodup) &&
    (L.map changeRow).all (admissible (priced f C))

def Included (f : ℕ) (C : Cut) (J : Finset ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ i d, (priced f C)[i]? = some d → ∀ k < f, i*f+k ∈ J ∧ a (i*f+k) = d

variable {J S : Finset ℕ} {a w : ℕ → ℕ} {f : ℕ} {C : Cut} {L : List Row}

theorem certified (h : compatible f C L = true) (hi : Included f C J a)
    (hs : Finset.range 55 ⊆ S) (hw : ∀ i < 55, w i = directPlan.degree i) :
    Bill.valid directPlan (bundle f L) 55 J S a w := by
  simp only [compatible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1,hs,hw,?_⟩
  intro y hy
  obtain ⟨x,hx,k,hk,rfl⟩ := unbundle hy
  have ha := h.2 _ (List.mem_map_of_mem hx)
  have hb := fits _ _ ha
  rcases x with ⟨i,r,d,M⟩
  simp only [changeRow,admissible,Bool.and_eq_true] at ha
  have hh := of_decide_eq_true ha.1
  have ht := hi i d hh.1 k hk
  exact ⟨ht.1,ht.2,hh.2.1,hb⟩

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {W : ℕ → Submodule K V} {v : Col J S → V}

theorem repeated_price (A : Cascade a w W v) (h : compatible f C L = true)
    (hi : Included f C J a)
    (hs : Finset.range 55 ⊆ S) (hw : ∀ i < 55, w i = directPlan.degree i)
    (ha : Antitone W) (h0 : ∀ c, v c ∈ W (Bill.shift a w c))
    (hp : Seeds (bundle f L) a w W v)
    (hn : ∑ i ∈ J, tD^(a i) ≤ f*(tD^2+C.total tD)) (M : ℕ) :
    Filtered.mass tD M (visible W v) ≤ amount f C (L.map changeRow)*total directPlan w S := by
  apply (A.discount (certified h hi hs hw) ha h0 hp M).trans
  apply mul_le_mul_of_nonneg_right
  · rw [bundle,saved,amount,mul_sub]
    exact sub_le_sub hn le_rfl
  exact Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (pow_nonneg directPlan.pos.le _)

end UnitDistance.BinaryTower.DirectGrowth
