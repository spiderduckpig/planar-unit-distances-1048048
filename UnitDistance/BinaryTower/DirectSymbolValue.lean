module

public import UnitDistance.BinaryTower.DirectSymbols

@[expose] public section

/-! The symbolic calculation is valid in any associative algebra of
characteristic two on seven square-zero classes. The lower terms are
products of right-normed Lie brackets. -/
namespace UnitDistance.BinaryTower.DirectCode.Symbols
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

variable {A : Type} [Ring A] (x : ℕ → A)

def wordValue (w : Word) := (w.map x).prod
def polyValue (p : Poly) := (p.map (wordValue x)).sum

theorem cat (a b : Word) :
    wordValue x (a ++ b) = wordValue x a * wordValue x b := by
  simp [wordValue]

theorem poly_append (p q : Poly) :
    polyValue x (p ++ q) = polyValue x p + polyValue x q := by
  simp [polyValue]

theorem flattened {B : Type} (l : List B) (f : B → Poly) :
    polyValue x (l.flatMap f) = (l.map fun a => polyValue x (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,poly_append,ih,List.map_cons,List.sum_cons]

theorem on_left (p : Poly) (a : A) :
    (p.map fun w => a * wordValue x w).sum = a * polyValue x p := by
  unfold polyValue
  induction p with
  | nil => simp
  | cons b l ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,mul_add]

theorem on_right (p : Poly) (a : A) :
    (p.map fun w => wordValue x w * a).sum = polyValue x p * a := by
  unfold polyValue
  induction p with
  | nil => simp
  | cons b l ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,add_mul]

theorem eval_multiply (p q : Poly) :
    polyValue x (multiply p q) = polyValue x p * polyValue x q := by
  unfold multiply
  rw [flattened]
  have hv (u : Word) :
      polyValue x (q.map (u ++ ·)) = wordValue x u * polyValue x q := by
    unfold polyValue
    simp only [List.map_map,Function.comp_def,cat]
    exact on_left x q _
  simp only [hv]
  exact on_right x p _

def lie : Word → A
  | [] => 0
  | [a] => x a
  | a::b::l => x a * lie (b::l) - lie (b::l) * x a

theorem eval_bracket [CharP A 2] (w : Word) : polyValue x (bracket w) = lie x w := by
  match w with
  | [] => rfl
  | [a] => simp [bracket,lie,polyValue,wordValue]
  | a::b::l =>
    let p := bracket (b::l)
    have h₁ : polyValue x (p.map (a :: ·)) = x a * polyValue x p := by
      simp [polyValue,wordValue,Function.comp_def,List.map_map]
      exact on_left x p _
    have h₂ : polyValue x (p.map (· ++ [a])) = polyValue x p * x a := by
      simp [polyValue,wordValue,Function.comp_def,List.map_map]
      exact on_right x p _
    have he : ∀ y : A, -y = y := fun y => neg_eq_of_add_eq_zero_left (Slope.twice y)
    rw [bracket,poly_append,h₁,h₂,lie,sub_eq_add_neg,he]
    unfold p
    rw [eval_bracket (b::l)]

theorem eval_product [CharP A 2] (p : Factors) :
    polyValue x (product p) = (p.map (lie x)).prod := by
  induction p with
  | nil => simp [product,polyValue,wordValue]
  | cons a p ih => rw [product,eval_multiply,eval_bracket,ih,List.map_cons,List.prod_cons]

def atomLie (w : Word) : A :=
  if squareCode w then lie x (w.take 2) * lie x (w.take 2) else lie x w

theorem atom_single (a : ℕ) : atomLie x [a] = lie x [a] := rfl
theorem atom_pair (a b : ℕ) : atomLie x [a,b] = lie x [a,b] := rfl
theorem atom_triple (a b c : ℕ) : atomLie x [a,b,c] = lie x [a,b,c] := rfl

theorem eval_atom [CharP A 2] (w : Word) : polyValue x (atomPoly w) = atomLie x w := by
  unfold atomPoly atomLie
  split <;> simp only [eval_multiply,eval_bracket]

theorem eval_atomProduct [CharP A 2] (p : Factors) :
    polyValue x (atomProduct p) = (p.map (atomLie x)).prod := by
  induction p with
  | nil => simp [atomProduct,polyValue,wordValue]
  | cons a p ih => rw [atomProduct,eval_multiply,eval_atom,ih,List.map_cons,List.prod_cons]

theorem repeat_zero (hx : ∀ i, x i * x i = 0)
    (w : Word) (h : repeated w = true) : wordValue x w = 0 := by
  match w with
  | [] | [_] => contradiction
  | a::b::l =>
    simp only [repeated,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with rfl | ht
    · simp [wordValue,← mul_assoc,hx]
    · change x a * wordValue x (b::l) = 0
      rw [repeat_zero hx _ ht,mul_zero]

theorem clears_zero [CharP A 2] (hx : ∀ i, x i * x i = 0)
    {p : Poly} {n : ℕ} (h : clears n p = true) : polyValue x p = 0 := by
  induction n generalizing p with
  | zero =>
    simp only [clears,List.isEmpty_iff] at h
    rw [h]; rfl
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons a l =>
      change wordValue x a + polyValue x l = 0
      rw [clears] at h
      split at h
      next ha => rw [repeat_zero x hx a ha,ih h,zero_add]
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      have he : polyValue x l = wordValue x a + polyValue x (l.erase a) :=
        ((List.perm_cons_erase h.1).map (wordValue x)).sum_eq
      rw [he, ih h.2,add_zero,Slope.twice]

theorem leading [CharP A 2] (hx : ∀ i, x i * x i = 0) {c : Certificate} {q : Identity}
    {f : ℕ} (h : valid c q f = true) :
    polyValue x (localHead f q) =
      ((factors (highest q)).map (atomLie x)).prod +
      (c.tied.map (fun m => ((factors m).map (atomLie x)).prod)).sum +
      (c.small.map (fun r => (r.map (lie x)).prod)).sum := by
  simp only [valid,Bool.and_eq_true] at h
  have hz := clears_zero x hx h.2
  simp only [expansion,poly_append,flattened,eval_atomProduct,eval_product] at hz
  have he : ∀ a b : A, a+b=0 → a=b := by
    intro a b hab
    exact add_right_cancel (hab.trans (Slope.twice b).symm)
  apply he
  simpa only [add_assoc] using hz

end UnitDistance.BinaryTower.DirectCode.Symbols
