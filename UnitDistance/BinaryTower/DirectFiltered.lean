module

public import UnitDistance.BinaryTower.DirectScaled

@[expose] public section

/-! All the checked polynomial identities hold through their stored
degree for genuine Taylor relations, including all right ideal terms. -/
namespace UnitDistance.BinaryTower.DirectCode
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace (Poly)
open Trace.Raw Trace.Raw.Code Slope Slope.Weights
open Wide (datum center)
noncomputable section

variable {A : Type} [Ring A] {W : ℕ → AddSubgroup A} {x : ℕ → A} {B L : ℕ}
variable [CharP A 2]

def pieceValue (x : ℕ → A) (B L u i h v : ℕ) :=
  Code.read (flipAt x B) u * placed x B L i h * Code.read (flipAt x B) v

theorem subtract_piece (g : Weights W x) (hL : 10 ≤ L) (hB : L+30 ≤ B)
    {u i h v n : ℕ} (hi : i < 15) (hh : h < 32 - maxDigit i) (hc : n ≤ len u + cap i + len v) :
    pieceValue x B L u i h v - termValue (flipAt x B) n u i h v ∈ W (n+1) := by
  have hf := flipped g B
  have he := truncated g hL hB (n:=n-(len u+len v)) hi hh (by omega)
  have ht := g.mul (g.mul (read_mem hf u) ((W _).neg_mem he)) (read_mem hf v)
  rw [neg_sub,mul_sub,sub_mul] at ht
  exact g.anti (show n+1 ≤ len u+(n-(len u+len v)+1)+len v by omega) ht

omit [CharP A 2] in
theorem diff_sum {S : Type} {U : AddSubgroup A} (p : List S) (f g : S → A)
    (h : ∀ a ∈ p, f a - g a ∈ U) : (p.map f).sum - (p.map g).sum ∈ U := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,add_sub_add_comm]
    exact U.add_mem (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

def contribution (x : ℕ → A) (B L a : ℕ) :=
  pieceValue x B L (left a) (row a) (shift a) (right a)

theorem syzygy (g : Weights W x) (hL : 10 ≤ L) (hB : L+30 ≤ B)
    {q : Identity} (h : q.check rules = true) :
    evaluate (flipAt x B) q.head * placed x B L q.tag 7 +
      (q.rest.map (contribution x B L)).sum ∈ W (q.limit+1) := by
  have he := exact_identity (flipAt x B) h
  simp only [Identity.check, Identity.acceptable, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at h
  have ha : ((q.head.map (fun u => pieceValue x B L u q.tag 7 1)).sum -
      (q.head.map (fun u => termValue (flipAt x B) q.limit u q.tag 7 1)).sum) ∈ W (q.limit+1) := by
    refine diff_sum _ _ _ (fun u hu => ?_)
    exact subtract_piece g hL hB h.1.1.1.2.2.1 (head_offset q.tag)
      (le_trans (h.1.1.2 u hu).2.2 (Nat.le_add_right _ _))
  have hb : ((q.rest.map (contribution x B L)).sum -
      (q.rest.map (fun a =>
        termValue (flipAt x B) q.limit (left a) (row a) (shift a) (right a))).sum) ∈
        W (q.limit+1) := by
    refine diff_sum _ _ _ (fun a ha => ?_)
    obtain ⟨⟨_,hi,hh,_,hc⟩,_⟩ := h.1.2 a ha
    exact subtract_piece g hL hB hi hh hc
  have hz := (W (q.limit+1)).add_mem ha hb
  rw [← add_sub_add_comm,he,sub_zero] at hz
  have h1 : Code.read (flipAt x B) 1 = 1 := by
    rw [Code.read,show letters 1=[] by decide]; rfl
  have eq : ∀ l : List ℕ, evaluate (flipAt x B) l * placed x B L q.tag 7 =
      (l.map fun u => pieceValue x B L u q.tag 7 1).sum := by
    intro l
    induction l with
    | nil => simp [evaluate]
    | cons u l ih =>
      simp only [evaluate,pieceValue,List.map_cons,List.sum_cons,add_mul,h1,mul_one] at ih ⊢
      rw [ih]
  rw [eq]
  exact hz

end

end UnitDistance.BinaryTower.DirectCode
