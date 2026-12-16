module

public import UnitDistance.BinaryTower.DirectInitial

@[expose] public section

/-! The leading product formula holds to one higher degree in the
filtered target ring. No lift of a tangent vector needs to square to
zero identically. -/
namespace UnitDistance.BinaryTower.DirectCode.Symbols
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open Trace.Raw Trace.Raw.Code Slope

variable {A : Type} [Ring A] {H : ℕ → AddSubgroup A} {x : ℕ → A}

theorem length_bracket (u : Word) : ∀ w ∈ bracket u, w.length = u.length := by
  match u with
  | [] => simp [bracket]
  | [a] => simp [bracket]
  | a::b::l =>
    intro w hw
    rw [bracket] at hw
    rcases List.mem_append.mp hw with hh|hh
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
      simp only [List.length_cons,length_bracket _ _ hv]
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hh
      simp only [List.length_append,length_bracket _ _ hv,List.length_nil,List.length_cons]

theorem length_product (p : Factors) : ∀ w ∈ product p, w.length = size p := by
  induction p with
  | nil => simp [product,size]
  | cons a p ih =>
    intro w hw
    rw [product,multiply] at hw
    obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hw
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hv
    rw [List.length_append,length_bracket _ _ hu,ih v hv']
    simp [size]

theorem length_atom (a : Word) : ∀ w ∈ atomPoly a, w.length = a.length := by
  unfold atomPoly
  split
  next h =>
    intro w hw
    rw [multiply] at hw
    obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hw
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hv
    rw [List.length_append,length_bracket _ _ hu,length_bracket _ _ hv',squareSize h]
  exact length_bracket a

theorem length_atomProduct (p : Factors) : ∀ w ∈ atomProduct p, w.length = size p := by
  induction p with
  | nil => simp [atomProduct,size]
  | cons a p ih =>
    intro w hw
    rw [atomProduct,multiply] at hw
    obtain ⟨u,hu,hv⟩ := List.mem_flatMap.mp hw
    obtain ⟨v,hv',rfl⟩ := List.mem_map.mp hv
    rw [List.length_append,length_atom _ _ hu,ih v hv']
    simp [size]

variable {f : ℕ} {q : Identity} {c : Certificate}

theorem homogeneous (hc : q.check rules = true) (h : valid c q f = true) :
    ∀ w ∈ expansion c q f, q.start-degree q.tag ≤ w.length := by
  simp only [Identity.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  intro w hw
  simp only [expansion,List.mem_append] at hw
  rcases hw with ((hw|hw)|hw)|hw
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    have := (hc.1.1.2 u hu).2.1
    rw [List.length_map,letters_length]
    omega
  · rw [length_atomProduct _ _ hw]
    have := h.1.1.1.1.2
    omega
  · obtain ⟨u,hu,hw⟩ := List.mem_flatMap.mp hw
    rw [length_atomProduct _ _ hw]
    have := (h.1.1.2 _ hu).2.1
    omega
  · obtain ⟨u,hu,hw⟩ := List.mem_flatMap.mp hw
    rw [length_product _ _ hw]
    have := (h.1.2 _ hu).1.1
    omega

def terms (x : ℕ → A) (q : Identity) (c : Certificate) :=
  ((factors (highest q)).map (atomLie x)).prod +
    (c.tied.map (fun m => ((factors m).map (atomLie x)).prod)).sum +
    (c.small.map (fun r => (r.map (lie x)).prod)).sum

theorem approx [CharP A 2] (g : Weights H x) (hx : ∀ i, x i*x i ∈ H 3)
    (hc : q.check rules = true) (h : valid c q f = true) :
    polyValue x (localHead f q) - terms x q c ∈ H (q.start-degree q.tag+1) := by
  have he := homogeneous hc h
  simp only [valid,Bool.and_eq_true] at h
  have hz := clears_order g hx h.2 he
  simp only [expansion,poly_append,flattened,eval_atomProduct,eval_product] at hz
  rw [sub_eq_add_neg,show -terms x q c = terms x q c from
    neg_eq_of_add_eq_zero_left (Slope.twice _)]
  simpa only [terms,add_assoc] using hz

theorem bound_digit (w a : ℕ) (h : a ∈ letters w) : a < 32 := by
  rw [letters,List.mem_reverse] at h
  generalize len w = n at h
  induction n generalizing w with
  | zero => simp [Trace.unpack] at h
  | succ n ih =>
    rw [Trace.unpack,List.mem_cons] at h
    rcases h with rfl|ha
    · exact Nat.mod_lt _ (by decide)
    exact ih _ ha

def Tangent (H : ℕ → AddSubgroup A) (x y : ℕ → A) (f i : ℕ) :=
  ∀ a, a < 32 → index f i a < 40 → y a - x (index f i a) ∈ H 2

theorem replace_top (g : Weights H x) {y : ℕ → A} (hy : Tangent H x y f q.tag)
    (hc : q.check rules = true) (h : valid c q f = true) :
    evaluate y q.head - polyValue x (localHead f q) ∈ H (q.start-degree q.tag+1) := by
  simp only [Identity.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have gx : Weights H (x ∘ index f q.tag) :=
    ⟨g.unit,g.anti,g.mul,fun _ => g.letters _⟩
  rw [evaluate,polyValue,localHead,List.map_map]
  apply diff_sum
  intro w hw
  have he := (hc.1.1.2 w hw).2.1
  have hi := h.1.1.1.2 _ (List.mem_map_of_mem hw)
  have hh := same_word gx (letters w) y (fun a ha => hy a (bound_digit _ _ ha) (hi _ (List.mem_map_of_mem ha)))
  rw [letters_length,show len w=q.start-degree q.tag by omega] at hh
  simp only [Function.comp_apply,wordValue,List.map_map]
  exact hh

theorem initial [CharP A 2] (g : Weights H x) (hx : ∀ i, x i*x i ∈ H 3)
    {y : ℕ → A} (hy : Tangent H x y f q.tag)
    (hc : q.check rules = true) (h : valid c q f = true) :
    evaluate y q.head - terms x q c ∈ H (q.start-degree q.tag+1) := by
  have he := (H _).add_mem (replace_top g hy hc h) (approx g hx hc h)
  rwa [sub_add_sub_cancel] at he

end UnitDistance.BinaryTower.DirectCode.Symbols
