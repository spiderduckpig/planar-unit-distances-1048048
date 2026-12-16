module

public import UnitDistance.Octic.Short.Table

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# A quotient detecting both dyadic factors and all elementary factors

The test is independent of every term in the words beyond the first.
We take the group modulo the 44 quadratic relations and all cubic terms.
-/

noncomputable section
namespace UnitDistance.Octic.Short.Binary
open Test Word Sqrt241.Magnus

def val {A : Type} (X : Pattern A) : ∀ j, Fin (arity j) → A
  | .inl i => X.val (.inl i)
  | .inr (.inl (some i)) => X.t i
  | .inr (.inl none) => fun j => X.c (extra j)
  | .inr (.inr _) => fun _ => X.c 2

def ofFamily {A : Type} (f : ∀ j, Fin (arity j) → A) : Pattern A :=
  ⟨fun i => f (.inl i) (0 : Fin 5),fun i j => f (.inl i) j.succ,
    fun i => f (.inr (.inl (some i))),
    ![f (.inr (.inl none)) (0 : Fin 2), f (.inr (.inl none)) (1 : Fin 2),
      f (.inr (.inr ())) (0 : Fin 1)]⟩

theorem val_ofFamily {A : Type} (f : ∀ j, Fin (arity j) → A)
    (j : Index) (i : Fin (arity j)) : val (ofFamily f) j i = f j i := by
  rcases j with j | _ | ⟨⟩
  · change Fin 5 at i
    fin_cases i <;> rfl
  · rename_i k
    cases k
    · change Fin 2 at i
      fin_cases i <;> rfl
    · rfl
  · change Fin 1 at i
    fin_cases i; rfl

theorem ofFamily_val {A : Type} (X : Pattern A) : ofFamily (val X) = X := by
  apply Pattern.ext_val
  intro j
  rcases j with j | j | j
  · intro k
    change Fin 5 at k
    fin_cases k <;> rfl
  · intro k; rfl
  · intro k; fin_cases j <;> rfl

variable (X : Pattern M) (hX : X.map (fun x => x.first) = inputs)

abbrev dy (i : Fin 2) := cert.seed X hX i

theorem vanish_Z (i : Fin 2) (z : Dyadic.V) : (dy X hX i).frame.hom (Dyadic.Gamma.Z z) = 1 := by
  rw [Seed.hom_eq,Data.q_eq_one]
  have h := (dy X hX i).c_deep z
  simp only [Seed.word,Dyadic.Gamma.Z,vec_zero,bit_zero,one_mul,mul_one]
  exact ⟨h.1, by rw [h.2]; exact (d X).S.zero_mem, rfl⟩

def dyMap (i : Fin 2) : Gamma →* (d X).Q :=
  Gamma.factor _ (vanish_Z X hX i)

theorem dyDetected (i : Fin 2) : Gamma.Detected (dyMap X hX i) := by
  let s := dy X hX i
  have ha (j) : (s.a j).first = inputs.a i j := congrArg (fun v : Pattern V => v.a i j) hX
  have hp : s.p.first = inputs.p i := congrArg (fun v : Pattern V => v.p i) hX
  constructor
  · intro g hg
    change s.frame.hom (Gamma.rep g) ∈ _ at hg
    rw [Seed.hom_eq] at hg
    have h := (d X).first _ hg
    rw [Seed.word_first] at h
    exact detects_first s.a s.p (aDual i) (Table.dyadic i 0)
      (by intro j k; rw [ha]; exact aa _ _ _)
      (by intro j; rw [hp]; exact ap _ _)
      (by rw [hp]; exact pp _) _ _ h
  · intro g hu hx hg
    change s.frame.hom (Gamma.rep g) ∈ _ at hg
    rw [Seed.hom_eq] at hg
    have h := (d X).second _ hg
    rw [Seed.word_second _ _ hu hx] at h
    refine detects_second (d X) s.b s.b1 s.p (bDual i) (Table.second i 0)
      ?_ ?_ ?_ ?_ (Table.second_vanish X i 0) _ _ h
    · intro j k
      rw [s.b2,hp,ha]
      exact bb _ _ _
    · intro j
      rw [square_second,hp]
      exact br _ _
    · rw [square_second,hp]
      exact rr _
    · intro j y hy
      unfold bDual
      split <;> simp [Table.second_vanish X i _ y hy]

include hX in
theorem omitted : Commute ((d X).q (X.c 0)) ((d X).q (X.c 1)) := by
  have hc (i) : (X.c i).first = inputs.c i := congrArg (fun v : Pattern V => v.c i) hX
  apply mapped_commute
  rw [Data.q_eq_one,ad_first,ad_second,hc,hc]
  exact ⟨rfl,dep_mem X,rfl⟩

include hX in
theorem extra_comm (j k : Fin 2) :
    Commute ((d X).q (X.c (extra j))) ((d X).q (X.c (extra k))) := by
  fin_cases j <;> fin_cases k
  · exact Commute.refl _
  · exact omitted X hX
  · exact (omitted X hX).symm
  · exact Commute.refl _

def maps : ∀ j, LocalGroup j →* (d X).Q
  | .inl i => dyMap X hX i
  | .inr (.inl (some i)) => Word.elementary (fun k => (d X).q (X.t i k))
      (cert.tame_sq X hX i) (cert.tame_comm X hX i)
  | .inr (.inl none) => Word.elementary (fun j => (d X).q (X.c (extra j)))
      (fun j => cert.cyclic_sq X hX (extra j)) (extra_comm X hX)
  | .inr (.inr _) => Word.elementary (fun _ : Fin 1 => (d X).q (X.c 2))
      (fun _ => cert.cyclic_sq X hX 2) (fun _ _ => Commute.refl _)

include hX

theorem detected : Detected (maps X hX) where
  dyadic i := dyDetected X hX i
  tame i := by
    cases i with
    | none =>
      apply detects_elementary (d X) (fun j => X.c (extra j))
        (fun j => cert.cyclic_sq X hX (extra j)) (extra_comm X hX) extraDual
      intro j k
      have hc : (X.c (extra j)).first = inputs.c (extra j) :=
        congrArg (fun v : Pattern V => v.c (extra j)) hX
      rw [hc]
      exact extra_read j k
    | some i =>
      apply detects_elementary (d X) (X.t i) (cert.tame_sq X hX i)
        (cert.tame_comm X hX i) (Table.tame i)
      intro j k
      have ht : (X.t i j).first = inputs.t i j := congrArg (fun v : Pattern V => v.t i j) hX
      rw [ht]
      exact Table.tame_t i j k
  cyclic _ := by
    apply detects_elementary (d X) (fun _ : Fin 1 => X.c 2)
      (fun _ => cert.cyclic_sq X hX 2) (fun _ _ => Commute.refl _) (fun _ => Table.cyclic 2)
    intro j k
    have hc : (X.c 2).first = inputs.c 2 := congrArg (fun v : Pattern V => v.c 2) hX
    rw [hc,ite_eq_left (Subsingleton.elim j k)]
    exact Table.cyclic_c 2

theorem maps_gen (j : Index) (k : Fin (arity j)) :
    maps X hX j (localGen j k) = (d X).q (val X j k) := by
  rcases j with i | i | i
  · change Fin 5 at k
    fin_cases k
    · exact (dy X hX i).frame.fn_phi
    · exact (dy X hX i).frame.fn_X 0
    · exact (dy X hX i).frame.fn_X 1
    · exact (dy X hX i).frame.fn_X 2
    · exact (dy X hX i).frame.fn_X 3
  · cases i with
    | none =>
      exact Word.elementary_gen (fun j => (d X).q (X.c (extra j)))
        (fun j => cert.cyclic_sq X hX (extra j)) (extra_comm X hX) k
    | some i =>
      exact Word.elementary_gen (fun k => (d X).q (X.t i k))
        (cert.tame_sq X hX i) (cert.tame_comm X hX i) k
  · exact Word.elementary_gen (fun _ : Fin 1 => (d X).q (X.c 2))
      (fun _ => cert.cyclic_sq X hX 2) (fun _ _ => Commute.refl _) k

end UnitDistance.Octic.Short.Binary
