module

public import UnitDistance.Octic.Group.Word

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Reading binary coordinates of a word

Projection of a fixed ordered product can be evaluated one bit at a time
even when additivity only holds on a deeper subgroup.
-/

noncomputable section
namespace UnitDistance.Octic.Word
variable {G H : Type} [Group G] [Group H] {m : ℕ}

theorem vec_map (q : G →* H) (a : Fin m → G) (x : Fin m → F) :
    vec (fun i => q (a i)) x = q (vec a x) := by
  simp only [vec,prod,map_list_prod,List.map_map]
  congr 2
  ext i
  simp [bit,apply_ite q]

theorem bit_map (q : G →* H) (g : G) (u : F) :
    bit (q g) u = q (bit g u) := by simp [bit,apply_ite q]

theorem read (a : Fin m → G) (P : G → Prop)
    (p1 : P 1) (pm : ∀ g h, P g → P h → P (g*h)) (pa : ∀ i, P (a i))
    (f : G → F) (f1 : f 1 = 0) (fm : ∀ g h, P g → P h → f (g*h) = f g + f h)
    (j : Fin m) (fa : ∀ i, f (a i) = if i = j then 1 else 0)
    (x : Fin m → F) : P (vec a x) ∧ f (vec a x) = x j := by
  suffices ∀ l : List (Fin m), l.Nodup →
      P (prod a x l) ∧ f (prod a x l) = if j ∈ l then x j else 0 by
    simpa [vec] using this (List.finRange _) (List.nodup_finRange _)
  intro l hl
  induction l with
  | nil => simp [p1,f1]
  | cons i l ih =>
    obtain ⟨hn,hu⟩ := List.nodup_cons.mp hl
    obtain ⟨hp,hf⟩ := ih hu
    have hb : P (bit (a i) (x i)) := by unfold bit; split; exact p1; exact pa i
    refine ⟨pm _ _ hb hp, ?_⟩
    rw [cons, fm _ _ hb hp,hf]
    by_cases he : i=j
    · subst j
      rcases casesF (x i) with h | h <;> simp [hn, h, fa, f1]
    · rcases casesF (x i) with h | h <;> simp [he, Ne.symm he, h, fa, f1]

theorem vec_property (a : Fin m → G) (P : G → Prop)
    (p1 : P 1) (pm : ∀ g h, P g → P h → P (g*h)) (pa : ∀ i, P (a i))
    (x : Fin m → F) : P (vec a x) := by
  suffices ∀ l : List (Fin m), P (prod a x l) from this _
  intro l
  induction l with
  | nil => exact p1
  | cons i l ih =>
    apply pm _ _ _ ih
    change P (bit (a i) (x i))
    unfold bit
    split
    · exact p1
    · exact pa i

end UnitDistance.Octic.Word
