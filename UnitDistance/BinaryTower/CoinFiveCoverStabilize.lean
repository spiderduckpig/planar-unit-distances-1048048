module

public import UnitDistance.BinaryTower.CoinFiveCoverLevel
public import Mathlib.GroupTheory.Rank

@[expose] public section

/-! A single bound for every group on at most twelve generators.
Descending subgroup chains stabilize modulo a prescribed level on
some interval long enough for an arbitrary growth request. Neither
normality of the chain nor a two-group hypothesis is needed. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

variable {G H : Type} [Group G] [Group H]

def B (n : ℕ) : ℕ := Nat.card (FreeGroup (Fin 12) ⧸ series (FreeGroup (Fin 12)) n)

theorem twelve {d : ℕ} (hd : d ≤ 12) (s : Fin d → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) :
    ∃ t : Fin 12 → G, Subgroup.closure (Set.range t) = ⊤ := by
  let t := fun i : Fin 12 => if h : i.val < d then s ⟨i.val,h⟩ else 1
  refine ⟨t,top_unique ?_⟩
  rw [← hs]
  apply Subgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨Fin.castLE hd i,by simp [t]⟩

theorem twelve_of_rank [Group.FG G] (h : Group.rank G ≤ 12) :
    ∃ t : Fin 12 → G, Subgroup.closure (Set.range t) = ⊤ := by
  obtain ⟨S,he,hs⟩ := Group.rank_spec G
  let e := S.equivFin
  apply twelve (he.le.trans h) (fun i => (e.symm i).val)
  apply top_unique
  rw [← hs]
  apply Subgroup.closure_mono
  exact fun x hx => ⟨e ⟨x,hx⟩,by simp⟩

section
variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem card_level (s : Fin 12 → G) (hs : Subgroup.closure (Set.range s) = ⊤)
    (n : ℕ) : Nat.card (G ⧸ level G n) ≤ B n := by
  let p := FreeGroup.lift s
  have hp : Function.Surjective p := MonoidHom.range_eq_top.mp
    (FreeGroup.range_lift_eq_closure.trans hs)
  let q := QuotientGroup.mk' (level G n)
  have hk : series (FreeGroup (Fin 12)) n ≤ (q.comp p).ker := by
    intro x hx
    exact (QuotientGroup.eq_one_iff _).mpr ((series G n).le_topologicalClosure
      (series_map p n ⟨x,hx,rfl⟩))
  apply Nat.card_le_card_of_surjective (QuotientGroup.lift _ (q.comp p) hk)
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (level G n) y
  obtain ⟨w,rfl⟩ := hp x
  exact ⟨QuotientGroup.mk' _ w,rfl⟩

theorem bound [Group.FG G] (h : Group.rank G ≤ 12) (n : ℕ) :
    Nat.card (G ⧸ level G n) ≤ B n := by
  obtain ⟨s,hs⟩ := twelve_of_rank h
  exact card_level s hs n

theorem level_preserved [Finite G] [T2Space G]
    [TopologicalSpace H] [IsTopologicalGroup H] (f : G →* H) (n : ℕ) :
    (level G n).map f ≤ level H n := by
  rintro _ ⟨x,hx,rfl⟩
  exact level_map (⟨f,continuous_of_discreteTopology⟩ : G →ₜ* H) hx
end

def stop (g : ℕ → ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => max m (g m)
  | n+1 => stop g (max m (g m)) n

theorem le_stop (g : ℕ → ℕ) (m k : ℕ) : max m (g m) ≤ stop g m k := by
  induction k generalizing m with
  | zero => exact le_rfl
  | succ k ih => exact (le_max_left _ _).trans (ih _)

theorem stabilize_finite [Finite G] (g : ℕ → ℕ) (m₀ k : ℕ)
    (N : ℕ → Subgroup G) (hN : Antitone N) (hk : Nat.card (N m₀) ≤ k) :
    ∃ m m', m₀ ≤ m ∧ m ≤ m' ∧ m' ≤ stop g m₀ k ∧ g m ≤ m' ∧ N m ≤ N m' := by
  induction k generalizing m₀ with
  | zero => exact False.elim ((Nat.card_pos (α := N m₀)).not_ge hk)
  | succ k ih =>
    let m₁ := max m₀ (g m₀)
    have hm : m₀ ≤ m₁ := le_max_left _ _
    by_cases hh : N m₀ ≤ N m₁
    · exact ⟨m₀,m₁,le_rfl,hm,le_stop _ _ _,le_max_right _ _,hh⟩
    have ht := Subgroup.card_lt_of_lt (lt_of_le_not_ge (hN hm) hh)
    obtain ⟨m,m',ha,hb,hc,hd,he⟩ := ih m₁ (by omega)
    exact ⟨m,m',hm.trans ha,hb,hc,hd,he⟩

def L (n : ℕ) (g : ℕ → ℕ) (m₀ : ℕ) := stop g m₀ (B n)

theorem stabilize [TopologicalSpace H] [IsTopologicalGroup H] [Finite H]
    (n : ℕ) (g : ℕ → ℕ) (m₀ : ℕ)
    (s : Fin 12 → H) (hs : Subgroup.closure (Set.range s) = ⊤)
    (N : ℕ → Subgroup H) (hN : Antitone N) :
    ∃ m m', m₀ ≤ m ∧ m ≤ m' ∧ m' ≤ L n g m₀ ∧ g m ≤ m' ∧
      N m ≤ N m' ⊔ level H n := by
  let q := QuotientGroup.mk' (level H n)
  let U := fun i => (N i).map q
  have hu : Antitone U := fun _ _ h => Subgroup.map_mono (hN h)
  have hb : Nat.card (U m₀) ≤ B n :=
    (U m₀).card_le_card_group.trans (card_level s hs n)
  obtain ⟨m,m',ha,hb,hc,hd,he⟩ := stabilize_finite g m₀ _ U hu hb
  refine ⟨m,m',ha,hb,hc,hd,?_⟩
  have hh : N m ≤ ((N m').map q).comap q := Subgroup.map_le_iff_le_comap.mp he
  rwa [Subgroup.comap_map_eq,show q.ker = level H n from QuotientGroup.ker_mk' _] at hh

theorem uniform_stabilization (n : ℕ) (g : ℕ → ℕ) (m₀ : ℕ) :
    ∃ l : ℕ, ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Finite H],
      Group.rank H ≤ 12 → ∀ N : ℕ → Subgroup H, Antitone N →
        ∃ m m', m₀ ≤ m ∧ m ≤ m' ∧ m' ≤ l ∧ g m ≤ m' ∧ N m ≤ N m' ⊔ level H n := by
  refine ⟨L n g m₀,?_⟩
  intro H _ _ _ _ h N hN
  obtain ⟨s,hs⟩ := twelve_of_rank h
  exact stabilize n g m₀ s hs N hN

end
end UnitDistance.BinaryTower.CoinFive.Cover
