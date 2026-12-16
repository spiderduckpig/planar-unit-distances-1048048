module

public import UnitDistance.BinaryTower.DirectPush
public import UnitDistance.BinaryTower.DirectRanks

@[expose] public section

/-! Only the local group needs to detect the seven directions and
their brackets. Descend the local relation space to binary coefficients
before transporting it along an arbitrary group homomorphism. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation DirectCode ExtendField
open TenGrowth (k)
open BasisChange
noncomputable section
section
variable {K G : Type} [Field K] [Algebra k K] [Group G]

abbrev allRows (b : ℕ → Vec K G) (J : Finset ℕ) :=
  rowSpace K (fun n => (power K G n).toAddSubgroup) b J

def binaryRows (b : ℕ → Vec K G) (J : Finset ℕ) : Submodule k (SixGrowth.V G) where
  carrier := {v | liftVec K v ∈ allRows b J}
  zero_mem' := by
    change liftVec K (0 : SixGrowth.V G) ∈ allRows b J
    rw [show liftVec K (0 : SixGrowth.V G) = 0 by funext j; exact map_zero _]
    exact Submodule.zero_mem _
  add_mem' {x y} hx hy := by
    change liftVec K (x+y) ∈ allRows b J
    rw [show liftVec K (x+y) = liftVec K x + liftVec K y by
      funext j; exact map_add _ _ _]
    exact Submodule.add_mem _ hx hy
  smul_mem' c x hx := by
    rcases (by decide : ∀ c : k, c = 0 ∨ c = 1) c with rfl | rfl
    · rw [zero_smul]
      change liftVec K (0 : SixGrowth.V G) ∈ allRows b J
      rw [show liftVec K (0 : SixGrowth.V G) = 0 by funext j; exact map_zero _]
      exact Submodule.zero_mem _
    · rwa [one_smul]

omit [Algebra k K] in
theorem allRows_mul {b : ℕ → Vec K G} {J : Finset ℕ}
    {x : Vec K G} (hx : x ∈ allRows b J) (a : A K G) :
    a • x ∈ allRows b J := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,hi,r,_,rfl⟩ := h
    exact Submodule.subset_span ⟨i,hi,a*r,by trivial,(mul_smul ..).symm⟩
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [smul_comm a c]
    exact Submodule.smul_mem _ c hx

theorem stable_binary (b : ℕ → Vec K G) (J : Finset ℕ) :
    Induce.Stable (binaryRows b J) := by
  intro g x hx
  change liftVec K (fun j => delta k g * x j) ∈ allRows b J
  have he : liftVec K (fun j => delta k g * x j) = delta K g • liftVec K x := by
    funext j
    change includeK K G (delta k g*x j) = delta K g * includeK K G (x j)
    rw [map_mul,delta_map]
  rw [he]
  exact allRows_mul (show liftVec K x ∈ allRows b J from hx) _

end

variable {K G U : Type} [Field K] [Algebra k K] [CharP K 2] [Group G] [Fintype G]
    [Ring U] [CharP U 2] {J : Finset ℕ} {a : ℕ → ℕ} {W : ℕ → AddSubgroup U}
    {x : ℕ → U} {u : U} {L f : ℕ} {C : Cut} {P : List Row} {t : ℚ}
    {b : ℕ → Vec K G}
    {D : Fox W (fun n => (rows K G (n+1)).toAddSubgroup) (A K G)}
    {Y : Type} [Group Y] [Fintype Y]

theorem Test.induce (test : Test C f P t) (ht : 0 ≤ t)
    (hG : IsPGroup 2 G)
    (p : Chart D (fun n => (power K G n).toAddSubgroup) x u L f)
    (e : ∀ i, available f i = true → ∀ l < f,
      slot f i l ∈ J ∧ a (slot f i l) = DirectCode.degree i ∧
      b (slot f i l) = baseRow D x L i l)
    (he : ∀ i, available f i = true → ∀ l < f, BasisChange.Independent (localBasis D x L f i l))
    (hN : 2 ≤ Nat.card G)
    (hb : ∀ j ∈ J, b j ∈ rows K G (a j))
    (ι : ℕ → Fin f × ℕ) (hi : Set.InjOn ι J) (ha : ∀ i ∈ J, C.Accept (ι i).2 (a i))
    (q : G →* Y) (v : Fin 12 → SixGrowth.V Y) (hy : IsPGroup 2 Y)
    {M : ℕ} (hm : Nat.card G ≤ M) (hn : Nat.card Y ≤ M) :
    SixGrowth.cost directPlan (SixGrowth.W Y) (push q v (binaryRows b J)) M ≤
      (t:ℝ) * SixGrowth.hilbert directPlan Y M := by
  exact push_bound directPlan q v hG hy hm hn (stable_binary _ _)
    (test.ranks ht hG p e he hN hb ι hi ha (fun _ hr => hr) hm)

end

end UnitDistance.BinaryTower.DirectGrowth
