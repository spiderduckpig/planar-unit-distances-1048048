module

public import UnitDistance.BinaryTower.CoinFiveLocalWords
public import UnitDistance.BinaryTower.CoinFiveFoxCalibrate

@[expose] public section

/-! The normalized local coordinate readings agree with all nine
global signs after lifting the actual local generators. -/
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true
noncomputable section

open DirectRelations.Eleven (Γ χ Presentation)
open UnitDistance.MixedTower.Groups (sourceGen)
open CoinFive.Cover
open GroupAugmentation
open SixGrowth (positive Character)
local notation "k" => ZMod 2

open SixGrowth (V W cost cost_sup hilbert row)
open DirectGrowth (Rows A8 A10 tD directPlan)
variable (ℓ : Fin 2 → Set Γ) (P : Presentation)
    {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Fintype G]
    (q : Global ℓ →ₜ* G) (hq : Function.Surjective q)

    (c : Fin 9 → Character G)

open Direct (B)
open DirectRelations (Support)
open DirectRelations.Eleven (LocalGal res)
open UnitDistance.MixedTower.Relations (Generates has_basis)
open UnitDistance.Sqrt241.ProP
variable {I D : Type} [Group D] [Finite D] [TopologicalSpace D] [DiscreteTopology D]
    {M : ℕ} (j : Fin 2) (δ : LocalGal j →ₜ* D) (hd : IsPGroup 2 D)
    (hℓ : ℓ j ⊆ res j '' (δ.toMonoidHom.ker : Set (LocalGal j)))

open UnitDistance.BinaryTower.Presentation.CoinFox (T ev adjusted initial labels calibrated)
open UnitDistance.BinaryTower.Presentation.Cycling (Ext coeR)
open CoinFive.Change (postFox)
open CoinFive (reading pull)
open DirectGrowth (push binaryRows allRows)
open DirectGrowth.ExtendField (Vec)

variable {U K : Type} [Group U] [Field K] [Algebra k K]
    {d n H : ℕ} {C : UnitDistance.BinaryTower.Cut}
    (φ : Ext K (UnitDistance.BinaryTower.Presentation.Cycling.D d C n H) →ₐ[K] A K U)
    (ht : d+2 ≤ 12) (he : ∀ i, φ (coeR K _ (UnitDistance.BinaryTower.Presentation.Cycling.letters d C n H i)) ∈ power K U 1)
    (hn : power K U n = ⊥)
    (hc : ∀ i g, (c i).val (q (quotient ℓ g)) = (χ g).toAdd (Fin.castAdd 2 i))


omit [Finite D] [TopologicalSpace D] [DiscreteTopology D] in
include hc in
theorem calibration_global (s : D →* U) (q' : U →* G)
    (g : Fin (d+2) → D) (l : Fin (d+2) → Source)
    (hg : ∀ i, q' (s (g i)) = q (quotient ℓ (P.π (l i))))
    (b : Fin (d+2) → Fin 12 → A K U)
    (h : ∀ (ψ : Character U) (a : T d n),
      reading ψ (ev φ a) = ∑ i : Fin (d+2),
        augmentation K U (adjusted φ ht he hn b a (Fin.castLE ht i)) *
          algebraMap k K (ψ.val (s (g i)))) :
    ∀ (i : Fin 9) (a : T d n),
      ∑ t : Fin 12, augmentation K U (adjusted φ ht he hn b a t) *
        algebraMap k K (augmentation k G
          (UnitDistance.BinaryTower.Presentation.CoinFox.pad ((fox ℓ P q hq).D ∘ l) t (idx i))) =
      reading (pull q' (c i)) (ev φ a) := by
  intro i a
  rw [h]
  symm
  refine Fintype.sum_of_injective (Fin.castLE ht) ?_ _ _ ?_ ?_
  · intro i j e
    exact Fin.ext (congrArg (fun a : Fin 12 => a.val) e)
  · intro t ht'
    have hn' : ¬ t.val < d+2 := fun h => ht' ⟨⟨t.val,h⟩,rfl⟩
    simp [UnitDistance.BinaryTower.Presentation.CoinFox.pad,hn']
  intro t
  rw [UnitDistance.BinaryTower.Presentation.CoinFox.pad_cast,Function.comp_apply,fox_aug]
  simp only [pull,Function.comp_apply,hg,hc]

theorem without_pivot (σ : LocalGal j) (hσ : δ σ = 1)
    (x : Fin (d+2) → LocalGal j)
    (hx : Generates (Fin.cons σ x : Fin (d+2+1) → LocalGal j))
    (hs : Function.Surjective δ) (hd : IsPGroup 2 D) :
    Subgroup.closure (Set.range fun i => δ (x i)) = ⊤ := by
  apply top_unique
  rw [← hx D δ hd hs]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨i,rfl⟩
  dsimp only
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero,hσ]; exact Subgroup.one_mem _
  | succ i => rw [Fin.cons_succ]; exact Subgroup.subset_closure ⟨i,rfl⟩

include hd hℓ hc in
theorem local_calibrated [Fintype U] [CharP K 2] (hs : Function.Surjective δ)
    (σ : LocalGal j)
    (hσ : δ σ = 1) (hσ' : P.π (sourceGen (Fin.natAdd 9 j)) = res j σ)
    (x : Fin (d+2) → LocalGal j)
    (hx : Generates (Fin.cons σ x : Fin (d+2+1) → LocalGal j))
    (l : Fin (d+2) → Source) (hl : ∀ i, P.π (l i) = res j (x i))
    (hu : IsPGroup 2 U) (hm : Nat.card U ≤ M) (hG : Nat.card G ≤ M)
    (s : D →* U) (q' : U →* G) (hq' : ∀ g, q (quotient ℓ (res j g)) = q' (s (δ g)))
    (π : D →* Ext K (UnitDistance.BinaryTower.Presentation.Cycling.D d C n H))
    (hπ : ∀ a, φ (π a) = delta K (s a))
    (hspan : Submodule.span K (Set.range π) = ⊤)
    (provide : ∀ b : Fin (d+2) → Fin 12 → A K U,
      (∀ (i : Fin 9) (a : T d n),
      ∑ t : Fin 12, augmentation K U (adjusted φ ht he hn b a t) *
        algebraMap k K (augmentation k G
          (UnitDistance.BinaryTower.Presentation.CoinFox.pad ((fox ℓ P q hq).D ∘ l) t (idx i))) =
      reading (pull q' (c i)) (ev φ a)) →
      ∃ (r : ℕ → Vec K U) (J : Finset ℕ),
        (∀ y ∈ labels C H (postFox ht b (initial φ ht he hn)).d, y ∈ allRows r J) ∧
        SixGrowth.cost directPlan (W U) (binaryRows r J) M ≤
          (if j = 0 then (A8:ℝ) else (A10:ℝ)) * hilbert directPlan U M ∧
        (∀ z : Source, (fox ℓ P q hq).D z ∈
          push q' (UnitDistance.BinaryTower.Presentation.CoinFox.pad ((fox ℓ P q hq).D ∘ l))
            (binaryRows r J) → j = 0 → SquareWitness (matrix ℓ P q hq c z))) :
    Nonempty (LocalRows ℓ P q hq c M j) := by
  let g := fun i => δ (x i)
  have hg : Subgroup.closure (Set.range g) = ⊤ := without_pivot j δ σ hσ x hx hs hd
  obtain ⟨b,Δ,h1,hΔ,hw,hcal⟩ := calibrated φ ht he hn hu π s hπ hspan g hg
  have hmatch (i : Fin (d+2)) : q' (s (g i)) = q (quotient ℓ (P.π (l i))) := by
    rw [hl,hq']
  obtain ⟨r,J,hr,hcost,hsq⟩ := provide b
    (calibration_global ℓ P q hq c φ ht he hn hc s q' g l hmatch b hcal)
  exact local_of_pivot ℓ P q hq c j δ hd hℓ ht σ hσ hσ' x hx l hl hu hm hG s q' hq'
    _ Δ h1 hΔ hw r J hr hcost hsq

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
