module

public import UnitDistance.BinaryTower.CoinFiveLocalCalibrate
public import UnitDistance.BinaryTower.StripJetAdjusted
public import UnitDistance.BinaryTower.TransportEnumerate
public import UnitDistance.BinaryTower.TransportScale
public import UnitDistance.BinaryTower.TransportWitness

@[expose] public section

/-! Supply the local row collection in every calibrated coordinate system.
The row bound is proved over the local quotient. The square witness is
needed only for the push to the global quotient at the first dyad. -/

namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
open scoped Classical NumberField
open NumberField GroupAugmentation
open DirectRelations.Eleven (Γ Presentation)
open CoinFive.Cover
open SixGrowth (Character W hilbert)
open DirectGrowth (A8 A10 directPlan push binaryRows allRows)
open DirectGrowth.ExtendField (Vec)
open UnitDistance.BinaryTower.Presentation.CoinFox
  (T ev adjusted initial labels adjusted_chart initial_alphabet adjusted_labels adjusted_independent)
open UnitDistance.BinaryTower.Presentation.Cycling (Space alphabet coeR)
open CoinFive.Change (postFox)
open CoinFive (reading pull)
open DirectRelations (param digit)
open UnitDistance.BinaryTower.Ramification.Compare
local notation "k" => ZMod 2

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
noncomputable section

theorem provide (ℓ : Fin 2 → Set Γ) (P : Presentation)
    {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Fintype G]
    (q : Global ℓ →ₜ* G) (hq : Function.Surjective q) (c : Fin 9 → Character G)
    (j : Fin 2)
    {U K : Type} [Group U] [Fintype U] [Field K] [Algebra k K] [CharP K 2]
    {d n r M : ℕ} {C : UnitDistance.BinaryTower.Cut} {P' : List Row} {t : ℚ}
    (φ : Space K d C n r →ₐ[K] A K U)
    (ht : d+2 ≤ 12)
    (he : ∀ i, φ (coeR K _ (UnitDistance.BinaryTower.Presentation.Cycling.letters d C n (2^r) i)) ∈
      power K U 1)
    (hn : power K U n = ⊥)
    (hl : DirectGrowth.labels C (d+1) = true) (hf : d+1 = 8 ∨ d+1 = 10)
    (hL : 10 ≤ n) (hr : n < 2^r)
    (hu : IsPGroup 2 U) (hm : Nat.card U ≤ M) (hcard : 2 ≤ Nat.card U)
    (data : DirectGrowth.Jet.Data (fun i => φ (coeR K _ (alphabet d C n r i))) (d+1))
    (three : DirectGrowth.Jet.Three (fun i => φ (coeR K _ (alphabet d C n r i))) (d+1))
    (four : DirectGrowth.Jet.Four (fun i => φ (coeR K _ (alphabet d C n r i))) (d+1))
    (hbound : C.firstBound = true) (test : DirectGrowth.Test C (d+1) P' t)
    (ht' : 0 ≤ t) (hprice : t = if j = 0 then A8 else A10)
    (q' : U →* G) (l : Fin (d+2) → Source)
    (f : 𝓞 Direct.B →+* K) (hparam : f (param j) = 0)
    (hread : ∀ (i : Fin 9) (s : ℕ), reading (pull q' (c i)) (φ (coeR K _ (alphabet d C n r s))) =
      f (digit i) ^ (2 ^ (s%(d+1)))) :
    ∀ b : Fin (d+2) → Fin 12 → A K U,
      (∀ (i : Fin 9) (a : T d n),
      ∑ t : Fin 12, augmentation K U (adjusted φ ht he hn b a t) *
        algebraMap k K (augmentation k G
          (UnitDistance.BinaryTower.Presentation.CoinFox.pad ((fox ℓ P q hq).D ∘ l) t (idx i))) =
      reading (pull q' (c i)) (ev φ a)) →
      ∃ (Y : ℕ → Vec K U) (J : Finset ℕ),
        (∀ y ∈ labels C (2^r) (postFox ht b (initial φ ht he hn)).d, y ∈ allRows Y J) ∧
        SixGrowth.cost directPlan (W U) (binaryRows Y J) M ≤
          (if j = 0 then (A8:ℝ) else (A10:ℝ)) * hilbert directPlan U M ∧
        (∀ z : Source, (fox ℓ P q hq).D z ∈
          push q' (UnitDistance.BinaryTower.Presentation.CoinFox.pad ((fox ℓ P q hq).D ∘ l))
            (binaryRows Y J) → j = 0 → SquareWitness (matrix ℓ P q hq c z)) := by
  intro b hcal
  have p := adjusted_chart φ ht he hn hl hL hr hf b
  obtain ⟨Y,J,a,ι,e,hY,hi,ha,hlabels,hcover⟩ := Transport.enumerate_rows p hl
  refine ⟨Y,J,adjusted_labels φ ht he hn hl hL hr hf b hcover,?_,?_⟩
  · let _ : CharP (T d n) 2 := UnitDistance.BinaryTower.Presentation.char
      (UnitDistance.BinaryTower.Presentation.CoinFox.trunc _ n)
      (fun _ h => UnitDistance.BinaryTower.Presentation.down
        UnitDistance.BinaryTower.Presentation.X (Nat.succ_pos n) h)
    have hind := adjusted_independent φ ht he hn hl hL hr hf b data three four
    have hc := test.ranks ht' hu p e hind hcard hY ι hi ha
      (T:=binaryRows Y J) (fun _ hh => hh) hm
    rw [hprice] at hc
    split_ifs at hc ⊢ <;> exact hc
  · intro z hz hj
    let v := UnitDistance.BinaryTower.Presentation.CoinFox.pad ((fox ℓ P q hq).D ∘ l)
    let E := Direct.PairTest.squares (RingHom.id K) (fun i => f (digit i))
    apply Transport.square_witness f (by rw [← hj]; exact hparam)
    refine Transport.push_scale_labels q' v c E idx p hbound ?_ ?_ hlabels _ hz
    · intro s i
      exact hcal i _
    · intro s
      apply Submodule.subset_span
      refine ⟨s%(d+1),?_⟩
      funext i j
      change f (digit j) ^ (2^(s%(d+1))) * f (digit i) ^ (2^(s%(d+1))) =
        reading (pull q' (c i)) ((initial φ ht he hn).ev
          (UnitDistance.BinaryTower.Presentation.Cycling.orbit (2^r)
            (UnitDistance.BinaryTower.Presentation.CoinFox.y d n) s)) *
        reading (pull q' (c j)) ((initial φ ht he hn).ev
          (UnitDistance.BinaryTower.Presentation.Cycling.orbit (2^r)
            (UnitDistance.BinaryTower.Presentation.CoinFox.y d n) s))
      rw [← initial_alphabet,hread,hread,mul_comm]

end
end UnitDistance.BinaryTower.ProfileDirect.MarkStage
