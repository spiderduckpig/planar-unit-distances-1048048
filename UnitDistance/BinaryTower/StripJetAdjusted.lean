module

public import UnitDistance.BinaryTower.StripJetRows

/-! Row coverage and local independence for the actual adjusted Fox map. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.CoinFox
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Module Finset
noncomputable section

open GroupAugmentation
open DirectCode (Chart available localBasis)
open Cycling (Space D letters orbit alphabet clock coeR equation)
open CoinFive.Change (postFox)
open DirectGrowth (allRows)
open DirectGrowth.ExtendField (Vec)

variable {M V : Type} [Field M] [Algebra k M] [Group V]
    {d n r : ℕ} {C : Cut}
    (φ : Space M d C n r →ₐ[M] A M V) (ht : d+2 ≤ 12)
    (he : ∀ i, φ (coeR M _ (letters d C n (2^r) i)) ∈ power M V 1)
    (hn : power M V n = ⊥)
    (hl : DirectGrowth.labels C (d+1) = true) (hL : 10 ≤ n)
    (hr : n < 2^r) (hf : d+1 = 8 ∨ d+1 = 10)
    (b : Fin (d+2) → Fin 12 → A M V)

theorem adjusted_vanish (j m : ℕ) (h : label C n j m) (s : ℕ) :
    (postFox ht b (initial φ ht he hn)).ev (equation d (y d n) (2^r) n s j m) = 0 := by
  let p := drop d C n (2^r)
  have hz : p (equation d (y d n) (2^r) n s j m) = 0 :=
    (Cycling.map_eq d p.toRingHom (y d n) s j m).trans
      ((law _ _ _).mp (Cycling.equations d C n (2^r)) s j m h)
  change φ (coeR M _ (p _)) = 0
  rw [hz,map_zero,map_zero]

include hl hL hr hf

theorem adjusted_labels {Y : ℕ → Vec M V} {J : Finset ℕ}
    (hb : ∀ s < d+1, ∀ j m, label C n j m →
      ∃ i ∈ J, Y i = (postFox ht b (initial φ ht he hn)).d (equation d (y d n) (2^r) n s j m))
    (z : Vec M V) (hz : z ∈ labels C (2^r) (postFox ht b (initial φ ht he hn)).d) :
    z ∈ allRows Y J := by
  have p := adjusted_chart φ ht he hn hl hL hr hf b
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s,j,m,h,rfl⟩ := hz
    exact p.all_translates (C:=C) (adjusted_vanish φ ht he hn b) hb s j m h
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact DirectGrowth.allRows_mul hx a

theorem adjusted_independent
    (data : DirectGrowth.Jet.Data (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1))
    (three : DirectGrowth.Jet.Three (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1))
    (four : DirectGrowth.Jet.Four (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1)) :
    ∀ i, available (d+1) i = true → ∀ l < d+1,
      DirectGrowth.BasisChange.Independent
        (localBasis (postFox ht b (initial φ ht he hn)) (orbit (2^r) (y d n)) n (d+1) i l) := by
  have p := adjusted_chart φ ht he hn hl hL hr hf b
  have hh : (postFox ht b (initial φ ht he hn)).ev ∘ orbit (2^r) (y d n) =
      fun i => φ (coeR M _ (alphabet d C n r i)) := funext fun i =>
    (initial_alphabet φ ht he hn i).symm
  apply p.jet_independent
  · rw [hh]; exact data
  · rw [hh]; exact three
  · rw [hh]; exact four

end
end UnitDistance.BinaryTower.Presentation.CoinFox
