module

public import UnitDistance.BinaryTower.CyclingMoore
public import UnitDistance.BinaryTower.CoinFiveFactorJet
public import UnitDistance.BinaryTower.CoinFiveCoverSelect
public import UnitDistance.BinaryTower.MarkStageDyadic

@[expose] public section

/-! Detect the unit characters on the kernel, then choose a pair of sufficiently large levels whose images agree modulo the prescribed characteristic subgroup. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open scoped TensorProduct Classical
open Slope Slope.Weights Slope.Fusion Module Finset
noncomputable section
open NumberField DirectRelations DirectRelations.Eleven
open scoped NumberField ValuativeRel
open Ramification.Compare.Transport
open UnitDistance.MixedTower.Local
open ProfileDirect.MarkStage (cap)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024

variable {j : Fin 2} {d L n m r : ℕ} {C : Cut}
    {M H : Type} [Field M] [CharP M 2] [Algebra k M] [Group H] [TopologicalSpace H]
    {p : LocalGal j →ₜ* H} {f : 𝓞 Direct.B →+* M} {a : H → M} {z : H → ℕ}
    {π : ∀ i, H →* Space M d C i r}

namespace Realized

theorem sign_zero (h : Realized j d L r C p f a z π) (hn : 0 < n) (hl : n ≤ L)
    (g : LocalGal j) (hg : π n (p g) = 1) (i : Fin 9) :
    (χ (Eleven.res j g)).toAdd (Fin.castAdd 2 i) = 0 := by
  obtain ⟨he,ha⟩ := (h.linear n hn hl).detect hn hg
  apply (algebraMap k M).injective
  rw [map_zero,h.signs _ he,ha]
  exact sum_eq_zero fun t _ => by rw [zero_pow (by positivity : (2:ℕ)^t.val ≠ 0),mul_zero]

theorem char_space (M : Type) [Field M] [Algebra k M] (d : ℕ) (C : Cut) (r : ℕ)
    (hn : 0 < n) : CharP (Space M d C n r) 2 := by
  obtain ⟨ε,_⟩ := one_test M d C r hn
  let : Nontrivial (Space M d C n r) := ⟨0,1,fun h => by
    have he := congrArg ε h
    rw [map_zero,map_one] at he
    exact zero_ne_one he⟩
  exact charP_of_injective_algebraMap (algebraMap k (Space M d C n r)).injective 2

variable [Finite H] [IsTopologicalGroup H] [DiscreteTopology H]

omit [CharP M 2] in
theorem select (h : Realized j d L r C p f a z π) {l : ℕ}
    (hl : CoinFive.Cover.limit l ≤ L) :
    ∃ m n, 100 ≤ m ∧ m ≤ n ∧ n ≤ L ∧
      m*2^(Nat.card (H ⧸ (π m).ker)) ≤ n ∧ Nat.card (H ⧸ (π m).ker) ≤ n ∧
      (π m).ker ≤ (π n).ker ⊔ CoinFive.Cover.level H (l+1) := by
  obtain ⟨s,hs⟩ := ProfileDirect.MarkStage.twelve j
  exact CoinFive.Cover.select_pair hl (fun i => p (s i)) (hs H p h.two h.onto) π
    (fun _ hm => char_space M d C r hm)
    (fun _ _ hm hmn hn => h.kernel_le hm hmn hn)
    (fun m hm hml => (h.linear m hm hml).vanish)

end Realized

end

end UnitDistance.BinaryTower.Presentation.Cycling
