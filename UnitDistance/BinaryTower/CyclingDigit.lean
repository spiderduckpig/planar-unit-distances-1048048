module

public import UnitDistance.BinaryTower.CyclingMoore

@[expose] public section

/-! Match each column of the interpolated algebra to the actual unit characters, including the Frobenius permutation of all translates. -/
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
    {M H : Type} [Field M] [Algebra k M] [Group H] [TopologicalSpace H]
    {p : LocalGal j →ₜ* H} {f : 𝓞 Direct.B →+* M} {a : H → M} {z : H → ℕ}
    {π : ∀ i, H →* Space M d C i r}

open GroupAugmentation
open CoinFive (reading reading_zero reading_delta)
variable {U : Type} [Group U]

theorem Realized.digit (h : Realized j d L r C p f a z π) (hn : 0 < n) (hl : n ≤ L)
    (φ : Space M d C n r →ₐ[M] A M U) (ψ : SixGrowth.Character U) (i : Fin 9)
    (hy : ∀ g, reading ψ (φ (π n (p g))) =
      algebraMap k M ((χ (Eleven.res j g)).toAdd (Fin.castAdd 2 i))) (s : ℕ) :
    reading ψ (φ (coeR M _ (alphabet d C n r s))) = f (DirectRelations.digit i)^(2^(s%(d+1))) := by
  obtain ⟨B,hb,hb',c,hc,hv⟩ := h.translations
  have hh := (h.linear n hn hl).reading_letter c hc hv φ ψ (f (DirectRelations.digit i))
    (by
      intro g hg
      obtain ⟨t,rfl⟩ := h.onto g
      rw [hy]
      exact h.signs t (by rw [hg]; exact Even.zero) i)
  let y := letters d C n (2^r)
  have hv : alphabet d C n r s - y (idx d s) ∈ F d C n (2^r) 2 :=
    orbit_linear y (by positivity) (unit_pow d C hn (hl.trans_lt h.fit)) _
  have hw : coeR M _ (alphabet d C n r s - y (idx d s)) ∈ layers M d C n r 2 :=
    Slope.Coordinates.base_mem _ M hv
  have hw' := reading_zero ψ (respects φ hw)
  rw [map_sub (coeR M _),map_sub φ,map_sub,sub_eq_zero] at hw'
  exact hw'.trans (hh ⟨s%(d+1),Nat.mod_lt s (Nat.succ_pos d)⟩)

theorem Realized.signs_on_letters (h : Realized j d L r C p f a z π)
    (hn : 0 < n) (hl : n ≤ L)
    (φ : Space M d C n r →ₐ[M] A M U) (q : H →* U)
    (hφ : ∀ x, φ (π n x) = delta M (q x))
    {G : Type} [Group G] (q' : U →* G) (c : Fin 9 → SixGrowth.Character G)
    (hc : ∀ i g, (c i).val (q' (q (p g))) =
      (χ (Eleven.res j g)).toAdd (Fin.castAdd 2 i)) :
    ∀ i : Fin 9, ∀ s,
      reading (CoinFive.pull q' (c i)) (φ (coeR M _ (alphabet d C n r s))) =
        f (DirectRelations.digit i)^(2^(s%(d+1))) := by
  intro i s
  refine h.digit hn hl φ _ i ?_ s
  intro g
  rw [hφ,reading_delta,← hc]
  rfl

end

end UnitDistance.BinaryTower.Presentation.Cycling
