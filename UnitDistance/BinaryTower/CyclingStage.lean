module

public import UnitDistance.BinaryTower.CyclingUnits
public import UnitDistance.BinaryTower.DirectCubicLabels
public import UnitDistance.BinaryTower.JetFourFactor
public import UnitDistance.BinaryTower.CyclingDigit
public import UnitDistance.BinaryTower.CoinFiveAssembly
public import UnitDistance.BinaryTower.CoinFiveStageFactor
public import UnitDistance.BinaryTower.StripJetProvide
public import UnitDistance.BinaryTower.CoinFiveLocalCalibrate

@[expose] public section

/-! Use the larger precision for relations and the smaller one for their price. Both are selected before the global quotient or its generators are fixed. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 1800000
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

open ProfileDirect.MarkStage (HasLocalStage LocalStage local_calibrated provide stage_factor)
open DirectGrowth (A8 A10)
open GroupAugmentation
variable [Finite H] [IsTopologicalGroup H] [DiscreteTopology H]

theorem Realized.stage {l : ℕ} (h : Realized j d L r C p f a z π)
    (hl : CoinFive.Cover.limit l ≤ L) (hf : d+1 = 8 ∨ d+1 = 10)
    (hbound : C.firstBound = true) (hcubic : CubicLabels C) (hquartic : QuarticLabels C)
    (hlabels : DirectGrowth.labels C (d+1) = true)
    {P' : List Row} {t : ℚ} (test : DirectGrowth.Test C (d+1) P' t)
    (ht' : 0 ≤ t) (hprice : t = if j = 0 then A8 else A10)
    (hdeg : j = 0 → d+1 = 8 := by decide) :
    HasLocalStage l j d := by
  obtain ⟨m,n,hm,hmn,hn,hsize,hcard,hkn⟩ := h.select hl
  let K := (π m).ker
  let N := (π n).ker
  let U := H ⧸ K
  let D' := H ⧸ N
  let δ : LocalGal j →ₜ* D' :=
    (⟨QuotientGroup.mk' N,continuous_of_discreteTopology⟩ : H →ₜ* D').comp p
  have hd : IsPGroup 2 D' := h.two.to_quotient N
  have hu : IsPGroup 2 U := h.two.to_quotient K
  have hs : Function.Surjective δ := (QuotientGroup.mk'_surjective N).comp h.onto
  have hk (x : LocalGal j) : x ∈ δ.toMonoidHom.ker ↔ π n (p x) = 1 :=
    QuotientGroup.eq_one_iff _
  have hn' : 0 < n := by omega
  refine ⟨D',inferInstance,inferInstance,δ,Nat.card U,?_,?_,?_,?_⟩
  · exact h.bounded.map (QuotientGroup.mk' N)
  · intro γ x hx
    exact (hk _).mpr (h.stable n γ x ((hk _).mp hx))
  · intro x hx
    exact h.sign_zero hn' hn x ((hk _).mp hx)
  intro ℓ hℓ P G hG hT hD hF q hq c hker hc B huB hgB σ hσ hσ' x hx
  let : Fintype U := Fintype.ofFinite U
  obtain ⟨q',hq'⟩ := stage_factor ℓ q hker j p h.onto K N hkn (by
    intro g hg
    rw [hℓ]
    exact ⟨g,(hk g).mpr hg,rfl⟩)
  obtain ⟨s,π',φ,hs',hπ',hφ,hspan,⟨data⟩,three,four⟩ :=
    h.factor_jetFour hbound hcubic hquartic (by omega : 4 ≤ m) hmn hn hsize
  have hmatch (g : LocalGal j) :
      q (ProfileDirect.MarkStage.quotient ℓ (Eleven.res j g)) = q' (s (δ g)) :=
    (hq' g).trans (congrArg q' (hs' (p g)).symm)
  have hdigit := h.signs_on_letters hn' hn φ (QuotientGroup.mk' K)
    (fun g => by rw [← hπ',hφ,hs']) q' c (by
      intro i g
      rw [← hq',hc])
  have ht : d+2 ≤ 12 := by omega
  have he := CoinFox.letters_power φ
  have hv : power M U n = ⊥ := CoinFox.vanish_power hu hcard
  have hu' : 2 ≤ Nat.card U :=
    (h.linear m (by omega) (hmn.trans hn)).card (by omega) h.clock
  let w := P.liftLetters j x
  refine ⟨?_,?_⟩
  · exact local_calibrated ℓ P q hq c j δ hd hℓ.le φ ht he hv hc hs σ hσ hσ' x hx
      w (P.liftLetters_spec j x) hu huB hgB s q' hmatch π' hφ hspan
      (provide ℓ P q hq c j φ ht he hv hlabels hf (by omega) (hn.trans_lt h.fit)
        hu huB hu' data three four hbound test ht' hprice q' w f h.at_param hdigit)
  · intro hj v hgen hdual
    have chart := CoinFox.initial_chart φ ht he hv hlabels (by omega) (hn.trans_lt h.fit) hf
    rw [hdeg hj] at chart
    refine ⟨CoinFive.rows_of_residue chart q' hgen hdual f (by rw [← hj]; exact h.at_param) ?_⟩
    intro i
    rw [← CoinFox.initial_alphabet]
    simpa only [Nat.zero_mod,pow_zero,pow_one] using hdigit i 0

end

end UnitDistance.BinaryTower.Presentation.Cycling
