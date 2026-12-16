module

public import UnitDistance.BinaryTower.CoinFiveFactor
public import UnitDistance.BinaryTower.CyclingRealize
public import UnitDistance.BinaryTower.StripJet

@[expose] public section

/-! The interpolating group algebra map and its quadratic jet
on the two selected finite quotients. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false
set_option backward.privateInPublic true
noncomputable section


open NumberField GroupAugmentation
open scoped NumberField
open DirectRelations.Eleven (LocalGal)

variable {j : Fin 2} {d L r m n : ℕ} {C : Cut}
    {M H : Type} [Field M] [Algebra k M] [Group H] [TopologicalSpace H]
    {p : LocalGal j →ₜ* H} {f : 𝓞 Direct.B →+* M} {a : H → M} {z : H → ℕ}
    {π : ∀ i, H →* Space M d C i r}

theorem Realized.kernel_le (h : Realized j d L r C p f a z π)
    (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ L) : (π n).ker ≤ (π m).ker := by
  obtain ⟨ψ,_,hψ⟩ := h.lower m n hm hmn hn
  intro x hx
  rw [MonoidHom.mem_ker,← hψ,show π n x = 1 from hx,map_one]

theorem Realized.factor_jet [Finite H] [CharP M 2] (h : Realized j d L r C p f a z π)
    (hc : C.firstBound = true) (hm : 2 ≤ m) (hmn : m ≤ n) (hn : n ≤ L)
    (hsize : m*2^(Nat.card (H ⧸ (π m).ker)) ≤ n) :
    ∃ (s : (H ⧸ (π n).ker) →* (H ⧸ (π m).ker))
      (π' : (H ⧸ (π n).ker) →* Space M d C n r)
      (φ : Space M d C n r →ₐ[M] A M (H ⧸ (π m).ker)),
      (∀ g, s (QuotientGroup.mk' _ g) = QuotientGroup.mk' _ g) ∧
      (∀ g, π' (QuotientGroup.mk' _ g) = π n g) ∧
      (∀ x, φ (π' x) = delta M (s x)) ∧
      Submodule.span M (Set.range π') = ⊤ ∧
      Nonempty (DirectGrowth.Jet.Data (fun i => φ (coeR M _ (alphabet d C n r i))) (d+1)) := by
  let q := QuotientGroup.mk' (π m).ker
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hker : q.ker = (π m).ker := QuotientGroup.ker_mk' _
  have he (x y : H) : π m x = π m y ↔ q x = q y := by
    rw [MonoidHom.eq_iff (π m),MonoidHom.eq_iff q,hker]
  obtain ⟨B,hB,hB',c,hb,hv⟩ := h.translations
  have hs := (h.linear n (by omega) hn).span h.clock c hb hv
  obtain ⟨φ,hφ,_⟩ := (h.closed m (by omega)).factor hq he hsize hn hs
  let s := QuotientGroup.lift (π n).ker q
    ((h.kernel_le (by omega : 0 < m) hmn hn).trans_eq hker.symm)
  let π' := QuotientGroup.lift (π n).ker (π n) le_rfl
  refine ⟨s,π',φ,fun _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective (π n).ker x
    exact hφ g
  · apply top_unique
    rw [← hs]
    exact Submodule.span_mono (by rintro _ ⟨g,rfl⟩; exact ⟨QuotientGroup.mk' _ g,rfl⟩)
  let π₂ := QuotientGroup.lift (π m).ker (π 2)
    (h.kernel_le (by decide : 0 < 2) hm (hmn.trans hn))
  obtain ⟨ψ,hψ,hψ'⟩ := h.lower 2 n (by decide) (hm.trans hmn) hn
  refine ⟨jetData hc (h.two.to_quotient _) q (π n) π₂ φ.toLinearMap (expand M ψ)
    hs hφ hψ' ?_⟩
  intro i
  exact congrArg (coeR M _) (congrFun hψ i)

end
end UnitDistance.BinaryTower.Presentation.Cycling
