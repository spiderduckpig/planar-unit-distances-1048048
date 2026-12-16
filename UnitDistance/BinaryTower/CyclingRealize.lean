module

public import UnitDistance.BinaryTower.CyclingRead
public import UnitDistance.BinaryTower.TransportAssemble

@[expose] public section

/-! Construct the compatible finite representations on actual absolute dyadic Galois groups. The two degrees use a common proof. -/
namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 1400000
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

open Slope.Coordinates Slope.Coordinates.Place

structure Realized (j : Fin 2) (d L r : ℕ) (C : Cut)
    {M H : Type} [Field M] [Algebra k M] [Group H] [TopologicalSpace H]
    (p : LocalGal j →ₜ* H) (f : 𝓞 Direct.B →+* M) (a : H → M) (z : H → ℕ)
    (π : ∀ m, H →* Space M d C m r) : Prop where
  two : IsPGroup 2 H
  onto : Function.Surjective p
  bounded : Through p.toMonoidHom (cap j)
  stable : ∀ m, ∀ γ : Gal((LocalClosure j)/(SmallAdic j)), ∀ g, π m (p g) = 1 →
    π m (p (action (SmallAdic j) (Adic j) (LocalClosure j) γ g)) = 1
  at_param : f (DirectRelations.param j) = 0
  signs : ∀ g, Even (z (p g)) → ∀ i : Fin 9,
    algebraMap k M ((χ (Eleven.res j g)).toAdd (Fin.castAdd 2 i)) =
      ∑ t : Fin (d+1), f (digit i)^(2^t.val) * (a (p g))^(2^t.val)
  translations : ∃ B : Type, ∃ (_ : Field B) (_ : Fintype B) (c : B →+* M),
    Fintype.card B = 2^(d+1) ∧ ∀ t : B, ∃ g : H, z g = 0 ∧ a g = c t
  clock : ∃ g, z g = 1
  fit : L < 2^r
  linear : ∀ m, 0 < m → m ≤ L → LinearTerm a z (π m)
  closed : ∀ m, 0 < m → CoinFive.Interpolate.Closure M π m L
  lower : ∀ m n, 0 < m → m ≤ n → n ≤ L →
    ∃ φ : D d C n (2^r) →ₐ[k] D d C m (2^r),
      φ ∘ alphabet d C n r = alphabet d C m r ∧ (∀ g, expand M φ (π n g) = π m g)

theorem realize (j : Fin 2) (d : ℕ) (hd : d+1 = 2*(4+j.val))
    (C : Cut) (hz : (C.a:ℝ)/C.b ≤ cap j)
    {L r : ℕ} (hl : 0 < L) (hr : L < 2^r) :
    ∃ M H : Type, ∃ (_ : Field M) (_ : CharP M 2) (_ : Algebra k M)
      (_ : Group H) (_ : Finite H) (_ : TopologicalSpace H) (_ : IsTopologicalGroup H)
      (_ : DiscreteTopology H) (p : LocalGal j →ₜ* H)
      (f : 𝓞 Direct.B →+* M) (a : H → M) (z : H → ℕ)
      (π : ∀ m, H →* Space M d C m r), Realized j d L r C p f a z π := by
  let x := alphabet d C L r
  let N := (d+1)*2^r
  let : CharP (D d C L (2^r)) 2 := char d C _ hl
  have hp : 0 < r := by by_contra! h; rw [show r=0 by omega,pow_zero] at hr; omega
  have hN : 0 < N := by unfold N; positivity
  have hx : ∀ i, x (i+N) = x i := period (unit_pow d C hl hr)
  obtain ⟨u,hu⟩ := cycle_dual d C hl hr
  let y (b : Type) [Field b] [Fintype b] [CharP b 2] : ground b x N :=
    coord (rational b) (coeffs b) hN hx (u 0)
  have g := orb_weight (letters d C L (2^r)) (2^r)
  have h₀ : (F d C L (2^r) 0).toAddSubgroup = ⊤ := by unfold F letters; rw [Presentation.whole]; rfl
  have he : (F d C L (2^r) (L+1)).toAddSubgroup = ⊥ := by rw [terminal]; rfl
  have hy (b : Type) [Field b] [Fintype b] [CharP b 2] :
      (y b)^(2^(d+1)) + y b = pole b x N := by
    let : CharP (Laurent b) 2 := charP_of_injective_ringHom (algebraMap b (Laurent b)).injective 2
    exact seed_root (coeffs b) hN hx (Slope.Coordinates.parameter b) g hu (Nat.succ_pos d)
  obtain ⟨b,hb,hb',hb'',M,hM,hM',hM'',hM₀,v,H,hH,hH',hH₁,hH₂,hH₃,z,p,f,h⟩ :=
    concrete j d hd r hp g he h₀ (equations _ C _ _) hx hz y hy
  obtain ⟨π,hπ,h0,hs⟩ := systems H (coeffs b) hl hr v (Slope.Coordinates.parameter b)
    h.pole z h.one h.add h.conj h.act
  refine ⟨M,H,hM,hM',hM'',inferInstance,hH',hH₁,hH₂,hH₃,p,f,
    fun σ : H => σ.val (v (y b)) - v (y b),z,π,
    h.two,h.onto,h.bounded,?_,h.param,h.signs,h.translations,h.tick,hr,
    read_family hl hr hu v H z π hπ,?_,?_⟩
  · intro m γ g hg
    obtain ⟨σ,hσ⟩ := h.conjugation γ
    rw [hσ]; exact hs m σ (p g) hg
  · intro m hm
    let : CharP (Laurent b) 2 := charP_of_injective_ringHom (algebraMap b (Laurent b)).injective 2
    let : CharP (ground b x N) 2 := by infer_instance
    exact hπ.closure hr (a:=pole b x N) rfl (fun σ => (h.pole σ.val).symm) h.two h0 hm
  intro m n hm hmn hn
  obtain ⟨φ,hx,ht,_,_⟩ := reduction d C hm hmn (by omega : m < 2^r)
  exact ⟨φ,hx,fun σ =>
    (hπ n (by omega) hn σ).restrict (hπ m hm (by omega) σ) φ hx ht⟩

end

end UnitDistance.BinaryTower.Presentation.Cycling
