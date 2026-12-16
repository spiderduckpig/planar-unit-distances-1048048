module

public import UnitDistance.MixedTower.Base.Labels.Pair

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# The converse quadratic norm criterion
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Labels
open scoped ValuativeRel
open LocalFieldTheory LocalClassFieldTheory UnitDistance.MixedTower.Local
open UnitDistance.Sqrt241.Relation UnitDistance.Multiquadratic

variable {K : Type} [Field K] [CharZero K]

theorem quadratic_norm {L : Type} [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (h2 : Module.finrank K L = 2) (d : K) (hd : ¬ IsSquare d) (z : L)
    (hz : z^2 = algebraMap K L d) (w : L) :
    ∃ a b : K, a^2 - d*b^2 = Algebra.norm K w := by
  classical
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hc : Nat.card Gal(L/K) = 2 := (IsGalois.card_aut_eq_finrank K L).trans h2
  have : Nontrivial Gal(L/K) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [← Nat.card_eq_fintype_card,hc]; decide)
  obtain ⟨g,hg⟩ := exists_ne (1 : Gal(L/K))
  have hgal : (Finset.univ : Finset Gal(L/K)) = {1,g} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ,← Nat.card_eq_fintype_card,hc,Finset.card_pair (Ne.symm hg)]
  have fixed (x : L) (hx : g x = x) : ∃ a : K, algebraMap K L a = x := by
    apply IntermediateField.mem_bot.mp
    apply (IsGalois.mem_bot_iff_fixed x).mpr
    intro σ
    have h := Finset.mem_univ σ
    rw [hgal,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · rfl
    · exact hx
  have hneg : g z = -z := by
    have hs : (g z)^2 = z^2 := by rw [← map_pow,hz,g.commutes]
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left
    intro h
    obtain ⟨a,ha⟩ := fixed z h
    apply hd
    refine ⟨a,(algebraMap K L).injective ?_⟩
    rw [map_mul,ha,← sq,hz]
  have hn : z ≠ 0 := by
    intro h
    apply hd
    refine ⟨0,(algebraMap K L).injective ?_⟩
    rw [← hz,h,map_mul,map_zero]
    ring
  have hg2 : g (g w) = w := by
    have hs : g ^ Nat.card Gal(L/K) = 1 := pow_card_eq_one'
    rw [hc,sq] at hs
    exact congrArg (fun f : Gal(L/K) => f w) hs
  obtain ⟨a,ha⟩ := fixed ((w + g w) / 2) (by rw [map_div₀,map_add,map_ofNat,hg2,add_comm])
  obtain ⟨b,hb⟩ := fixed ((w - g w) / (2*z)) (by
    rw [map_div₀,map_sub,map_mul,map_ofNat,hg2,hneg,mul_neg,div_neg,← neg_div,neg_sub])
  refine ⟨a,b,(algebraMap K L).injective ?_⟩
  rw [Algebra.norm_eq_prod_automorphisms,hgal,Finset.prod_pair (Ne.symm hg),
    AlgEquiv.one_apply,map_sub,map_pow,map_mul,map_pow,ha,hb,← hz]
  field_simp
  ring

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem reads_not_norm {σ : Gal(AlgebraicClosure K/K)} {u : Kˣ}
    (hσ : HasArtin K σ u) {d : K} (hd : ¬ IsSquare d)
    (h : ∀ a b : K, a^2 - d*b^2 ≠ (u : K)) : Reads σ d 1 := by
  apply reads_one_of_root
  intro he
  let E := IntermediateField.adjoin K ({sqrtRoot d} : Set (AlgebraicClosure K))
  let : FiniteDimensional K E := IntermediateField.adjoin.finiteDimensional (sqrtRoot_isIntegral d)
  have h2 : Module.finrank K E = 2 := finrank_adjoin_sqrtRoot d hd
  let : Algebra.IsQuadraticExtension K E := { finrank_eq_two' := h2 }
  let : IsGalois K E := Algebra.IsQuadraticExtension.isGalois K E
  have hfix : σ ∈ E.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    unfold E at hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => rwa [Set.mem_singleton_iff.mp hx]
    | algebraMap x => exact σ.commutes _
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | mul x y _ _ hx hy => rw [map_mul,hx,hy]
    | inv x _ hx => rw [map_inv₀,hx]
  rw [← IntermediateField.restrictNormalHom_ker,MonoidHom.mem_ker] at hfix
  have hu : u ∈ (localArtinMonoidHom K E).ker := by
    rw [MonoidHom.mem_ker,← hσ E,hfix,map_one]
  rw [localArtinMonoidHom_ker] at hu
  obtain ⟨w,hw⟩ := hu
  let z : E := ⟨sqrtRoot d,IntermediateField.mem_adjoin_simple_self _ _⟩
  have hz : z^2 = algebraMap K E d := by apply Subtype.ext; exact sqrtRoot_sq d
  obtain ⟨a,b,hab⟩ := quadratic_norm h2 d hd z hz (w : E)
  apply h a b
  rw [hab,← hw,normUnits_apply_coe]

end UnitDistance.MixedTower.Base.Labels
