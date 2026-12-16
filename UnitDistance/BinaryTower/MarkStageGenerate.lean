module

public import UnitDistance.BinaryTower.MarkStageChoice
public import UnitDistance.Upstream.Yamaguchi.ProCGroups.ProP.FinitePGroupMaximal

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000
set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

/-! The selected automorphisms generate in every finite two-group image.
The argument follows MixedTower.Local.Generation using a quadratic
generator as in BinaryTower.DirectFrattini. -/

noncomputable section

open scoped Classical
namespace UnitDistance.BinaryTower.ProfileDirect.MarkStage
namespace Letters

variable {K : Type} [Field K] [CharZero K]
local notation "Ω" => AlgebraicClosure K
local notation "G" => Gal(Ω/K)

open UnitDistance.MixedTower.Relations ClassFieldTower.ProP

omit [CharZero K] in
theorem fixed (z : Ω) (a : K) (hz : z^2 = algebraMap K Ω a)
    {I : Type} (x : I → G) (hx : ∀ q : classes K, (∀ i, q ∈ hidden (x i)) → q = 1)
    (h : ∀ i, x i z = z) : z ∈ (⊥ : IntermediateField K Ω) := by
  by_cases ha : a = 0
  · have : z = 0 := eq_zero_of_pow_eq_zero (by rw [hz,ha,map_zero] : z^2 = 0)
    exact this.symm ▸ zero_mem _
  let u := Units.mk0 a ha
  have hp : p u = 1 := hx (p u) fun i => (hidden_iff (x i) u z hz).mpr (h i)
  obtain ⟨v,hv⟩ := (QuotientGroup.eq_one_iff u (N := (powMonoidHom 2 : Kˣ →* Kˣ).range)).mp hp
  have hs : z^2 = (algebraMap K Ω (v:K))^2 := by
    rw [hz,← map_pow]
    exact congrArg (algebraMap K Ω) (show (v:K)^2 = a from congrArg Units.val hv).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with e|e
  · exact e.symm ▸ IntermediateField.algebraMap_mem _ _
  · exact e.symm ▸ neg_mem (IntermediateField.algebraMap_mem _ _)

theorem trivial_quadratic {I : Type} (x : I → G)
    (hx : ∀ q : classes K, (∀ i, q ∈ hidden (x i)) → q = 1)
    (L : IntermediateField K Ω) [FiniteDimensional K L]
    (h2 : Module.finrank K L = 2) (hL : ∀ i, x i ∈ L.fixingSubgroup) : L = ⊥ := by
  have hfree : Module.Free K L := Module.Free.of_divisionRing K L
  have : Algebra.IsQuadraticExtension K L := { toFree := hfree, finrank_eq_two' := h2 }
  apply le_bot_iff.mp
  intro z h
  let y : L := ⟨z,h⟩
  set t := Algebra.trace K L y
  set n := Algebra.norm K y
  set β : L := 2 * y - algebraMap K L t with hβdef
  have hsq := Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm K y
  have hβ : β ^ 2 = algebraMap K L (t^2-4*n) := by
    rw [hβdef,map_sub,map_mul,map_pow,map_ofNat]
    rw [Algebra.smul_def] at hsq
    linear_combination 4 * hsq
  have he : z = (1/2 : Ω) * ((β:Ω) + algebraMap K Ω t) := by
    have hc : (β:Ω) = 2*z - algebraMap K Ω t := by
      change L.val β = _
      rw [hβdef,map_sub,map_mul,map_ofNat,AlgHom.commutes]
      rfl
    rw [hc]
    ring
  have hb := fixed (L.val β) (t^2-4*n) (by rw [← map_pow,hβ,AlgHom.commutes]) x hx
    (fun i => (IntermediateField.mem_fixingSubgroup_iff _ _).mp (hL i) _ β.property)
  rw [he]
  exact mul_mem (div_mem (one_mem _) (ofNat_mem _ 2))
    (add_mem hb (IntermediateField.algebraMap_mem _ _))

theorem generates {I : Type} (x : I → G)
    (hx : ∀ q : classes K, (∀ i, q ∈ hidden (x i)) → q = 1) : Generates x := by
  intro D _ _ _ _ ρ hp hρ
  by_contra hn
  obtain ⟨M,hM,hsub⟩ := (eq_top_or_exists_le_coatom _).resolve_left hn
  let : M.Normal := isCoatom_normal_of_isPGroup hp hM
  let H := M.comap ρ.toMonoidHom
  have hop : IsOpen (H : Set G) := (isOpen_discrete (M : Set D)).preimage ρ.continuous
  let Hc : ClosedSubgroup G := ⟨H,H.isClosed_of_isOpen hop⟩
  let E := IntermediateField.fixedField H
  have he : E.fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField Hc
  let : FiniteDimensional K E :=
    (InfiniteGalois.isOpen_iff_finite E).mp (by rw [he]; exact hop)
  have hc : Module.finrank K E = 2 := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index,he,
      Subgroup.index_comap_of_surjective _ hρ]
    exact card_quotient_eq_prime_of_isCoatom_isPGroup hp hM
  have hbot := trivial_quadratic x hx E hc (fun i => by
    rw [he]
    exact hsub (Subgroup.subset_closure (Set.mem_range_self i)))
  rw [hbot,IntermediateField.finrank_bot] at hc
  contradiction

end Letters

end UnitDistance.BinaryTower.ProfileDirect.MarkStage
