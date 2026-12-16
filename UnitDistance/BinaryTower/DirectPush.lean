module

public import UnitDistance.BinaryTower.GroupPrice
public import UnitDistance.BinaryTower.DiagonalCost

@[expose] public section

/-! Transport a local subspace of relations to global Fox coordinates.
The homomorphism can have both kernel and cokernel. Stability is preserved
under this change of coordinates. Arbitrary redundant rows cost at most t
each, allowing two valuation pivots and the twelfth dummy coordinate. -/
namespace UnitDistance.BinaryTower.DirectGrowth
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

open GroupAugmentation Finset
open TenGrowth (k)
open SixGrowth (V W row cost seen hilbert)
open scoped Classical
noncomputable section

variable {U G : Type} [Group U] [Group G]

def push (f : U →* G) (v : Fin 12 → V G) (L : Submodule k (V U)) :
    Submodule k (V G) := (Induce.extended f L).map (Induce.substitute v)

theorem push_mem (f : U →* G) (v : Fin 12 → V G) {L : Submodule k (V U)}
    {x : V U} (hx : x ∈ L) :
    (fun j => ∑ i, induced k U f (x i) * v i j) ∈ push f v L := by
  refine ⟨Induce.send f 1 x, Submodule.subset_span ⟨1,x,hx,rfl⟩,?_⟩
  funext j
  change ∑ i, (1 : A k G) * induced k U f (x i) * v i j = _
  simp

theorem push_stable (f : U →* G) (v : Fin 12 → V G) (L : Submodule k (V U))
    (y : V G) (hy : y ∈ push f v L) : LinearMap.range (row y) ≤ push f v L := by
  obtain ⟨x,hx,rfl⟩ := hy
  rintro _ ⟨a,rfl⟩
  refine ⟨(fun j => a * x j),?_,?_⟩
  · change x ∈ Submodule.span k _ at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨b,z,hz,rfl⟩ := h
      exact Submodule.subset_span ⟨a*b,z,hz,by funext j; exact mul_assoc a b _⟩
    | zero =>
      simp only [Pi.zero_apply,mul_zero]
      exact (Induce.extended f L).zero_mem
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply,mul_add]
      exact (Induce.extended f L).add_mem hx hy
    | smul c x _ hx =>
      simp only [Pi.smul_apply,mul_smul_comm]
      exact (Induce.extended f L).smul_mem c hx
  · funext j
    change (∑ i, a * x i * v i j) = a * ∑ i, x i * v i j
    simp only [Finset.mul_sum,mul_assoc]

theorem push_bound [Fintype U] [Fintype G] (P : Plan) (f : U →* G) (v : Fin 12 → V G)
    (hu : IsPGroup 2 U) (hg : IsPGroup 2 G) {M : ℕ} (hm : Nat.card U ≤ M)
    (hn : Nat.card G ≤ M) {L : Submodule k (V U)} (hl : Induce.Stable L)
    {c : ℝ} (hc : cost P (W U) L M ≤ c * hilbert P U M) :
    cost P (W G) (push f v L) M ≤ c * hilbert P G M :=
  Induce.extension P f hl v hu hg hm hn hc

theorem single_price [Fintype G] (P : Plan) (x : V G) (M : ℕ) :
    cost P (W G) (LinearMap.range (row x)) M ≤ (P.t:ℝ)*hilbert P G M := by
  rw [← SixGrowth.algebra_mass]
  apply SixGrowth.weight_le
  intro n _
  apply Nat.cast_le.mpr
  rw [← Submodule.map_top,← Submodule.map_comp]
  apply Induce.map_dim
  intro a ha
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro j _
  exact mul_mem_right k G n _ _ ha.2

theorem spare_price [Fintype G] (P : Plan) {d : ℕ} (x : Fin d → V G) (M : ℕ) :
    cost P (W G) (⨆ i, LinearMap.range (row (x i))) M ≤
      d*(P.t:ℝ)*hilbert P G M := by
  have h (S : Finset (Fin d)) :
      cost P (W G) (⨆ i ∈ S, LinearMap.range (row (x i))) M ≤
        S.card*((P.t:ℝ)*hilbert P G M) := by
    induction S using Finset.induction_on with
    | empty =>
      have he (i : ℕ) : seen (W G) ⊥ i = 0 := by simp [seen]
      simp [cost,SixGrowth.weighted,he]
    | @insert i S hi ih =>
      rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,
        Finset.iSup_insert]
      exact (SixGrowth.cost_sup P _ _ _ _).trans (add_le_add (single_price P _ _) ih)
  simpa only [mem_univ,iSup_pos,Finset.card_univ,Fintype.card_fin,mul_assoc] using h univ

end

end UnitDistance.BinaryTower.DirectGrowth
