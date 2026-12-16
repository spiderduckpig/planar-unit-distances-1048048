module

public import UnitDistance.BinaryTower.CoinFiveRank
public import UnitDistance.BinaryTower.DirectDrop

@[expose] public section

/-! Detect diagonal rank from residue-field products. It suffices to
know independence of any subset of the unsquared entries. -/
namespace UnitDistance.BinaryTower.CoinFive
open GroupAugmentation Module
open TenGrowth (k layer Coeff letter evaluate)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

variable {m r : ℕ} {F : Type} [Field F] [Algebra k F]

/-- Apply a residue-field functional to the symmetric product matrix. -/
def form (a : Fin m → F) : Module.Dual k F →ₗ[k] Coeff m where
  toFun l ij := l (a ij.1 * a ij.2)
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

variable {Q : Type} [Group Q]

/-- The coefficient of the high odd pole, tested on every functional
on the group algebra vanishing on the third augmentation power. -/
def PoleZero (v : Fin m → Q) (a : Fin m → F) : Prop :=
  ∀ l : Module.Dual k (A k Q), l ∈ (power k Q 3).dualAnnihilator →
    ∑ ij : Fin m × Fin m, l (letter v ij.1 * letter v ij.2) • (a ij.1 * a ij.2) = 0

theorem relations {v : Fin m → Q} {a : Fin m → F} (h : PoleZero v a) :
    LinearMap.range (form a) ≤ (power k Q 3).comap (evaluate v) := by
  rintro _ ⟨p,rfl⟩
  change evaluate v (form a p) ∈ power k Q 3
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro l hl
  have hh := congrArg p (h l hl)
  rw [map_zero] at hh
  change l (∑ ij : Fin m × Fin m, p (a ij.1 * a ij.2) •
    (letter v ij.1 * letter v ij.2)) = 0
  rw [map_sum]
  rw [map_sum] at hh
  apply Eq.trans _ hh
  apply Finset.sum_congr rfl
  intro ij _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm]

def pick (idx : Fin r → Fin m) : Vec m →ₗ[k] Vec r where
  toFun v := v ∘ idx
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Independent (a : Fin m → F) (idx : Fin r → Fin m) : Prop :=
  ∀ s : Finset (Fin r), s.Nonempty → (∑ i ∈ s, a (idx i)) ≠ 0

variable [CharP F 2]

theorem diagonal_top {a : Fin m → F} {idx : Fin r → Fin m} (h : Independent a idx) :
    ((LinearMap.range (form a)).map (diagonal m)).map (pick idx) = ⊤ := by
  by_contra h'
  obtain ⟨l,hl,he⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr h') inferInstance
  obtain ⟨s,hs⟩ := DirectGrowth.coordinates l
  have hn : s.Nonempty := by
    by_contra! hempty
    apply hl
    apply LinearMap.ext
    intro v
    rw [hs,hempty,Finset.sum_empty]
    rfl
  apply pow_ne_zero 2 (h s hn)
  rw [← Submodule.mem_bot k]
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro z _
  have hz : l (pick idx (diagonal m (form a z))) = 0 := by
    rw [← Submodule.mem_bot k,← he]
    exact ⟨_,⟨_,⟨_,⟨z,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  rw [hs] at hz
  change ∑ i ∈ s, z (a (idx i) * a (idx i)) = 0 at hz
  have hsq : (∑ i ∈ s, a (idx i)) ^ 2 = ∑ i ∈ s, a (idx i) ^ 2 :=
    map_sum (frobenius F 2) (fun i => a (idx i)) s
  rw [hsq,map_sum]
  simpa only [sq] using hz

def rows {v : Fin m → Q} (hv : Subgroup.closure (Set.range v) = ⊤)
    {a : Fin m → F} {idx : Fin r → Fin m} (hp : PoleZero v a) (h : Independent a idx) :
    Rows v r where
  span := hv
  space := LinearMap.range (form a)
  symmetric := by
    rintro _ ⟨p,rfl⟩ i j
    change p (a i * a j) = p (a j * a i)
    rw [mul_comm]
  vanish _ ha := relations hp ha
  rank := by
    have ht := Submodule.finrank_map_le (pick idx) ((LinearMap.range (form a)).map (diagonal m))
    rw [diagonal_top h,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at ht
    exact ht

end
end UnitDistance.BinaryTower.CoinFive
