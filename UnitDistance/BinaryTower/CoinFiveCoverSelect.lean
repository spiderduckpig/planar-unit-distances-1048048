module

public import UnitDistance.BinaryTower.CoinFiveCoverStabilize
public import Mathlib.Algebra.CharP.Two

@[expose] public section

/-! A level-i element fixes every suffix product of length m-i.
This puts level m in the representation kernel without a bound
on the size of the coefficient field. -/
namespace UnitDistance.BinaryTower.CoinFive.Cover
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section


variable {H R : Type} [Group H] [Ring R] [CharP R 2]

theorem suffix_fixed (π : H →* R) {m : ℕ}
    (zero : ∀ l : List H, l.length = m+1 → (l.map (fun g => π g - 1)).prod = 0)
    {i : ℕ} {a : H} (ha : a ∈ series H i) (l : List H) (hl : i + l.length = m) :
    π a * (l.map (fun g => π g - 1)).prod = (l.map (fun g => π g - 1)).prod := by
  induction i generalizing a l with
  | zero =>
    have hz := zero (a::l) (by simp [← hl])
    rw [List.map_cons,List.prod_cons,sub_mul,one_mul,sub_eq_zero] at hz
    exact hz
  | succ i ih =>
    rw [series,squares] at ha
    induction ha using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨x,hx,rfl⟩ := hx
      have h := ih hx (x::l) (by rw [List.length_cons]; omega)
      rw [List.map_cons,List.prod_cons,sub_mul,one_mul,mul_sub,CharTwo.sub_eq_add,
        CharTwo.sub_eq_add,add_comm (π x * (π x * _)),add_right_inj] at h
      simpa only [sq,map_mul,mul_assoc] using h
    | one => rw [map_one,one_mul]
    | mul x y _ _ hx hy => rw [map_mul,mul_assoc,hy,hx]
    | inv x _ hx =>
      exact (congrArg (π x⁻¹ * ·) hx).symm.trans
        (by rw [← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul])

variable [TopologicalSpace H] [DiscreteTopology H] [IsTopologicalGroup H] [Finite H]

omit [Finite H] in
theorem level_kernel (π : H →* R) {m : ℕ}
    (zero : ∀ l : List H, l.length = m+1 → (l.map (fun g => π g - 1)).prod = 0) :
    level H m ≤ π.ker := by
  apply Subgroup.topologicalClosure_minimal _ _ (isClosed_discrete _)
  intro a ha
  exact MonoidHom.mem_ker.mpr (by simpa using suffix_fixed π zero ha [] (by simp))

theorem quotient_bound (s : Fin 12 → H) (hs : Subgroup.closure (Set.range s) = ⊤)
    (π : H →* R) {m : ℕ}
    (zero : ∀ l : List H, l.length = m+1 → (l.map (fun g => π g - 1)).prod = 0) :
    Nat.card (H ⧸ π.ker) ≤ B m := by
  have he : level H m ≤ (QuotientGroup.mk' π.ker).ker := by
    rw [QuotientGroup.ker_mk']
    exact level_kernel π zero
  apply le_trans _ (card_level s hs m)
  apply Nat.card_le_card_of_surjective (QuotientGroup.lift _ (QuotientGroup.mk' π.ker) he)
  intro y
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective π.ker y
  exact ⟨QuotientGroup.mk' _ x,rfl⟩

def request (m : ℕ) := m*2^(B m) + B m
def limit (k : ℕ) := L (k+1) request 100

theorem select_pair {A : ℕ → Type} [∀ i, Ring (A i)] {k l : ℕ} (hl : limit k ≤ l)
    (s : Fin 12 → H) (hs : Subgroup.closure (Set.range s) = ⊤)
    (π : ∀ i, H →* A i) (hchar : ∀ m, 1 ≤ m → CharP (A m) 2)
    (anti : ∀ i j, 1 ≤ i → i ≤ j → j ≤ l → (π j).ker ≤ (π i).ker)
    (zero : ∀ m, 1 ≤ m → m ≤ l → ∀ z : List H, z.length = m+1 →
      (z.map (fun g => π m g - 1)).prod = 0) :
    ∃ m n, 100 ≤ m ∧ m ≤ n ∧ n ≤ l ∧
      m*2^(Nat.card (H ⧸ (π m).ker)) ≤ n ∧ Nat.card (H ⧸ (π m).ker) ≤ n ∧
      (π m).ker ≤ (π n).ker ⊔ level H (k+1) := by
  have hp : 1 ≤ l :=
    le_trans (by decide : 1 ≤ 100) ((le_max_left _ _).trans ((le_stop _ _ _).trans hl))
  let N (i : ℕ) := (π (min l (max 1 i))).ker
  have hN : Antitone N := fun i j h => anti _ _ (by omega) (by omega) (by omega)
  obtain ⟨m,n,hm,hmn,hn,hg,hk⟩ := stabilize (k+1) request 100 s hs N hN
  have hnl := hn.trans hl
  dsimp only [N] at hk
  rw [show min l (max 1 m) = m by omega,show min l (max 1 n) = n by omega] at hk
  have : CharP (A m) 2 := hchar m (by omega)
  have hb := quotient_bound s hs (π m) (zero m (by omega) (by omega))
  unfold request at hg
  refine ⟨m,n,hm,hmn,hnl,?_,by omega,hk⟩
  exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by decide : 0 < 2) hb)).trans
    ((Nat.le_add_right _ _).trans hg)

end
end UnitDistance.BinaryTower.CoinFive.Cover
