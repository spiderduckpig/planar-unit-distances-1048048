module

public import UnitDistance.MixedTower.Layers.Counts

public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.Data.ENat.SuccOrder

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

local instance normFintype (q : ℕ) : Fintype (PrimeNormFiber B q) := Fintype.ofFinite _

def block (K : Type) [Field K] [NumberField K] [Algebra B K] (v : Place B) (d : ℕ) :
    Ideal (𝓞 K) := ∏ P : PrimeFiber B K v, P.1.asIdeal ^ d

def overNorm (B K : Type) [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]
    (q : ℕ) : Ideal (𝓞 K) := ∏ v : PrimeNormFiber B q, block K v.1 1

def charge (s : Splitting B K) : Ideal (𝓞 K) :=
  ((∏ i, block K (s.dy i) (d₂ i)) * overNorm B K 5) * overNorm B K 9

theorem block_ne {v : Place B} {n : ℕ} : block K v n ≠ ⊥ :=
  Finset.prod_ne_zero_iff.mpr fun P _ => pow_ne_zero _ P.1.ne_bot

theorem overNorm_ne {q : ℕ} : overNorm B K q ≠ ⊥ :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => block_ne

theorem charge_ne (s : Splitting B K) : charge s ≠ ⊥ :=
  mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => block_ne) overNorm_ne)
    overNorm_ne

theorem block_dvd {v : Place B} (P : PrimeFiber B K v) (n : ℕ) :
    P.1.asIdeal ^ n ∣ block K v n :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ P)

theorem overNorm_dvd {q : ℕ} {v : Place B} (P : PrimeFiber B K v) (hv : v.asIdeal.absNorm = q) :
    P.1.asIdeal ^ 1 ∣ overNorm B K q := by
  have h (u : PrimeNormFiber B q) : block K u.1 1 ∣ overNorm B K q := by
    unfold overNorm
    exact Finset.dvd_prod_of_mem (fun w : PrimeNormFiber B q => block K w.1 1)
      (Finset.mem_univ u)
  exact dvd_trans (block_dvd P 1) (h ⟨v,hv⟩)

def TameBound (B K : Type) [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K] :
    Prop := ∀ v : Place B, v.asIdeal.absNorm = 5 ∨ v.asIdeal.absNorm = 9 →
    ∀ P : PrimeFiber B K v, ¬ P.1.asIdeal ^ 2 ∣ differentIdeal (𝓞 B) (𝓞 K)

private theorem compare {P J I : Ideal (𝓞 K)} {n : ℕ}
    (h : ¬ P ^ (n+1) ∣ J) (hi : P ^ n ∣ I) : emultiplicity P J ≤ emultiplicity P I := by
  rw [pow_dvd_iff_le_emultiplicity,not_le,Nat.cast_add,Nat.cast_one,
    ENat.lt_natCast_add_one_iff] at h
  exact h.trans (pow_dvd_iff_le_emultiplicity.mp hi)

theorem different_dvd (D : Base.Data B) (s : Splitting B K)
    (ht : TameBound B K) (hd : DyadicBound s) :
    differentIdeal (𝓞 B) (𝓞 K) ∣ charge s := by
  apply (UniqueFactorizationMonoid.dvd_iff_emultiplicity_le differentIdeal_ne_bot).mpr
  intro P hp
  have hP := Ideal.isPrime_of_prime hp
  let w : Place K := ⟨P,hP,hp.ne_zero⟩
  let v := w.under (𝓞 B)
  let W : PrimeFiber B K v := ⟨w,rfl⟩
  unfold charge
  by_cases hv : v ∈ Base.S B
  · rcases (D.mem_S_iff v).mp hv with h|h|h
    · obtain ⟨i,hi⟩ := covers s.dy s.injective s.norm D.count_two v h
      let X : PrimeFiber B K (s.dy i) := ⟨w,hi.symm⟩
      apply compare (hd i X)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((block_dvd X (d₂ i)).trans (Finset.dvd_prod_of_mem
          (fun j => block K (s.dy j) (d₂ j)) (Finset.mem_univ i))) _) _
    · exact compare (n := 1) (ht v (.inr h) W) (dvd_mul_of_dvd_right (overNorm_dvd W h) _)
    · exact compare (n := 1) (ht v (.inl h) W)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (overNorm_dvd W h) _) _)
  · have hu : Algebra.IsUnramifiedAt (𝓞 B) P := Ideal.ramificationIdx_eq_one_iff.mp (s.away v hv W)
    apply compare (n := 0)
    · rw [zero_add,pow_one,not_dvd_differentIdeal_iff]
      exact hu
    · simp

end UnitDistance.MixedTower.Layers
