module

public import UnitDistance.MixedTower.Layers.Setup

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

theorem norm_fiber {v : Place B} (P : PrimeFiber B K v) :
    P.1.asIdeal.absNorm = v.asIdeal.absNorm ^ P.1.asIdeal.inertiaDeg (𝓞 B) := by
  have := primeFiber_liesOver B K v P
  have := P.1.isPrime
  exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal P.1.asIdeal).symm

theorem covers {n q : ℕ} (x : Fin n → Place B) (hi : Function.Injective x)
    (hn : ∀ i, (x i).asIdeal.absNorm = q) (hc : primeNormCount B q = n)
    (v : Place B) (hv : v.asIdeal.absNorm = q) : ∃ i, x i = v := by
  let f : Fin n → PrimeNormFiber B q := fun i => ⟨x i,hn i⟩
  have inj : Function.Injective f := fun _ _ h => hi (congrArg Subtype.val h)
  have hs : Function.Surjective f := (inj.bijective_of_nat_card_le (by
    rw [Nat.card_fin]; exact hc.le)).2
  obtain ⟨i,he⟩ := hs ⟨v,hv⟩
  exact ⟨i,congrArg Subtype.val he⟩

theorem count_eq_sum (D : Base.Data B) (K : Type) [Field K] [NumberField K] [Algebra B K]
    {p e f n g : ℕ} (hp : p.Prime) (ht : Octic.LocalType B p e f)
    (hf : 0 < f) (hg : 0 < g) (x : Fin n → Place B) (hi : Function.Injective x)
    (hn : ∀ i, (x i).asIdeal.absNorm = p^f) (hc : primeNormCount B (p^f) = n)
    (hres : ∀ i (P : PrimeFiber B K (x i)), P.1.asIdeal.inertiaDeg (𝓞 B) = g) :
    primeNormCount K ((p^f)^g) = ∑ i, Fintype.card (PrimeFiber B K (x i)) := by
  let F : (Σ i, PrimeFiber B K (x i)) → PrimeNormFiber K ((p^f)^g) :=
    fun ⟨i,P⟩ => ⟨P.1,by rw [norm_fiber P,hres i P,hn]⟩
  have inj : Function.Injective F := by
    rintro ⟨i,P⟩ ⟨j,Q⟩ h
    have he : P.1 = Q.1 := congrArg Subtype.val h
    have : i = j := hi (P.2.symm.trans ((congrArg (fun w : Place K => w.under (𝓞 B)) he).trans Q.2))
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext he)
  have surj : Function.Surjective F := by
    intro P
    have hm := primeNormFiber_minFac_mem K P
    have hfac : ((p^f)^g).minFac = p := by rw [← pow_mul,hp.pow_minFac (Nat.mul_pos hf hg).ne']
    rw [hfac] at hm
    have hv : (p : 𝓞 B) ∈ (P.1.under (𝓞 B)).asIdeal := by
      change algebraMap (𝓞 B) (𝓞 K) (p : 𝓞 B) ∈ P.1.asIdeal
      simpa using hm
    obtain ⟨i,hi⟩ := covers x hi hn hc _ ((D.norm_at hp ht _).mp hv)
    exact ⟨⟨i,⟨P.1,hi.symm⟩⟩,Subtype.ext rfl⟩
  unfold primeNormCount
  rw [← Nat.card_congr (Equiv.ofBijective F ⟨inj,surj⟩),Nat.card_eq_fintype_card,
    Fintype.card_sigma]

theorem count_uniform (D : Base.Data B) (K : Type) [Field K] [NumberField K] [Algebra B K]
    {p e f n a g : ℕ} (hp : p.Prime) (ht : Octic.LocalType B p e f)
    (hf : 0 < f) (hg : 0 < g) (hc : primeNormCount B (p^f) = n)
    (hu : ∀ v : Place B, v.asIdeal.absNorm = p^f →
      ∀ P : PrimeFiber B K v, P.1.asIdeal.ramificationIdx (𝓞 B) = a ∧
        P.1.asIdeal.inertiaDeg (𝓞 B) = g) :
    primeNormCount K ((p^f)^g) * (a*g) = n * Module.finrank B K := by
  let e := (Finite.equivFinOfCardEq hc).symm
  let x : Fin n → Place B := fun i => (e i).1
  have hi : Function.Injective x := fun _ _ h => e.injective (Subtype.ext h)
  have hn : ∀ i, (x i).asIdeal.absNorm = p^f := fun i => (e i).2
  rw [count_eq_sum D K hp ht hf hg x hi hn hc (fun i P => (hu _ (hn i) P).2),
    Finset.sum_mul]
  simp_rw [fun i => primeFiber_card_mul_of_uniform B K (x i) a g (hu _ (hn i))]
  simp

theorem count_seven (D : Base.Data B) : primeNormCount B 49 = 4 := by
  have := D.galois
  have h := primeNormCount_mul_ramification_residue B 7 (by decide) 1 2 (by decide)
    D.type_seven.1 D.type_seven.2
  rw [D.degree,show 7^2 = 49 by decide] at h
  omega

namespace Splitting
variable (D : Base.Data B) (s : Splitting B K)
include D s

theorem count_81 : primeNormCount K 81 * 4 = Module.finrank B K := by
  have h := count_uniform D K (by decide) D.type_three (by decide) (g := 2) (by decide)
    D.count_nine (a := 2) (fun v hv => s.tame v (.inr hv))
  exact h.trans (one_mul _)

theorem count_25 : primeNormCount K 25 * 4 = 2 * Module.finrank B K :=
  count_uniform D K (by decide) D.type_five (by decide) (g := 2) (by decide)
    D.count_five (a := 2) (fun v hv => s.tame v (.inl hv))

theorem count_2401 : primeNormCount K 2401 * 2 = 4 * Module.finrank B K := by
  apply count_uniform D K (by decide) D.type_seven (by decide) (g := 2) (by decide)
    (count_seven D) (a := 1)
  intro v hv P
  have h : v ∉ Base.S B := by rw [D.mem_S_iff]; omega
  exact ⟨s.away v h P,s.seven v hv P⟩

theorem count_256 : primeNormCount K 256 * 8192 = 10 * Module.finrank B K := by
  have h := count_eq_sum D K (by decide) D.type_two (by decide) (g := 8) (by decide)
    s.dy s.injective s.norm D.count_two (fun i P => (s.two i P).2)
  change primeNormCount K 256 = _ at h
  have hm (i) := primeFiber_card_mul_of_uniform B K (s.dy i) _ _ (s.two i)
  rw [h,Fin.sum_univ_four]
  have arith (a b c d r : ℕ) (ha : a * 8192 = r) (hb : b * 2048 = r)
      (hc : c * 8192 = r) (hd : d * 2048 = r) : (a+b+c+d)*8192 = 10*r := by
    have he (x : ℕ) (hx : x * 2048 = r) : x * 8192 = r * 4 := by
      rw [← hx,mul_assoc]; rfl
    rw [add_mul,add_mul,add_mul,ha,he b hb,hc,he d hd]
    ring
  exact arith _ _ _ _ _ (hm 0) (hm 1) (hm 2) (hm 3)

end Splitting
end UnitDistance.MixedTower.Layers
