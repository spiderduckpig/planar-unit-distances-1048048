module

public import UnitDistance.MixedTower.Base.Labels.Dyadic

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-!
# Explicit quadratic tests in local coordinates
-/

noncomputable section
namespace UnitDistance.MixedTower.Base.Labels
open scoped ValuativeRel
open LocalFieldTheory UnitDistance.MixedTower.Local
open UnitDistance.Sqrt241.Relation UnitDistance.Multiquadratic

def dyClass {R : Type*} [CommRing R] (π : R) (e : Fin 4 → ZMod 2) :=
  (1+π^3) ^ (e 0).val * (1+π) ^ (e 1).val * π ^ (e 2).val * 5 ^ (e 3).val

def tmClass {R : Type*} [CommRing R] (u π : R) (e : Fin 2 → ZMod 2) :=
  π ^ (e 0).val * u ^ (e 1).val

variable {K : Type} [Field K] [CharZero K]

local notation "G" => Gal(AlgebraicClosure K/K)

omit [CharZero K] in
theorem Reads.bit {σ : G} {d : K} {e : ZMod 2}
    (h : Reads σ d e) (b : ZMod 2) : Reads σ (d ^ b.val) (e*b) := by
  rcases (by decide : ∀ x : ZMod 2, x=0 ∨ x=1) b with rfl|rfl
  · simpa using reads_square σ (1:K)
  · simpa [show (1:ZMod 2).val = 1 by decide] using h

variable [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : K} {D : Dyadic K π} (s : Lifts D)

def dyLetter (j : Fin 4) : G := ![s.a,s.b,s.c,s.f] j

theorem dy_pair (i : K) (hi : i^2 = -1) :
    (Reads s.a (D.ua : K) 0 ∧ Reads s.a (D.ub : K) 1 ∧
      Reads s.a (D.uc : K) 0 ∧ Reads s.a (D.uf : K) 0) ∧
    (Reads s.b (D.ua : K) 1 ∧ Reads s.b (D.ub : K) 0 ∧
      Reads s.b (D.uc : K) 0 ∧ Reads s.b (D.uf : K) 0) ∧
    (Reads s.c (D.ua : K) 0 ∧ Reads s.c (D.ub : K) 0 ∧
      Reads s.c (D.uc : K) 0 ∧ Reads s.c (D.uf : K) 1) ∧
    (Reads s.f (D.ua : K) 0 ∧ Reads s.f (D.ub : K) 0 ∧
      Reads s.f (D.uc : K) 1 ∧ Reads s.f (D.uf : K) 0) := by
  have aa := reads_same s.ha i hi
  have bb := reads_same s.hb i hi
  have cc := reads_same s.hc i hi
  have ff := reads_same s.hf i hi
  have ac := reads_five D (a_val D) s.ha
  have bc := reads_five D (b_val D) s.hb
  have ca := reads_c D (a_val D) s.hc
  have cb := reads_c D (b_val D) s.hc
  have af : Reads s.a (D.uf : K) 0 :=
    reads_norm s.ha 1 i (by simp only [Dyadic.coe_ua,Dyadic.coe_uf,hi]; ring)
  have bf : Reads s.b (D.uf : K) 0 :=
    reads_norm s.hb 1 (i*π) (by simp only [Dyadic.coe_ub,Dyadic.coe_uf,mul_pow,hi]; ring)
  have fa : Reads s.f (D.ua : K) 0 :=
    reads_norm s.hf i i (by simp only [Dyadic.coe_ua,Dyadic.coe_uf,hi]; ring)
  have fb : Reads s.f (D.ub : K) 0 := by
    apply reads_norm s.hf (i/π) (i/π)
    rw [Dyadic.coe_ub,Dyadic.coe_uf,div_pow,hi]
    have := D.uniformizer.ne_zero
    field_simp
    ring
  have ab := reads_one_of_root (fun h => dyadic_nontrivial s (nonsquare_b D)
    h bb.fixes cb.fixes fb.fixes)
  have ba := reads_one_of_root (fun h => dyadic_nontrivial s (nonsquare_a D)
    aa.fixes h ca.fixes fa.fixes)
  have cf := reads_one_of_root (fun h => dyadic_nontrivial s (nonsquare_f D)
    af.fixes bf.fixes h ff.fixes)
  have fc := reads_one_of_root (fun h => dyadic_nontrivial s (nonsquare_c D)
    ac.fixes bc.fixes cc.fixes h)
  exact ⟨⟨aa,ab,ac,af⟩,⟨ba,bb,bc,bf⟩,⟨ca,cb,cc,cf⟩,⟨fa,fb,fc,ff⟩⟩

theorem dy_reads (i : K) (hi : i^2 = -1) (e : Fin 4 → ZMod 2) (j : Fin 4) :
    Reads (dyLetter s j) (dyClass π e) (e j) := by
  obtain ⟨⟨aa,ab,ac,af⟩,⟨ba,bb,bc,bf⟩,⟨ca,cb,cc,cf⟩,⟨fa,fb,fc,ff⟩⟩ := dy_pair s i hi
  fin_cases j
  · simpa [dyClass,dyLetter] using reads_mul (reads_mul (reads_mul
      (ab.bit (e 0)) (aa.bit (e 1))) (af.bit (e 2))) (ac.bit (e 3))
  · simpa [dyClass,dyLetter] using reads_mul (reads_mul (reads_mul
      (bb.bit (e 0)) (ba.bit (e 1))) (bf.bit (e 2))) (bc.bit (e 3))
  · simpa [dyClass,dyLetter] using reads_mul (reads_mul (reads_mul
      (cb.bit (e 0)) (ca.bit (e 1))) (cf.bit (e 2))) (cc.bit (e 3))
  · simpa [dyClass,dyLetter] using reads_mul (reads_mul (reads_mul
      (fb.bit (e 0)) (fa.bit (e 1))) (ff.bit (e 2))) (fc.bit (e 3))

end UnitDistance.MixedTower.Base.Labels
