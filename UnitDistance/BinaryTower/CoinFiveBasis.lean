module

public import UnitDistance.BinaryTower.DirectUnitEval
public import UnitDistance.BinaryTower.DirectDyads
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! The quartic at the first dyad is X⁴ + X³ + 1 modulo two.
The quadratic and quartic Frobenius powers separate the three
successive binary pairs in the ordinary eight-term residue basis. -/
namespace UnitDistance.BinaryTower.CoinFive
open Direct (H dyad4 m V)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {F : Type} [Field F] [CharP F 2] {x y : F}

theorem quartic (hx : H x = 0) (hd : dyad4.ev x = 0) : x^4 = x^3+1 := by
  have hp : ((2:ℕ):F) = 0 := CharP.cast_eq_zero F 2
  have hh := V.modular hx hp (a := dyad4) (b := ⟨1,0,0,0,1,0,0,0,0⟩)
    (c := ⟨1,0,0,1,1,0,0,0,0⟩) (by decide +kernel)
  rw [hd,zero_mul] at hh
  norm_num [V.ev] at hh
  have h₂ : (2:F) = 0 := by simpa using hp
  linear_combination -hh - (x^3+1)*h₂

theorem quartic_powers (h₄ : x^4 = x^3+1) :
    x^8 = x+x^2+x^3 ∧ x^12 = 1+x ∧ x^16 = x ∧ (x+x^3)^2 = x+x^3+1 := by
  have hp : (2:F) = 0 := CharTwo.two_eq_zero
  have h₆ : x^6 = x^3+x^2+x+1 := by linear_combination (x^2+x+1)*h₄
  have h₈ : x^8 = x+x^2+x^3 := by
    rw [show x^8=(x^4)^2 by ring,h₄]
    linear_combination h₆+(x^3+1)*hp
  have h₁₂ : x^12 = 1+x := by
    rw [show x^12=x^8*x^4 by ring,h₈,h₄]
    linear_combination (x^2+2*x+3)*h₄+(2*x^3+x^2+x+1)*hp
  have h₁₆ : x^16 = x := by
    rw [show x^16=x^12*x^4 by ring,h₁₂,h₄]
    linear_combination h₄+(x^3+1)*hp
  exact ⟨h₈,h₁₂,h₁₆,by linear_combination h₆+(x^4+x^2)*hp⟩

variable [Algebra (ZMod 2) F]

omit [CharP F 2] in
theorem fixes_bit (σ : F →+* F) (a : ZMod 2) :
    σ (algebraMap (ZMod 2) F a) = algebraMap (ZMod 2) F a := by
  rcases (by decide +kernel : ∀ b : ZMod 2, b=0 ∨ b=1) a with rfl|rfl <;> simp

theorem split_two {t : F} (ht : t^2=t+1) {a b : ZMod 2}
    (h : algebraMap (ZMod 2) F a + algebraMap (ZMod 2) F b * t = 0) : a=0 ∧ b=0 := by
  have hh := congrArg (frobenius F 2) h
  rw [map_add,map_mul,fixes_bit,fixes_bit,map_zero,show frobenius F 2 t = t^2 from rfl,ht] at hh
  have hz : algebraMap (ZMod 2) F b = 0 := by linear_combination hh-h
  rw [hz,zero_mul,add_zero] at h
  exact ⟨(map_eq_zero_iff _ (algebraMap (ZMod 2) F).injective).mp h,
    (map_eq_zero_iff _ (algebraMap (ZMod 2) F).injective).mp hz⟩

def block (x : F) (a b c d : ZMod 2) : F :=
  algebraMap (ZMod 2) F a + algebraMap (ZMod 2) F b * x +
  algebraMap (ZMod 2) F c * x^2 + algebraMap (ZMod 2) F d * x^3

omit [CharP F 2] in
theorem block_map (σ : F →+* F) (a b c d : ZMod 2) :
    σ (block x a b c d) = block (σ x) a b c d := by
  simp only [block,map_add,map_mul,map_pow,fixes_bit]

theorem block_zero (h₄ : x^4 = x^3+1) {a b c d : ZMod 2}
    (h : block x a b c d = 0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  obtain ⟨h₈,h₁₂,_,ht⟩ := quartic_powers h₄
  have hh := congrArg (iterateFrobenius F 2 2) h
  rw [block_map,map_zero,show iterateFrobenius F 2 2 x = x^4 from rfl,block,
    ← pow_mul,← pow_mul,show 4*2=8 from rfl,show 4*3=12 from rfl,h₈,h₁₂,h₄] at hh
  unfold block at h
  have hp : (2:F) = 0 := CharTwo.two_eq_zero
  have he : algebraMap (ZMod 2) F (b+d) + algebraMap (ZMod 2) F (b+c+d)*(x+x^3) = 0 := by
    simp only [map_add]
    linear_combination hh+h-(algebraMap (ZMod 2) F a+algebraMap (ZMod 2) F c*x^2)*hp
  obtain ⟨he₁,he₂⟩ := split_two ht he
  have hc : c=0 := by linear_combination he₂-he₁
  have hd : d=b := by simpa [CharTwo.neg_eq] using (eq_neg_of_add_eq_zero_left he₁).symm
  subst d
  subst c
  rw [map_zero,zero_mul,add_zero] at h
  obtain ⟨ha,hb⟩ := split_two ht (a:=a) (b:=b) (by linear_combination h)
  exact ⟨ha,hb,rfl,hb⟩

def residueBasis (x y : F) : Fin 8 → F :=
  ![1,x,x^2,x^3,y,x*y,x^2*y,x^3*y]

theorem residueBasis_independent (hx : H x = 0) (hy : y^2-y+m.ev x = 0)
    (hd : dyad4.ev x = 0) : LinearIndependent (ZMod 2) (residueBasis x y) := by
  have hp : ((2:ℕ):F) = 0 := CharP.cast_eq_zero F 2
  have h₄ := quartic hx hd
  have h₁₆ := (quartic_powers h₄).2.2.1
  have hy' := Direct.ash4 (by simpa using hp) hy (Direct.trace4 hx hp hd)
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have he : block x (a 0) (a 1) (a 2) (a 3) +
      block x (a 4) (a 5) (a 6) (a 7) * y = 0 := by
    simp [Fin.sum_univ_succ,residueBasis,Algebra.smul_def] at ha
    unfold block
    linear_combination ha
  have hh := congrArg (iterateFrobenius F 2 4) he
  rw [map_add,map_mul,block_map,block_map,map_zero,
    show iterateFrobenius F 2 4 x = x^16 from rfl,h₁₆,
    show iterateFrobenius F 2 4 y = y^16 from rfl,hy'] at hh
  have hb : block x (a 4) (a 5) (a 6) (a 7) = 0 := by linear_combination hh-he
  rw [hb,zero_mul,add_zero] at he
  obtain ⟨h0,h1,h2,h3⟩ := block_zero h₄ he
  obtain ⟨h4,h5,h6,h7⟩ := block_zero h₄ hb
  intro i
  rcases (by decide +kernel : ∀ j : Fin 8,
    j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7) i with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end
end UnitDistance.BinaryTower.CoinFive
