module

public import UnitDistance.MixedTower.Base.Residue
public import UnitDistance.MixedTower.Sieve.Independence

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-!
# Independence in the actual base field

Each modular certificate lifts by reduction. A square root of an integral
product, if it existed in B, would itself be integral.
-/

noncomputable section
open NumberField UnitDistance.MixedTower.Sieve
namespace UnitDistance.MixedTower.Base.Data

variable {B : Type} [Field B] [NumberField B] (D : Data B)

def radical (j : Fin 11) : 𝓞 B := rad j D.iO D.rO D.uO D.vO

@[simp] theorem coe_radical (j : Fin 11) : (D.radical j : B) = rad j D.i D.r D.u D.v :=
  map_rad (algebraMap (𝓞 B) B) _ _ _ _ _

theorem independent (S : Finset (Fin 11)) (hS : S.Nonempty) :
    ¬ IsSquare (∏ j ∈ S, rad j D.i D.r D.u D.v) := by
  obtain ⟨p,hp,hl,i,r,u,v,h,hns⟩ := Sieve.independent S hS
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨f,hi,hr,hu,hv⟩ := D.reduction hl h
  rintro ⟨x,hx⟩
  let y := ∏ j ∈ S, D.radical j
  have hy : (y : B) = x * x := by
    simpa only [y,map_prod,coe_radical] using hx
  have hint : IsIntegral ℤ x := IsIntegral.of_pow (n := 2) (by decide)
    (by rw [sq,← hy]; exact y.2)
  let z : 𝓞 B := ⟨x,hint⟩
  have hz : y = z * z := RingOfIntegers.ext hy
  apply hns
  refine ⟨f z,?_⟩
  rw [← map_mul,← hz]
  simp only [y,map_prod,radical,map_rad,hi,hr,hu,hv]

theorem radical_ne (j : Fin 11) : rad j D.i D.r D.u D.v ≠ 0 := by
  intro he
  apply D.independent {j} (Finset.singleton_nonempty _)
  simp [he]

end UnitDistance.MixedTower.Base.Data
