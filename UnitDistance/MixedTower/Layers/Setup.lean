module

public import UnitDistance.MixedTower.Base.Places
public import UnitDistance.MixedTower.Base.Discriminant
public import UnitDistance.MixedTower.Groups.Family
public import UnitDistance.NonGaloisPrimeTypes
public import UnitDistance.RelativeDiscriminant

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

abbrev Place (B : Type) [Field B] := HeightOneSpectrum (𝓞 B)

def e₂ (i : Fin 4) : ℕ := if Groups.quaternion i then 1024 else 256
def d₂ (i : Fin 4) : ℕ := if Groups.quaternion i then 4454 else 1102

structure Splitting (B K : Type) [Field B] [NumberField B] [Field K] [NumberField K]
    [Algebra B K] where
  dy : Fin 4 → Place B
  injective : Function.Injective dy
  norm : ∀ i, (dy i).asIdeal.absNorm = 2
  two : ∀ i (P : PrimeFiber B K (dy i)), P.1.asIdeal.ramificationIdx (𝓞 B) = e₂ i ∧
    P.1.asIdeal.inertiaDeg (𝓞 B) = 8
  tame : ∀ v : Place B, v.asIdeal.absNorm = 5 ∨ v.asIdeal.absNorm = 9 →
    ∀ P : PrimeFiber B K v, P.1.asIdeal.ramificationIdx (𝓞 B) = 2 ∧
      P.1.asIdeal.inertiaDeg (𝓞 B) = 2
  seven : ∀ v : Place B, v.asIdeal.absNorm = 49 →
    ∀ P : PrimeFiber B K v, P.1.asIdeal.inertiaDeg (𝓞 B) = 2
  away : ∀ v : Place B, v ∉ Base.S B →
    ∀ P : PrimeFiber B K v, P.1.asIdeal.ramificationIdx (𝓞 B) = 1

def DyadicBound (s : Splitting B K) : Prop :=
  ∀ i (P : PrimeFiber B K (s.dy i)),
    ¬ P.1.asIdeal ^ (d₂ i + 1) ∣ differentIdeal (𝓞 B) (𝓞 K)

end UnitDistance.MixedTower.Layers
