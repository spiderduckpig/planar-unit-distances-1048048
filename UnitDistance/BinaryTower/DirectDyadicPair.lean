module

public import UnitDistance.BinaryTower.DirectPrimes
public import UnitDistance.BinaryTower.DirectDyads

@[expose] public section
set_option backward.privateInPublic true
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

/-! The two distinct places in the ramification set of the degree eighteen field. -/

noncomputable section
open WithZero NumberField IsDedekindDomain
open scoped NumberField
open UnitDistance.MixedTower.Relations

namespace UnitDistance.BinaryTower.DirectRelations

open Direct
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

def dyads : Fin 2 → HeightOneSpectrum (𝓞 B) :=
  ![⟨D4,prime4.isPrime,Ideal.absNorm_eq_zero_iff.not.mp (by rw [norm_D4]; decide)⟩,
    ⟨D5,prime5.isPrime,Ideal.absNorm_eq_zero_iff.not.mp (by rw [norm_D5]; decide)⟩]

abbrev Support : Set (HeightOneSpectrum (𝓞 B)) := Set.range dyads

theorem outside_dyads {v : HeightOneSpectrum (𝓞 B)} (hv : v ∉ Support) :
    (2 : 𝓞 B) ∉ v.asIdeal := by
  intro h
  have hle := (Ideal.span_singleton_le_iff_mem _).mpr h
  rw [two_B] at hle
  apply hv
  rcases v.isPrime.mul_le.mp hle with h₄|h₅
  · exact ⟨0,HeightOneSpectrum.ext (prime4.eq_of_le v.isPrime.ne_top h₄)⟩
  · exact ⟨1,HeightOneSpectrum.ext (prime5.eq_of_le v.isPrime.ne_top h₅)⟩

theorem dyads_injective : Function.Injective dyads := by
  intro i j he
  have hh := congrArg (fun v : HeightOneSpectrum (𝓞 B) => v.asIdeal.absNorm) he
  fin_cases i <;> fin_cases j
  · rfl
  · change D4.absNorm = D5.absNorm at hh
    rw [norm_D4,norm_D5] at hh
    contradiction
  · change D5.absNorm = D4.absNorm at hh
    rw [norm_D4,norm_D5] at hh
    contradiction
  · rfl

end UnitDistance.BinaryTower.DirectRelations
