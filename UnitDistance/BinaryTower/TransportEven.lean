module

public import UnitDistance.BinaryTower.TransportExponent

@[expose] public section

/-! Even clock elements differ from clock-zero elements by
a square. This preserves exactly every quadratic sign and the
translation in the Artin--Schreier coordinate. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section

open UnitDistance.BinaryTower.Ramification.Local
open Slope Slope.Coordinates IsLocalRing
open FiniteField
open ValuationTheory.DiscreteValuationField ValuedExtension

variable (k : Type) [Field k] [Fintype k]
    {E B U : Type} [Field E] [Field B] [Field U] [Fintype B] [Fintype U]
    [Algebra (Laurent k) E] [FiniteDimensional (Laurent k) E] [IsGalois (Laurent k) E]
    (T : CompleteDVF.{0,0} E) (c : B →+* T.valuationSubring) (j : U →+* E)

local notation "P" => Gal(E/Laurent k)
local notation "H₀" => H k T c


variable {k T c j}
variable {f l : ℕ} {n : H k T c → ℕ}

theorem Clock.cancel_square (h : Clock k T c j f l n) (x y : H₀)
    (he : n x = n y + n y) : n (x*(y⁻¹)^2) = 0 := by
  let z := x*(y⁻¹)^2
  have hv := (h.add z (y^2)).trans (Nat.ModEq.rfl.add
    (show n (y^2) ≡ n y + n y [MOD l] by rw [sq]; exact h.add _ _))
  have hz : z*y^2 = x := by rw [show z = x*(y⁻¹)^2 from rfl,inv_pow,mul_assoc,inv_mul_cancel,mul_one]
  rw [hz,he] at hv
  have hh : n z ≡ 0 [MOD l] := Nat.ModEq.add_right_cancel Nat.ModEq.rfl
    (show n z + (n y + n y) ≡ 0 + (n y + n y) [MOD l] by rw [zero_add]; exact hv.symm)
  exact Nat.ModEq.eq_of_lt_of_lt hh (h.bound z) (Nat.zero_lt_of_lt (h.bound z))

open UnitDistance.MixedTower.Local
open LocalFieldTheory RamificationTheory RamificationTheory.LocalField
open RamificationTheory.HilbertRamification.Higher
open RamificationTheory.DiscreteValuationField
open scoped ValuativeRel
open Finset
open ValuationTheory.DiscreteValuationField



variable {F C Ω X : Type} [Field F] [Field C] [Field Ω] [Algebra F C] [Algebra F Ω]
    [Algebra C Ω] [IsScalarTower F C Ω] [IsGalois F C]
    [ValuativeRel C] [TopologicalSpace C] [IsNonarchimedeanLocalField C] [CharP E 2]
variable {u a : X → (localCompleteDVF C).valuationSubring} {α : Gal(E/Laurent k) → B}
    {z : ℝ} {v : B ≃+* ResidueField (localCompleteDVF C).valuationSubring}
    {p : Gal(Ω/C) →* H k T c}

theorem Readout.even_signs (h : Readout k T c j F C Ω u a f α z v p)
    (hn : Clock k T c j f l n) {Y : E} (hα : ∀ g : P, g Y = Y + (c (α g):E))
    (g : Gal(Ω/C)) (hg : Even (n (p g)))
    (x : X) (y : Ω) (hy : y^2 = algebraMap C Ω (u x:C)) :
    g y = y ↔ trace f (readDigit v (a x) * α (p g)^8) = 0 := by
  obtain ⟨m,hm⟩ := hg
  obtain ⟨w,hw⟩ := hn.onto m (by have := hn.bound (p g); omega)
  obtain ⟨b,rfl⟩ := h.onto w
  have hc : p (g * (b⁻¹)^2) ∈ clockKernel k T c j := by
    rw [← hn.zero,map_mul,map_pow,map_inv]
    exact hn.cancel_square (p g) (p b) (by rw [hw,hm])
  have he := h.signs _ hc x y hy
  rw [quadratic_square hy,map_mul,map_pow,translation_square k T c hα] at he
  exact he

theorem Readout.even_fixed (h : Readout k T c j F C Ω u a f α z v p)
    (hn : Clock k T c j f l n) {Y : E} (hα : ∀ g : P, g Y = Y + (c (α g):E))
    (g : Gal(Ω/C)) (hg : Even (n (p g))) (h0 : α (p g) = 0)
    (x : X) (y : Ω) (hy : y^2 = algebraMap C Ω (u x:C)) : g y = y :=
  (h.even_signs hn hα g hg x y hy).mpr (by simp [h0,trace])


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
