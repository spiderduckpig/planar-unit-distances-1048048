module

public import UnitDistance.BinaryTower.TransportUltimate

@[expose] public section

/-! Simultaneous finite fields for the smaller residue field,
the quadratic residue field and the extended clock. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section


theorem finite_clocks (h r : ℕ) (hh : 0 < h) :
    ∃ k B U : Type,
      ∃ (_ : Field k) (_ : Fintype k) (_ : CharP k 2)
        (_ : Field B) (_ : Fintype B) (_ : CharP B 2)
        (_ : Field U) (_ : Fintype U) (_ : CharP U 2) (_ : Algebra k U),
        Fintype.card k = 2^h ∧ Fintype.card B = 2^(2*h) ∧
        Fintype.card U = 2^((2*h)*2^r) ∧ Nonempty (B →+* U) := by
  let k := GaloisField 2 h
  let B := GaloisField 2 (2*h)
  let U := GaloisField 2 ((2*h)*2^r)
  let : Fintype k := Fintype.ofFinite _
  let : Fintype B := Fintype.ofFinite _
  let : Fintype U := Fintype.ofFinite _
  have h₁ : Module.finrank (ZMod 2) k ∣ Module.finrank (ZMod 2) U := by
    unfold k U
    rw [GaloisField.finrank 2 (by positivity),GaloisField.finrank 2 (by positivity)]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have h₂ : Module.finrank (ZMod 2) B ∣ Module.finrank (ZMod 2) U := by
    unfold B U
    rw [GaloisField.finrank 2 (by positivity),GaloisField.finrank 2 (by positivity)]
    exact dvd_mul_right _ _
  obtain ⟨i⟩ := FiniteField.nonempty_algHom_of_finrank_dvd h₁
  obtain ⟨j⟩ := FiniteField.nonempty_algHom_of_finrank_dvd h₂
  refine ⟨k,B,U,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    i.toRingHom.toAlgebra,?_,?_,?_,⟨j.toRingHom⟩⟩
  · exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 h hh.ne')
  · exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 (2*h) (by positivity))
  exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 ((2*h)*2^r) (by positivity))


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
