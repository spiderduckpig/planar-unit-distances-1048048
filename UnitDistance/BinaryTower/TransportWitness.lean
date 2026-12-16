module

public import UnitDistance.BinaryTower.CoinFiveSquareWitness
public import UnitDistance.BinaryTower.DirectUnitEval

@[expose] public section

/-! The square span in any binary coefficient field at the
first dyad supplies a witness using the given residue homomorphism. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section


open NumberField
open scoped NumberField
open DirectRelations
open Direct.PairTest (squares)
open ProfileDirect.MarkStage (SquareWitness)

theorem square_witness {M : Type} [Field M] [CharP M 2] [Algebra (ZMod 2) M]
    (f : 𝓞 Direct.B →+* M) (hd : f (param 0) = 0) (N : Fin 9 → Fin 9 → ZMod 2)
    (h : (fun i j => algebraMap (ZMod 2) M (N i j)) ∈
      squares (RingHom.id M) (fun i => f (digit i))) : SquareWitness N := by
  refine ⟨M,M,inferInstance,inferInstance,inferInstance,inferInstance,
    f X,f Y,RingHom.id M,X_map f,XY_map f,CharP.cast_eq_zero M 2,?_,?_⟩
  · exact (param_ev f 0).trans hd
  have he : (fun i => f (digit i)) = (fun i => (Direct.tableDigit i).ev (f X) (f Y)) :=
    funext (digit_residue f (by simpa using CharP.cast_eq_zero M 2))
  rwa [he] at h


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
