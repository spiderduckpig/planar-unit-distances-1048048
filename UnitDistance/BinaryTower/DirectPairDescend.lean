module

public import UnitDistance.BinaryTower.DirectPairSpan

@[expose] public section
/-! A binary matrix lying in the extended span of the Frobenius squares
is the evaluation of one additive functional. No trace normalization
or specific embedding of the coefficient field is required. -/
namespace UnitDistance.BinaryTower.Direct.PairTest
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {F K : Type*} [Field F] [Field K] [CharP K 2] [Algebra (ZMod 2) K]

def squares (e : F →+* K) (v : Fin 9 → F) : Submodule K (Fin 9 → Fin 9 → K) :=
  Submodule.span K (Set.range fun n : ℕ => fun i j =>
    (e (v j))^(2^n) * (e (v i))^(2^n))

theorem additive {e : F →+* K} {v : Fin 9 → F}
    {m : Fin 9 → Fin 9 → K} (hm : m ∈ squares e v) :
    ∃ p : F →+ K, ∀ i j, p (v j * v i) = m i j := by
  unfold squares at hm
  induction hm using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨n,rfl⟩ := ha
    let p : F →+ K :=
      { toFun := fun z => e z ^ (2^n)
        map_zero' := by rw [map_zero,zero_pow (by exact pow_ne_zero n (by decide) : (2:ℕ)^n ≠ 0)]
        map_add' := fun x y => by rw [map_add,add_pow_char_pow (p:=2) (n:=n)] }
    exact ⟨p,fun i j => by change e _ ^ (2^n) = _; rw [map_mul,mul_pow]⟩
  | zero => exact ⟨0,fun _ _ => rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,hp⟩ := ha
    obtain ⟨q,hq⟩ := hb
    exact ⟨p+q,fun i j => congrArg₂ (· + ·) (hp i j) (hq i j)⟩
  | smul c a _ ha =>
    obtain ⟨p,hp⟩ := ha
    exact ⟨c • p,fun i j => congrArg (c • ·) (hp i j)⟩

theorem descend {e : F →+* K} {v : Fin 9 → F}
    {m : Fin 9 → Fin 9 → ZMod 2}
    (hm : (fun i j => algebraMap (ZMod 2) K (m i j)) ∈ squares e v) :
    ∃ u : F →+ ZMod 2, ∀ i j, u (v j * v i) = m i j := by
  obtain ⟨p,hp⟩ := additive hm
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) (one_ne_zero : (1:K) ≠ 0)
  refine ⟨l.toAddMonoidHom.comp p,fun i j => ?_⟩
  change l (p _) = _
  rw [hp,Algebra.algebraMap_eq_smul_one,map_smul,hl,smul_eq_mul,mul_one]

theorem six {x y : F} (hx : H x = 0) (hy : y^2-y+m.ev x = 0)
    (hp : ((2:ℕ):F)=0) (hd : dyad4.ev x = 0)
    {e : F →+* K} {A : Fin 9 → Fin 9 → ZMod 2} (ha : A 5 5 = 1)
    (hs : (fun i j => algebraMap (ZMod 2) K (A i j)) ∈
      squares e (fun i => (tableDigit i).ev x y)) :
    Submodule.span (ZMod 2) (Set.range (fun i => take (A i))) = ⊤ := by
  obtain ⟨u,hu⟩ := descend hs
  have he : entry x y u = A := funext fun i => funext (hu i)
  rw [← he] at ha ⊢
  exact full hx hy hp hd u ha

end
end UnitDistance.BinaryTower.Direct.PairTest
