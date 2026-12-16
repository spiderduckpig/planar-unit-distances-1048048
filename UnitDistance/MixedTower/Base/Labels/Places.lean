module

public import UnitDistance.MixedTower.Base.Labels.Numbering

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-!
# Numbering the tame places and choosing global lifts
-/

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Pointwise
namespace UnitDistance.MixedTower.Base.Data

open Labels

variable {B : Type} [Field B] [NumberField B] (D : Data B)

theorem five_i (v : Place B) (h5 : (5:𝓞 B) ∈ v.asIdeal) :
    1-2*D.iO ∈ v.asIdeal ↔ 1+2*D.iO ∉ v.asIdeal := by
  have h : (1+2*D.iO) * (1-2*D.iO) ∈ v.asIdeal := by
    rw [show (1+2*D.iO) * (1-2*D.iO) = 5 by linear_combination -4*D.iO_sq]
    exact h5
  refine ⟨fun hm hp => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr ?_),
    (v.isPrime.mem_or_mem h).resolve_left⟩
  rw [show (1:𝓞 B) = 5 - 2*((1-2*D.iO)+(1+2*D.iO)) by ring]
  exact v.asIdeal.sub_mem h5 (v.asIdeal.mul_mem_left _ (v.asIdeal.add_mem hm hp))

theorem tm_origin : ∃ v : Place B, (5:𝓞 B) ∈ v.asIdeal ∧ 1+2*D.iO ∉ v.asIdeal := by
  obtain ⟨v,h5⟩ := exists_place B 5 (by decide)
  norm_num at h5
  by_cases h : 1+2*D.iO ∈ v.asIdeal
  · refine ⟨move D.j v,?_,?_⟩
    · rw [move_mem,map_ofNat]
      exact h5
    · rw [move_mem,map_add,map_one,map_mul,map_ofNat,D.j_iO,mul_neg,← sub_eq_add_neg,
        D.five_i v h5]
      exact not_not.mpr h
  · exact ⟨v,h5,h⟩

def tmPlace (k : Fin 3) : Place B :=
  ![(exists_place B 3 (by decide)).choose,D.tm_origin.choose,move D.j D.tm_origin.choose] k

theorem tmPlace_three : (3:𝓞 B) ∈ (D.tmPlace 0).asIdeal := by
  have h := (exists_place B 3 (by decide)).choose_spec
  norm_num at h
  exact h

theorem tmPlace_five (k : Fin 3) (hk : k ≠ 0) :
    (5:𝓞 B) ∈ (D.tmPlace k).asIdeal ∧ (1+2*D.iO ∈ (D.tmPlace k).asIdeal ↔ k=2) := by
  have h5 := D.tm_origin.choose_spec.1
  have hi := D.tm_origin.choose_spec.2
  have hi' : 1+2*D.iO ∈ (move D.j D.tm_origin.choose).asIdeal := by
    rw [move_mem,map_add,map_one,map_mul,map_ofNat,D.j_iO,mul_neg,← sub_eq_add_neg,
      D.five_i _ h5]
    exact hi
  have h5' : (5:𝓞 B) ∈ (move D.j D.tm_origin.choose).asIdeal := by rw [move_mem,map_ofNat]; exact h5
  fin_cases k <;> simp_all [tmPlace]

theorem tmPlace_norm (k : Fin 3) :
    (D.tmPlace k).asIdeal.absNorm = if k=0 then 9 else 5 := by
  split
  · subst k
    have h := D.norm_at (by decide) D.type_three (D.tmPlace 0)
    norm_num at h
    exact h.mp D.tmPlace_three
  · rename_i hk
    have h := D.norm_at (by decide) D.type_five (D.tmPlace k)
    norm_num at h
    exact h.mp (D.tmPlace_five k hk).1

theorem tmPlace_injective : Function.Injective D.tmPlace := by
  intro k l h
  have hn := D.tmPlace_norm k
  rw [h,D.tmPlace_norm] at hn
  by_cases hk : k = 0
  · split at hn <;> omega
  by_cases hl : l = 0
  · split at hn <;> omega
  have h1 := (D.tmPlace_five k hk).2
  rw [h,(D.tmPlace_five l hl).2] at h1
  omega

theorem tmPlace_exhaust (v : Place B) (h : v.asIdeal.absNorm = 9 ∨ v.asIdeal.absNorm = 5) :
    ∃ k, D.tmPlace k = v := by
  rcases h with h|h
  · have hc : Nat.card (PrimeNormFiber B 9) = 1 := D.count_nine
    have : Subsingleton (PrimeNormFiber B 9) := (Nat.card_eq_one_iff_unique.mp hc).1
    exact ⟨0,congrArg Subtype.val (Subsingleton.elim
      (⟨D.tmPlace 0,by rw [D.tmPlace_norm]; decide⟩ : PrimeNormFiber B 9) ⟨v,h⟩)⟩
  · let f : Fin 2 → PrimeNormFiber B 5 := fun k =>
      ⟨D.tmPlace k.succ,by simp [D.tmPlace_norm]⟩
    have hinj : Function.Injective f :=
      fun _ _ h => Fin.succ_injective _ (D.tmPlace_injective (congrArg Subtype.val h))
    have hsur : Function.Surjective f :=
      ((Nat.bijective_iff_injective_and_card f).mpr ⟨hinj,by
        rw [Nat.card_fin]; exact D.count_five.symm⟩).surjective
    obtain ⟨k,hk⟩ := hsur ⟨v,h⟩
    exact ⟨k.succ,congrArg Subtype.val hk⟩

theorem j_tmPlace (k : Fin 3) :
    D.j • (D.tmPlace k).asIdeal = (D.tmPlace (-k)).asIdeal := by
  rw [← D.j_move]
  fin_cases k
  · have h3 : (3:𝓞 B) ∈ (move D.j (D.tmPlace 0)).asIdeal := by
      rw [move_mem,map_ofNat]
      exact D.tmPlace_three
    have hn := D.norm_at (by decide) D.type_three (move D.j (D.tmPlace 0))
    norm_num at hn
    obtain ⟨l,hl⟩ := D.tmPlace_exhaust _ (Or.inl (hn.mp h3))
    have h := hn.mp h3
    rw [← hl,D.tmPlace_norm] at h
    split at h
    · subst l
      exact congrArg HeightOneSpectrum.asIdeal hl.symm
    · contradiction
  · rfl
  · exact congrArg HeightOneSpectrum.asIdeal (D.j_move_twice _)

theorem places_exhaust (v : Place B) :
    v ∈ S B ↔ (∃ k, D.dyPlace k = v) ∨ (∃ k, D.tmPlace k = v) := by
  rw [D.mem_S_iff]
  constructor
  · exact Or.imp (D.dyPlace_exhaust v) (D.tmPlace_exhaust v)
  · rintro (⟨k,rfl⟩|⟨k,rfl⟩)
    · exact Or.inl (D.dyPlace_norm k)
    · rw [D.tmPlace_norm]
      split <;> simp

def dyPi (k : Fin 4) : B := ![-1-D.i,3+3*D.i,-1+D.i,3-3*D.i] k
def tmPi (k : Fin 3) : B := ![(1+D.i)*D.z,D.i*D.z,D.z] k
def tmUnit (k : Fin 3) : B := if k=0 then 1+D.i else 2

theorem j_dyPi (k : Fin 4) : D.j (D.dyPi k) = D.dyPi (k+2) := by
  fin_cases k <;> norm_num [dyPi,Fin.reduceFinMk,map_ofNat,D.j_i] <;> ring

end UnitDistance.MixedTower.Base.Data
