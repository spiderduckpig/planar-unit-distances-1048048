module

public import UnitDistance.BinaryTower.JetFourRaw
public import UnitDistance.BinaryTower.JetFourWords

/-! The full two-sided ideal vanishes under every allowed reading. -/

@[expose] public section

namespace UnitDistance.BinaryTower.Presentation.Cycling
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

open Slope Slope.Weights
noncomputable section

namespace Quartic
open DirectGrowth.Jet (QuadOK square4 cubic4 quartic4)

open scoped Classical

variable {d H a b c e : ℕ} {C : Cut}

theorem killed_sum (h : QuadOK (d+1) a b c e) (x y : Free ℕ)
    (s : ℕ) (l : List (List ℕ)) (hl : ∀ w ∈ l, w ∈ square4 ++ cubic4 ++ quartic4) :
    coefficient (target d a b c e)
      (x * (l.map (word (fun i => X ((i+s)%(d+1))))).sum * y) = 0 := by
  induction l with
  | nil => simp
  | cons w l ih =>
    rw [List.map_cons,List.sum_cons,mul_add,add_mul,map_add,
      killed_word h x y (hl w (List.mem_cons_self ..)) s,
      ih (fun v hv => hl v (List.mem_cons_of_mem _ hv)),zero_add]

theorem killed_raw (h : QuadOK (d+1) a b c e) (x y : Free ℕ)
    (s i b' n : ℕ) (hu : b' < 2^32) (hn : Trace.Raw.rank (2^i) b' < n)
    (hl : ∀ w ∈ cancel ((Trace.Raw.raw n (2^i) b' 4).map Trace.Raw.Code.letters),
      w ∈ square4 ++ cubic4 ++ quartic4) :
    coefficient (target d a b c e)
      (x * qc (fun t => X ((t+s)%(d+1))) (2^i) b' * y) = 0 := by
  let : CharP (Free ℕ) 2 := charP_of_injective_algebraMap (algebraMap k (Free ℕ)).injective 2
  have hd := expansion (weights (X : ℕ → Free ℕ) (fun t => (t+s)%(d+1))) i b' n hu hn
  have he := killed_deep (d:=d) (a:=a) (b:=b) (c:=c) (e:=e) x y hd
  rw [mul_sub,sub_mul,map_sub,sub_eq_zero] at he
  exact he.symm.trans (killed_sum h x y s _ hl)

theorem read_ideal
    (hst : ∀ j m, label C 4 j m → weight j m < 5 →
      (j=0 ∧ m=2) ∨ (j=2 ∧ m=7) ∨ (j=4 ∧ m=27))
    (h : QuadOK (d+1) a b c e) :
    ideal (constraints d C 4 H) ≤
      LinearMap.ker ((coefficient (target d a b c e)).comp (eraseClock d).toLinearMap) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,z,y,hz,rfl⟩
  change coefficient (target d a b c e) (eraseClock d (x*z*y)) = 0
  rw [map_mul (eraseClock d),map_mul (eraseClock d)]
  rcases hz with hz | ⟨s,j,m,hl,rfl⟩
  · exact killed_deep _ _ (erase_level hz)
  by_cases hw : 5 ≤ weight j m
  · exact killed_deep _ _ (erase_level ((down X hw) (scale_depth (orb_weight X H) s hl)))
  have he : eraseClock d (equation d X H 4 s j m) =
      atScale (fun t => X ((t+s)%(d+1))) 4 j m := by
    have hm := scale_map (eraseClock d).toRingHom (orbit H X) s 4 j m
    have hp : (eraseClock d).toRingHom ∘ orbit H X = fun i => X (i%(d+1)) :=
      funext fun i => erase_letter i
    rw [hp] at hm
    exact hm
  rw [he]
  rcases hst j m hl (lt_of_not_ge hw) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact killed_raw h _ _ s 4 32 66 (by decide) (by decide)
      (fun w hw => by simp only [List.mem_append,square_words w hw,true_or])
  · exact killed_raw h _ _ s 6 112 226 (by decide) (by decide)
      (fun w hw => by simp only [List.mem_append,cubic_words w hw,true_or,or_true])
  · exact killed_raw h _ _ s 8 432 866 (by decide) (by decide)
      (fun w hw => by simp only [List.mem_append,quartic_words w hw,or_true])

theorem descend (H : ℕ)
    (hst : ∀ j m, label C 4 j m → weight j m < 5 →
      (j=0 ∧ m=2) ∨ (j=2 ∧ m=7) ∨ (j=4 ∧ m=27))
    (h : QuadOK (d+1) a b c e) :
    ∃ l : D d C 4 H →ₗ[k] k, ∀ i j t u,
      l (orbit H (letters d C 4 H) i * orbit H (letters d C 4 H) j *
        orbit H (letters d C 4 H) t * orbit H (letters d C 4 H) u) =
        (if a%(d+1) = i%(d+1) then 1 else 0) * (if b%(d+1) = j%(d+1) then 1 else 0) *
        (if c%(d+1) = t%(d+1) then 1 else 0) * (if e%(d+1) = u%(d+1) then 1 else 0) := by
  obtain ⟨l,hl⟩ := descend_linear _ _ (read_ideal (H:=H) hst h)
  refine ⟨l,fun i j t u => ?_⟩
  let p := project (constraints d C 4 H)
  have he (v : ℕ) : orbit H (letters d C 4 H) v = p (orbit H X v) :=
    (congrFun (mapped p.toRingHom X (H:=H)) v).symm
  rw [he,he,he,he,← map_mul,← map_mul,← map_mul,hl]
  simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_mul,erase_letter]
  have hw : X (i%(d+1)) * X (j%(d+1)) * X (t%(d+1)) * X (u%(d+1)) =
      word X (target d i j t u) := by simp [target,mul_assoc]
  rw [hw,read_word]
  simp only [target,List.cons.injEq,and_true]
  clear h hst hl he hw
  split_ifs <;> simp_all

end Quartic
end

end UnitDistance.BinaryTower.Presentation.Cycling
