module

public import UnitDistance.BinaryTower.DirectReprice
public import UnitDistance.BinaryTower.CoinFiveReadings

@[expose] public section

/-! The first derivative of a translated positive-order row
depends only on the augmentation of the multiplier. The label
itself pulls back along arbitrary homomorphisms. -/
namespace UnitDistance.BinaryTower.Ramification.Compare.Transport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
noncomputable section


open GroupAugmentation Finset DirectGrowth DirectGrowth.ExtendField
open TenGrowth (k)
open SixGrowth (V Character)
open TameGrowth (read read_zero)
open CoinFive (pull reading reading_zero)
open scoped Classical

variable {U G M : Type} [Group U] [Group G] [Field M] [Algebra k M]

theorem reading_mul (c : Character U) (a : A M U) {b : A M U}
    (hb : b ∈ power M U 1) :
    reading c (a*b) = augmentation M U a * reading c b := by
  have h : a - augmentation M U a • 1 ∈ power M U 1 := by simp [power_one]
  have he := reading_zero c (mul_mem_add M U h hb)
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  exact he

theorem read_induced (q : U →* G) (c : Character G) (x : A k U) :
    read c (induced k U q x) = read (pull q c) x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change read c (induced k U q (delta k g)) = read (pull q c) (delta k g)
    rw [induced_delta]
    simp [TameGrowth.read,c.deltaD,(pull q c).deltaD]
    rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul a x hx => rw [map_smul,map_smul,map_smul,hx]

theorem aug_induced (q : U →* G) (x : A k U) :
    augmentation k G (induced k U q x) = augmentation k U x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change augmentation k G (induced k U q (delta k g)) = augmentation k U (delta k g)
    rw [induced_delta,augmentation_delta,augmentation_delta]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul a x hx => rw [map_smul,map_smul,map_smul,hx]

theorem sandwich (q : U →* G) (c : Character G) (a z : A k G)
    {x : A k U} (hx : augmentation k U x = 0) :
    read c (a * induced k U q x * z) =
    augmentation k G a * read (pull q c) x * augmentation k G z := by
  have h : induced k U q x ∈ power k G 1 := by
    rw [power_one]
    exact LinearMap.mem_ker.mpr ((aug_induced q x).trans hx)
  have ha : a - augmentation k G a • 1 ∈ power k G 1 := by simp [power_one]
  have hz : z - augmentation k G z • 1 ∈ power k G 1 := by simp [power_one]
  have he := read_zero c (mul_mem_add k G ha h)
  rw [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,smul_eq_mul,sub_eq_zero,read_induced] at he
  have hf := read_zero c (mul_mem_add k G (mul_mem_left k G 1 a _ h) hz)
  rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hf
  rw [hf,he,mul_comm (augmentation k G z)]


variable (q : U →* G) (v : Fin 12 → V G)
    (b : ℕ → Vec M U) (J : Finset ℕ) (c : Fin 9 → Character G)
    (E : Submodule M (Fin 9 → Fin 9 → M)) (idx : Fin 9 → Fin 12)

def labelMatrix (x : Vec M U) : Fin 9 → Fin 9 → M :=
  fun i j => ∑ t : Fin 12, reading (pull q (c i)) (x t) *
    algebraMap k M (augmentation k G (v t (idx j)))

theorem label_allRows (hb : ∀ l ∈ J, ∀ t, b l t ∈ power M U 1)
    (hc : ∀ l ∈ J, labelMatrix q v c idx (b l) ∈ E)
    {x : Vec M U} (hx : x ∈ allRows b J) :
    (∀ t, x t ∈ power M U 1) ∧ labelMatrix q v c idx x ∈ E := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,hi,a,_,rfl⟩ := h
    refine ⟨fun t => mul_mem_left M U 1 a _ (hb i hi t),?_⟩
    have he : labelMatrix q v c idx (a • b i) =
        augmentation M U a • labelMatrix q v c idx (b i) := by
      funext u j
      simp only [labelMatrix,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun t _ => by rw [reading_mul _ _ (hb i hi t),mul_assoc])
    rw [he]
    exact E.smul_mem _ (hc i hi)
  | zero =>
    refine ⟨fun _ => Submodule.zero_mem _,?_⟩
    rw [show labelMatrix q v c idx (0 : Vec M U) = 0 by funext i j; simp [labelMatrix]]
    exact E.zero_mem
  | add x y _ _ hx hy =>
    refine ⟨fun t => Submodule.add_mem _ (hx.1 t) (hy.1 t),?_⟩
    have he : labelMatrix q v c idx (x+y) =
        labelMatrix q v c idx x + labelMatrix q v c idx y := by
      funext i j
      simp only [labelMatrix,Pi.add_apply,map_add,add_mul,sum_add_distrib]
    rw [he]
    exact E.add_mem hx.2 hy.2
  | smul a x _ hx =>
    refine ⟨fun t => Submodule.smul_mem _ _ (hx.1 t),?_⟩
    have he : labelMatrix q v c idx (a • x) = a • labelMatrix q v c idx x := by
      funext i j
      simp only [labelMatrix,Pi.smul_apply,map_smul,smul_eq_mul,mul_sum,mul_assoc]
    rw [he]
    exact E.smul_mem _ hx.2


def globalMatrix (M : Type) [Field M] [Algebra k M] (w : V G) :
    Fin 9 → Fin 9 → M :=
  fun i j => algebraMap k M (read (c i) (w (idx j)))

theorem label_send (a : A k G) (x : V U) (hx : ∀ t, (liftVec M x) t ∈ power M U 1) :
    globalMatrix c idx M (Induce.substitute v (Induce.send q a x)) =
      algebraMap k M (augmentation k G a) • labelMatrix q v c idx (liftVec M x) := by
  have hz (t : Fin 12) : augmentation k U (x t) = 0 := by
    have hh := hx t
    rw [power_one] at hh
    have h : augmentation M U (includeK M U (x t)) = 0 := hh
    rwa [aug,map_eq_zero_iff _ (algebraMap k M).injective] at h
  funext i j
  change algebraMap k M (read (c i) (∑ t, a * induced k U q (x t) * v t (idx j))) = _
  simp only [map_sum,Pi.smul_apply,smul_eq_mul,labelMatrix,mul_sum]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [sandwich _ _ _ _ (hz t),map_mul,map_mul,mul_assoc,reading,liftVec,extend_apply]

/-- A linear condition on the label matrices of the given generators
holds on every binary row after scalar descent, induction along q,
and substitution into the global coordinates. -/
theorem push_labels
    (hb : ∀ l ∈ J, ∀ t, b l t ∈ power M U 1)
    (hc : ∀ l ∈ J, (fun i j => ∑ t : Fin 12, reading (pull q (c i)) (b l t) *
      algebraMap k M (augmentation k G (v t (idx j)))) ∈ E) :
    ∀ w ∈ push q v (binaryRows b J),
      (fun i j => algebraMap k M (augmentation k G ((c i).D (w (idx j))))) ∈ E := by
  rintro _ ⟨y,hy,rfl⟩
  change globalMatrix c idx M (Induce.substitute v y) ∈ E
  change y ∈ Submodule.span k _ at hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨a,x,hx,rfl⟩ := h
    obtain ⟨hx',hE⟩ := label_allRows q v b J c E idx hb hc
      (show liftVec M x ∈ allRows b J from hx)
    rw [label_send _ _ _ _ _ _ hx']
    exact E.smul_mem _ hE
  | zero =>
    rw [map_zero,show globalMatrix c idx M 0 = 0 by funext i j; simp [globalMatrix]]
    exact E.zero_mem
  | add x y _ _ hx hy =>
    rw [map_add,show ∀ u v : V G, globalMatrix c idx M (u+v) =
      globalMatrix c idx M u + globalMatrix c idx M v by
        intro u v; funext i j; simp [globalMatrix]]
    exact E.add_mem hx hy
  | smul a x _ hx =>
    rcases (by decide : ∀ a : k, a = 0 ∨ a = 1) a with h | h
    · rw [h,zero_smul,map_zero,show globalMatrix c idx M 0 = 0 by funext i j; simp [globalMatrix]]
      exact E.zero_mem
    rwa [h,one_smul]


end
end UnitDistance.BinaryTower.Ramification.Compare.Transport
