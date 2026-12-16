module

public import UnitDistance.Octic.Group.Block

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # Paired words and conjugation

Store the images of a word and its conjugate together in the test
group. Reading their difference in two stages only uses the first
coordinates of the generators and their conjugates.
-/

noncomputable section
namespace UnitDistance.Octic.Test.Pair
open Word Sqrt241.Magnus

abbrev P := M × M
def delta (z : P) := z.1 * z.2⁻¹
def zero (z : P) := shallow z.1 ∧ shallow z.2

@[simp] theorem delta_first (z : P) : (delta z).first = z.1.first - z.2.first := by
  rw [delta,Sqrt241.Magnus.Group.mul_first,Sqrt241.Magnus.Group.inv_first,sub_eq_add_neg]

theorem delta_second (z : P) (hz : zero z) :
    (delta z).second = z.1.second - z.2.second := by
  have h : z.2.first = 0 := hz.2
  ext i j
  simp only [delta,Sqrt241.Magnus.Group.mul_second,Sqrt241.Magnus.Group.inv_first,
    Sqrt241.Magnus.Group.inv_second,h,Pi.zero_apply,Pi.neg_apply,neg_zero,mul_zero,
    add_zero,Pi.sub_apply,sub_eq_add_neg]

theorem zero_mul (z w : P) (hz : zero z) (hw : zero w) : zero (z*w) :=
  ⟨shallow_mul _ _ hz.1 hw.1,shallow_mul _ _ hz.2 hw.2⟩

theorem delta_mul (z w : P) :
    (delta (z*w)).first = (delta z).first + (delta w).first := by
  simp only [delta_first,Prod.fst_mul,Prod.snd_mul,Sqrt241.Magnus.Group.mul_first]
  abel

theorem delta_high (z w : P) (hz : zero z) (hw : zero w) :
    (delta (z*w)).second = (delta z).second + (delta w).second := by
  rw [delta_second _ (zero_mul _ _ hz hw),delta_second z hz,delta_second w hw,
    Prod.fst_mul,Prod.snd_mul,Data.mul_second_zero _ _ hw.1,Data.mul_second_zero _ _ hw.2]
  abel

theorem first_equal (d : Data) (x y : M) (h : d.q x = d.q y) : x.first = y.first := by
  apply d.descend (fun z => z.first) _ x y h
  intro a b hb _ _
  simp [hb]

theorem second_equal (d : Data) (f : U →ₗ[K] K) (hf : ∀ y, y ∈ d.S → f y = 0)
    (x y : M) (h : d.q x = d.q y) : f x.second = f y.second := by
  apply d.descend (fun z => f z.second) _ x y h
  intro a b hb hbs _
  rw [Data.mul_second_zero _ _ hb,map_add,hf _ hbs,add_zero]

variable (d : Data) {r t : ℕ} (a : Fin r → P) (b : Fin t → P)
  (f : Fin r → V →ₗ[K] K) (g : Fin t → U →ₗ[K] K)

theorem separate (ha : ∀ i j, f j ((a i).1.first - (a i).2.first) = if i=j then 1 else 0)
    (hb : ∀ i, zero (b i))
    (hc : ∀ i j, g j ((b i).1.second - (b i).2.second) = if i=j then 1 else 0)
    (hg : ∀ i y, y ∈ d.S → g i y = 0) :
    Function.Injective (fun uv : (Fin r → K) × (Fin t → K) =>
      d.q (delta (vec a uv.1 * vec b uv.2))) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ h
  change d.q (delta (vec a u * vec b v)) = d.q (delta (vec a u' * vec b v')) at h
  have hz (z : Fin t → K) : zero (vec b z) := vec_property b zero ⟨rfl,rfl⟩ zero_mul hb z
  have he (z : Fin t → K) : (delta (vec b z)).first = 0 := by
    rw [delta_first,show (vec b z).1.first = 0 from (hz z).1,
      show (vec b z).2.first = 0 from (hz z).2,sub_zero]
  have h1 := first_equal _ _ _ h
  rw [delta_mul,delta_mul,he,he,add_zero,add_zero] at h1
  have hu : u = u' := by
    funext j
    have hr (x : Fin r → K) : f j (delta (vec a x)).first = x j :=
      (Word.read a (fun _ => True) trivial (by simp) (by simp)
        (fun y => f j (delta y).first) (by simp [delta])
        (by intro y z _ _; rw [delta_mul,map_add])
        j (by intro i; rw [delta_first]; exact ha i j) x).2
    rw [← hr u,← hr u',h1]
  subst u'
  have h2 : d.q (delta (vec b v)) = d.q (delta (vec b v')) := by
    simp only [delta,Prod.fst_mul,Prod.snd_mul,mul_inv_rev,map_mul,map_inv,mul_assoc] at h ⊢
    have h' := mul_left_cancel h
    rw [← mul_assoc,← mul_assoc (d.q (vec b v').1)] at h'
    exact mul_right_cancel h'
  have hv : v = v' := by
    funext j
    have hr (z : Fin t → K) : g j (delta (vec b z)).second = z j :=
      (Word.read b zero ⟨rfl,rfl⟩ zero_mul hb
        (fun y => g j (delta y).second) (by simp [delta])
        (by intro w y hw hy; simp [delta_high _ _ hw hy])
        j (by intro i; rw [delta_second _ (hb i)]; exact hc i j) z).2
    rw [← hr v,← hr v',second_equal _ (g j) (hg j) _ _ h2]
  exact Prod.ext rfl hv

end UnitDistance.Octic.Test.Pair
