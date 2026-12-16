module

public import UnitDistance.Octic.Group.Block
public import UnitDistance.Octic.Group.Seed

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! # Reading the dyadic directions after taking the quotient -/

noncomputable section
namespace UnitDistance.Octic.Test.Seed
open Word GroupAugmentation Sqrt241.Magnus
variable {d : Data} (s : Seed d)

def word (g : Dyadic.Gamma) : M :=
  vec s.a g.x * (vec s.b g.y * (vec s.c g.z * (bit s.p g.u * bit (s.p^2) g.v)))

theorem hom_eq (g : Dyadic.Gamma) : s.frame.hom g = d.q (s.word g) := by
  simp only [Dyadic.Frame.hom_apply, Dyadic.Frame.fn, Dyadic.Frame.frob,frame,
    word,vec_map,← map_pow,bit_map,map_mul]

theorem b_shallow (y : Fin 4 → K) : shallow (vec s.b y) :=
  vec_property _ shallow rfl shallow_mul s.b1 y

theorem c_deep (z : Fin 4 → K) : deep (vec s.c z) :=
  vec_property _ deep ⟨rfl,rfl⟩ deep_mul (fun i => ⟨s.c1 i,s.c2 i⟩) z

theorem word_first (g : Dyadic.Gamma) :
    (s.word g).first = (vec s.a g.x).first + (bit s.p g.u).first := by
  have h1 : (vec s.b g.y).first = 0 := s.b_shallow _
  have h2 := (s.c_deep g.z).1
  have h3 : (bit (s.p^2) g.v).first = 0 := bit_shallow _ _
  simp [word,h1,h2,h3]

theorem word_second (g : Dyadic.Gamma) (hu : g.u = 0) (hx : g.x = 0) :
    (s.word g).second = (vec s.b g.y).second + (bit (s.p^2) g.v).second := by
  have hc := s.c_deep g.z
  have hv := bit_shallow s.p g.v
  simp only [word,hx,hu,vec_zero,bit_zero,one_mul]
  rw [Data.mul_second_zero _ _ (shallow_mul _ _ hc.1 hv),Data.mul_second_zero _ _ hv,
    hc.2,zero_add]

structure Probes where
  a : Fin 4 → V →ₗ[K] K
  p : V →ₗ[K] K
  b : Fin 4 → U →ₗ[K] K
  r : U →ₗ[K] K
  c : Fin 4 → Fin 8
  aa : ∀ i j, a j (s.a i).first = if i = j then 1 else 0
  ap : ∀ j, a j s.p.first = 0
  pp : p s.p.first = 1
  bb : ∀ i j, b j (quadraticBracket s.p.first (s.a i).first) = if i = j then 1 else 0
  br : ∀ j, b j (squareTensor s.p.first) = 0
  rr : r (squareTensor s.p.first) = 1
  bs : ∀ j y, y ∈ d.S → b j y = 0
  rs : ∀ y, y ∈ d.S → r y = 0
  cc : ∀ i j, d.C (bracket s.p.first (quadraticBracket s.p.first (s.a i).first))
    (c j) = if i = j then 1 else 0

theorem detected (p : s.Probes) : Dyadic.Gamma.Detected s.frame.hom where
  first g hg := by
    rw [hom_eq] at hg
    have h := d.first _ hg
    rw [word_first] at h
    exact detects_first s.a s.p p.a p.p p.aa p.ap p.pp _ _ h
  second g hu hx hg := by
    rw [hom_eq] at hg
    have h := d.second _ hg
    rw [word_second _ _ hu hx] at h
    exact detects_second d s.b s.b1 s.p p.b p.r
      (by intro i j; rw [s.b2]; exact p.bb i j)
      (by intro j; rw [square_second]; exact p.br j)
      (by rw [square_second]; exact p.rr)
      p.bs p.rs _ _ h
  third z hz := by
    rw [hom_eq] at hz
    have h := d.third _ hz
    simp only [word, Dyadic.Gamma.Z,vec_zero,bit_zero,one_mul,mul_one,(s.c_deep z).2,
      map_zero] at h
    let f (j : Fin 4) : W →ₗ[K] K :=
      (LinearMap.proj (p.c j) : D →ₗ[K] K).comp d.C
    ext j
    have hf : ∀ i j, f j (s.c i).third = if i=j then 1 else 0 := by
      intro i j
      rw [ce]
      exact p.cc i j
    rw [← read_third s.c (fun i => ⟨s.c1 i,s.c2 i⟩) z f hf j]
    change d.C _ (p.c j) = _
    rw [h]
    rfl

end UnitDistance.Octic.Test.Seed
