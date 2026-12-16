module

public import UnitDistance.Octic.Group.Paired
public import UnitDistance.Octic.Group.Assembly
public import UnitDistance.Octic.Group.Action

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# 2²⁰ distinct conjugates from the octic action

No action on the whole truncated tensor quotient is required. Only the
first terms of the twelve chosen lifts and their conjugates enter the
proof. The five linear and fifteen quadratic witnesses suffice.
-/

noncomputable section
namespace UnitDistance.Octic.Test.Orbit
open Word Sqrt241.Magnus Table

abbrev Param := (Fin 5 → K) × (Fin 15 → K)

variable {A B : Type} [_root_.Group A] [_root_.Group B]

def low (a : Fin 12 → A) (i : Fin 5) := a (baseCol i)
def high (a : Fin 12 → A) (i : Fin 15) :=
  let g := a (commCol i).1
  let h := a (commCol i).2
  g * h * g⁻¹ * h⁻¹

def word (a : Fin 12 → A) (u : Param) := vec (low a) u.1 * vec (high a) u.2

theorem word_map (f : A →* B) (a : Fin 12 → A) (u : Param) :
    f (word a u) = word (fun i => f (a i)) u := by
  rw [word,word,map_mul,← vec_map,← vec_map]
  simp only [high,low,map_mul,map_inv]
  rfl

theorem word_conj (c : A) (a : Fin 12 → A) (u : Param) :
    c * word a u * c⁻¹ = word (fun i => c * a i * c⁻¹) u :=
  word_map (MulAut.conj c).toMonoidHom a u

theorem pair_high (x y : Fin 12 → M) (i : Fin 15) :
    high (fun j => (x j,y j)) i =
      (ad (x (commCol i).1) (x (commCol i).2), ad (y (commCol i).1) (y (commCol i).2)) := rfl

theorem word_pair (x y : Fin 12 → M) (u : Param) :
    word (fun j => (x j,y j)) u = (word x u,word y u) := by
  apply Prod.ext
  · exact word_map (MonoidHom.fst M M) _ _
  · exact word_map (MonoidHom.snd M M) _ _

variable (d₀ : Data) (hS : d₀.S = LinearMap.range (Sqrt241.Magnus.coordinateCombination row))
    (x y : Fin 12 → M)
  (hx : ∀ i, (x i).first = e i) (hy : ∀ i, (y i).first = conjCol i)

include hS hx hy in
theorem injective : Function.Injective (fun u : Param =>
    d₀.q (word x u * (word y u)⁻¹)) := by
  let a := fun j => (x j,y j)
  have h : Function.Injective (fun u : Param => d₀.q (Pair.delta (word a u))) := by
    apply Pair.separate d₀ (low a) (high a) probe₁ probe₂
    · intro i j
      change probe₁ j ((x (baseCol i)).first - (y (baseCol i)).first) = _
      rw [hx,hy]
      exact certify_base i j
    · intro i
      rw [show high a i = _ from pair_high x y i]
      exact ⟨ad_first _ _,ad_first _ _⟩
    · intro i j
      rw [show high a i = _ from pair_high x y i]
      simp only [ad_second,hx,hy]
      exact certify_quadratic i j
    · intro j z hz
      rw [hS] at hz
      exact vanish (probe₂ j) row (fun i => certify_rel i j) z hz
  simpa only [a,word_pair,Pair.delta] using h

theorem card_param : Nat.card Param = 2^20 := by
  norm_num [Param,K,Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_zmod]

variable {G H : Type} [_root_.Group G] [_root_.Group H] [Finite G]

include hS hx hy in
theorem index_of_rows (ι : H →* G) (hι : Function.Injective ι)
    (π : H →* d₀.Q) (c : G) (a b : Fin 12 → H)
    (ha : ∀ i, π (a i) = d₀.q (x i))
    (hb : ∀ i, π (b i) = d₀.q (y i))
    (hc : ∀ i, c * ι (a i) * c⁻¹ = ι (b i)) :
    2^20 ≤ (Subgroup.centralizer ({c} : Set G)).index := by
  rw [← card_param]
  apply TruncatedMagnus.card_le_centralizer_index_of_conjugates_injective c
    (fun u : Param => ι (word a u))
  have he (u : Param) : ι (word a u) * c * (ι (word a u))⁻¹ * c⁻¹ =
      ι (word a u * (word b u)⁻¹) := by
    have h : c * ι (word a u) * c⁻¹ = ι (word b u) := by
      rw [word_map,word_conj,word_map ι b]
      simp only [hc]
    rw [map_mul,map_inv,← h]
    group
  intro u v huv
  have hh := congrArg (fun z => z * c⁻¹) huv
  change ι (word a u) * c * (ι (word a u))⁻¹ * c⁻¹ =
    ι (word a v) * c * (ι (word a v))⁻¹ * c⁻¹ at hh
  rw [he,he] at hh
  have hp := congrArg π (hι hh)
  apply injective d₀ hS x y hx hy
  change d₀.q (word x u * (word y u)⁻¹) = d₀.q (word x v * (word y v)⁻¹)
  simpa only [map_mul,map_inv,word_map,ha,hb] using hp

include hx hy in
theorem index (X : Pattern M) (ι : H →* G) (hι : Function.Injective ι)
    (π : H →* (d X).Q) (c : G) (a b : Fin 12 → H)
    (ha : ∀ i, π (a i) = (d X).q (x i))
    (hb : ∀ i, π (b i) = (d X).q (y i))
    (hc : ∀ i, c * ι (a i) * c⁻¹ = ι (b i)) :
    2^20 ≤ (Subgroup.centralizer ({c} : Set G)).index :=
  index_of_rows (d X) rfl x y hx hy ι hι π c a b ha hb hc

end UnitDistance.Octic.Test.Orbit
