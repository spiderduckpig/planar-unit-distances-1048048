module

public import UnitDistance.MixedTower.Layers.Indices
public import UnitDistance.MixedTower.Layers.Assembly

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open NumberField IsDedekindDomain UnitDistance.NumberFieldAnalysis
open scoped Classical
namespace UnitDistance.MixedTower.Layers

variable {B K : Type} [Field B] [NumberField B] [Field K] [NumberField K] [Algebra B K]

open NumberField.ComplexEmbedding
open HilbertRamification AlgebraicNumberTheory.Valuations
open RamificationTheory.LocalField
open scoped Localization

variable [IsGalois B K]
abbrev Above (K : Type) [Field K] [Algebra B K] (v : Place B) :=
  AbsoluteValueExtension (HeightOneSpectrum.adicAbv B v) K

abbrev Completed (v : Place B) (w : Above K v) :=
  LocalizedCompletion (HeightOneSpectrum.adicAbv B v) w

variable (v : Place B) (w : Above K v)
local instance sep : Algebra.IsSeparable (ChosenFinitePlaceBaseCompletion v) (Completed v w) :=
  (Localization.galois v w).to_isSeparable

def LocalDyadic (i : Fin 4) : Prop :=
  Local.LocalBounds (ChosenFinitePlaceBaseCompletion v) (Completed v w) (Groups.quaternion i) ∧
  Nat.card Gal(Completed v w / ChosenFinitePlaceBaseCompletion v) = e₂ i * 8

def LocalInertia (e : ℕ) : Prop :=
  Nat.card (localLowerRamificationGroup (ChosenFinitePlaceBaseCompletion v) (Completed v w) 0) = e

def LocalType (e f : ℕ) : Prop :=
  LocalInertia v w e ∧
  Nat.card Gal(Completed v w / ChosenFinitePlaceBaseCompletion v) = e*f

structure LocalData (B K : Type) [Field B] [NumberField B] [Field K] [NumberField K]
    [Algebra B K] [IsGalois B K] where
  dy : Fin 4 → Place B
  injective : Function.Injective dy
  norm : ∀ i, (dy i).asIdeal.absNorm = 2
  two : ∀ i, ∃ w : Above K (dy i), LocalDyadic (dy i) w i
  tame : ∀ v : Place B, v.asIdeal.absNorm = 5 ∨ v.asIdeal.absNorm = 9 →
    ∃ w : Above K v, LocalType v w 2 2
  seven : ∀ v : Place B, v.asIdeal.absNorm = 49 → ∃ w : Above K v, LocalType v w 1 2
  away : ∀ v : Place B, v ∉ Base.S B → ∃ w : Above K v, LocalInertia v w 1

namespace LocalData
variable (s : LocalData B K)

def splitting : Splitting B K where
  dy := s.dy
  injective := s.injective
  norm := s.norm
  two i := by
    obtain ⟨w,h,h'⟩ := s.two i
    exact Localization.dyadic _ w i h h'
  tame v hv := by
    obtain ⟨w,h,h'⟩ := s.tame v hv
    exact Localization.indices v w 2 2 h h'
  seven v hv Q := by
    obtain ⟨w,h,h'⟩ := s.seven v hv
    exact (Localization.indices v w 1 2 h h' Q).2
  away v hv Q := by
    obtain ⟨w,h⟩ := s.away v hv
    exact (Localization.e v w Q).symm.trans h

theorem different : DyadicBound s.splitting := by
  intro i Q
  obtain ⟨w,h,_⟩ := s.two i
  exact Localization.different _ w h Q

end LocalData

include B in
theorem layer_of_local (D : Base.Data B) (s : LocalData B K)
    (φ : K →+* ℂ) (c : Gal(K/ℚ)) (hc : IsConj φ c)
    (a r : K) (ha : a^2 = -2) (hr : r^2 = 3)
    (hi : 67108864 ≤ (Subgroup.centralizer ({c} : Set Gal(K/ℚ))).index) (hs : Sparse K) :
    MixedTower.Layer K φ c :=
  layer D s.splitting s.different φ c hc a r ha hr hi hs

end UnitDistance.MixedTower.Layers
