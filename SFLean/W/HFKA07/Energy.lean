module

public import SFLean.W.HFKA07.Core
public import SFLean.W.HFKA07.Pairing
public import SFLean.W.HFKA07.Restriction

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA07
open Operators Contrib.BHYP Defs

variable {N : ℕ}

def labelledVector (U : Set R3) (a : ℝ) (g : physicalSpace (H := Lp ℂ 2 (ambientLaw N)) (containerFormDomain N U a)) :
    physicalSpace (H := Lp ℂ 2 (ambientLaw N))
      (euclideanFormDomain (Direction N) (containerAllowed N U a)) :=
  carrierIncl (container_carrier_le_labelled U a) g

theorem labelledVector_coe (U : Set R3) (a : ℝ)
    (g : physicalSpace (H := Lp ℂ 2 (ambientLaw N)) (containerFormDomain N U a)) :
    (labelledVector U a g : Lp ℂ 2 (ambientLaw N)) = (g : Lp ℂ 2 (ambientLaw N)) :=
  carrierIncl_coe (container_carrier_le_labelled U a) g

theorem scalar_lift_iff (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (g : physicalSpace (H := Lp ℂ 2 (ambientLaw N)) (containerFormDomain N U a)) :
    (∃ u : FormJet (Lp ℂ 2 (ambientLaw N)) (Direction N), u ∈ euclideanFormDomain (Direction N) (containerAllowed N U a) ∧
      scalar u = (g : Lp ℂ 2 (ambientLaw N))) ↔
    ∃ u ∈ containerFormDomain N U a, scalar u = (g : Lp ℂ 2 (ambientLaw N)) := by
  constructor
  · rintro ⟨u, hu, hs⟩
    obtain ⟨v, hv, hsv⟩ := labelled_scalar_lift U a hU hu (fun σ =>
      (congrArg (OPW010.permutationPullback σ) hs).trans
        (((OPW010.fixed_permutation_iff σ _).mpr
          ((OPW010.carrier_subset_physical N U a hU g.property).2 σ)).trans hs.symm))
    exact ⟨v, hv, hsv.trans hs⟩
  · rintro ⟨u, hu, hs⟩
    exact ⟨u, container_domain_le_labelled U a hu, hs⟩

theorem criterion_transfer (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U)
    (P : ℝ → physicalSpace (H := Lp ℂ 2 (ambientLaw N))
      (euclideanFormDomain (Direction N) (containerAllowed N U a)) →L[ℂ]
      physicalSpace (H := Lp ℂ 2 (ambientLaw N))
        (euclideanFormDomain (Direction N) (containerAllowed N U a)))
    (hpair : ∀ t, 0 < t → ∀ f g : physicalSpace (H := Lp ℂ 2 (ambientLaw N)) (containerFormDomain N U a),
      inner ℂ (labelledVector U a g) (P t (labelledVector U a f)) =
        inner ℂ g (CC01.CFK.transition N U a hU hb t f))
    (hE : ∀ g : physicalSpace (H := Lp ℂ 2 (ambientLaw N))
      (euclideanFormDomain (Direction N) (containerAllowed N U a)),
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 →
        ‖g‖^2 - Real.exp (-(0:ℝ)*t) * (inner ℂ g (P t g)).re ≤ C*t) ↔
      ∃ u : FormJet (Lp ℂ 2 (ambientLaw N)) (Direction N), u ∈ euclideanFormDomain (Direction N) (containerAllowed N U a) ∧
        scalar u = (g : Lp ℂ 2 (ambientLaw N)))
    (g : physicalSpace (H := Lp ℂ 2 (ambientLaw N)) (containerFormDomain N U a)) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 < t → t ≤ 1 →
      ‖g‖^2 - Real.exp (-(0:ℝ)*t) *
        (inner ℂ g (CC01.CFK.transition N U a hU hb t g)).re ≤ C*t) ↔
      ∃ u ∈ containerFormDomain N U a, scalar u = (g : Lp ℂ 2 (ambientLaw N)) :=
  criterion_inherit (container_carrier_le_labelled U a) P (CC01.CFK.transition N U a hU hb)
    (fun t ht g => hpair t ht g g) hE (scalar_lift_iff U a hU) g

theorem derivative_transfer (U : Set R3) (a : ℝ) (hU : IsOpen U)
    (hb : Bornology.IsBounded U)
    (P : ℝ → physicalSpace (H := Lp ℂ 2 (ambientLaw N))
      (euclideanFormDomain (Direction N) (containerAllowed N U a)) →L[ℂ]
      physicalSpace (H := Lp ℂ 2 (ambientLaw N))
        (euclideanFormDomain (Direction N) (containerAllowed N U a)))
    (hpair : ∀ t, 0 < t → ∀ f g : physicalSpace (H := Lp ℂ 2 (ambientLaw N)) (containerFormDomain N U a),
      inner ℂ (labelledVector U a g) (P t (labelledVector U a f)) =
        inner ℂ g (CC01.CFK.transition N U a hU hb t f))
    (hD : ∀ u : FormJet (Lp ℂ 2 (ambientLaw N)) (Direction N),
      u ∈ euclideanFormDomain (Direction N) (containerAllowed N U a) →
      ∀ g : physicalSpace (H := Lp ℂ 2 (ambientLaw N))
        (euclideanFormDomain (Direction N) (containerAllowed N U a)),
      scalar u = (g : Lp ℂ 2 (ambientLaw N)) →
        Tendsto (fun t : ℝ => t⁻¹ * (‖g‖^2 - (inner ℂ g (P t g)).re))
          (𝓝[>] 0) (𝓝 (scalarForm (ambientLaw N) (fun _ => 1) (fun _ => 0) u)))
    (u : FormJet (Lp ℂ 2 (ambientLaw N)) (Direction N)) (hu : u ∈ containerFormDomain N U a)
    (g : physicalSpace (H := Lp ℂ 2 (ambientLaw N)) (containerFormDomain N U a)) (hs : scalar u = (g : Lp ℂ 2 (ambientLaw N))) :
    Tendsto (fun t : ℝ => t⁻¹ *
      (‖g‖^2 - (inner ℂ g (CC01.CFK.transition N U a hU hb t g)).re))
      (𝓝[>] 0) (𝓝 (kinetic u)) := by
  exact derivative_inherit (container_domain_le_labelled U a)
    (container_carrier_le_labelled U a) P (CC01.CFK.transition N U a hU hb)
    (scalarForm (ambientLaw N) (fun _ => 1) (fun _ => 0)) kinetic
    (fun t ht g => hpair t ht g g)
    (fun v _ => by simp only [scalarForm, one_mul, zero_mul, integral_zero, add_zero, kinetic])
    hD u hu g hs

end SFLean.Full.W.HFKA07
