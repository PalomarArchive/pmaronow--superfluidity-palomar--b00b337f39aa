module

public import SFLean.Full.Contrib.AFD29.Coordinates
public import SFLean.W.AFD29.EntropyTools
public import SFLean.W.AFD29.Uniqueness

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD29
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.AFD29

/-- Native spectral entropy equals operator entropy after a coordinate embedding. -/
theorem embeddedState_entropy {g : Geometry} {n : ℕ} (σ : State g n)
    (U : Scalar g n →ₗᵢ[ℂ] Entropy.Hilbert ℕ)
    (hσ : spectralStateValid σ) (hS : finiteEntropy σ) :
    Entropy.Density (Entropy.coordinateBasis _) (Entropy.isometricImage U (THX002.stateOperator σ)) ∧
    Entropy.FiniteEntropy (Entropy.coordinateBasis _)
      (Entropy.isometricImage U (THX002.stateOperator σ)) ∧
    Entropy.entropy (Entropy.coordinateBasis _)
      (Entropy.isometricImage U (THX002.stateOperator σ)) = entropy σ := by
  let a := OAI.HardSphere.Density.basis (Scalar g n)
  obtain ⟨hd, hf, he⟩ := isometryEntropy a (Entropy.coordinateBasis _) U
    (THX002.stateOperator σ) (THX002.stateOperator_density hσ a)
      (THX002.stateOperator_finiteEntropy hσ hS a)
  exact ⟨hd, hf, he.trans (THX002.stateOperator_entropy hσ hS a)⟩

theorem shannon_eq_colorEntropy {g : Geometry} {J : ℕ} (l : LocalizationData g J) :
    Entropy.shannon l.weight = colorEntropy l := by
  simp only [Entropy.shannon, colorEntropy, Real.negMulLog, neg_mul,
    Finset.sum_neg_distrib]

/-- The analytic work remaining is entirely in the operator realization and marginals. -/
theorem colorEntropy_of_coordinates {p : Parameters} {J : ℕ} {O : Set Point}
    {σ : State p.geometry J} {m : Masks} {l : LocalizationData p.geometry J}
    (d : ColorCoordinates p.geometry J)
    (hσ : stateValid (radius p) univ σ) (hS : finiteEntropy σ)
    (hv : localizationValid p O l) (hd : ColorDilationRelation σ m l d)
    (hm : ∀ j, 0 < l.weight j →
      Entropy.Marginal (Equiv.refl _) (d.joint j) (encodedInside d l j) ∧
      Entropy.Marginal (Equiv.prodComm ℕ ℕ) (d.joint j) (encodedOutside d l j)) :
    entropy σ ≤ colorEntropy l +
      ∑ j, l.weight j * (entropy (l.inside j) + entropy (l.outside j)) := by
  classical
  have hinput := embeddedState_entropy σ d.input (THW016.stateValid_spectral hσ) hS
  have hin (j) (hj : 0 < l.weight j) := embeddedState_entropy (l.inside j)
    (d.insideImage j) (THW016.stateValid_spectral (hv.2.2 j hj).1)
      (hv.2.2 j hj).2.2.1
  have hout (j) (hj : 0 < l.weight j) := embeddedState_entropy (l.outside j)
    (d.outsideImage j) (THW016.stateValid_spectral (hv.2.2 j hj).2.2.2.1)
      (hv.2.2 j hj).2.2.2.2.2
  have hb := entropy_le_register_marginals (Entropy.coordinateBasis _) (Nat.succ_pos J)
    d.projection hd.1 (encodedInput d σ) hinput.1 hinput.2.1 l.weight hd.2.1
    d.joint (encodedInside d l) (encodedOutside d l) d.jointImage
    (fun j hj => (hd.2.2 j hj).1) (fun j hj => (hd.2.2 j hj).2.1)
    (fun j hj => ⟨(hin j hj).1, (hin j hj).2.1⟩)
    (fun j hj => ⟨(hout j hj).1, (hout j hj).2.1⟩)
    (fun j hj => (hm j hj).1) (fun j hj => (hm j hj).2)
  simp only [encodedInput, encodedInside, encodedOutside] at hb
  rw [hinput.2.2, shannon_eq_colorEntropy] at hb
  apply hb.trans_eq
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : 0 < l.weight j
  · exact congrArg (fun z : ℝ => l.weight j * z)
      (congrArg₂ (· + ·) (hin j hj).2.2 (hout j hj).2.2)
  · have hz : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hv.1 j)
    simp only [hz, zero_mul]

theorem ColorEntropyStatement_of_residuals
    (hd : SFLean.Full.Contrib.AFD29.ColorDilationStatement)
    (hm : SFLean.Full.Contrib.AFD29.ColorPartialTraceStatement) :
    SFLean.Full.Contrib.AFD.ColorEntropyStatement := by
  intro _hssa hiso q hp _hdom J O m σ l hmask hσ hk hS hl hv
  obtain ⟨d, hdata⟩ := hd hiso q hp J O m σ l hmask hσ hk hl hv
  exact colorEntropy_of_coordinates d hσ hS hv hdata
    (hm q hp J O m σ l d hmask hσ hk hl hv hdata)

end SFLean.Full.W.AFD29
