module

public import SFLean.Full.Contrib.SUPT.Foundations
public import SFLean.Full.Contrib.BHYP.FeynmanKac
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.WSFK
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

def flatten (N : ℕ) (L : Length) :
    Defs.Paths.Configuration N L ≃ₜ Contrib.BHYP.Periodic (Direction N) L :=
  (Homeomorph.piCurry (X := Fin N) (Y := Fin 3) (Z := AddCircle L.val)).symm

theorem measurable_flatten (N : ℕ) (L : Length) : Measurable (flatten N L) :=
  Measurable.of_eval fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)

theorem measurable_unflatten (N : ℕ) (L : Length) : Measurable (flatten N L).symm :=
  Measurable.of_eval fun i => Measurable.of_eval fun c => measurable_pi_apply (i,c)

theorem colorAllowed_open {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) : IsOpen (colorAllowed B σ) := by
  rcases hgeometry with ⟨_, _, _, _, _, _, _, _, ho, hr, hp, _⟩
  simp only [colorAllowed, ofPred_and, ofPred_forall]
  refine IsOpen.inter ?_ (IsOpen.inter ?_ ?_)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      ho.preimage (continuous_apply i)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun _ => hp.preimage
        (show Continuous (fun x : Defs.Paths.Configuration N L => (x i, x j)) from
          (continuous_apply i).prodMk (continuous_apply j))
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun n =>
      isOpen_iInter_of_finite fun _ => (hr n).preimage (continuous_apply i)

def flatAllowed {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C) (σ : Assignment N C) :
    Set (Contrib.BHYP.Periodic (Direction N) L) :=
  (flatten N L).symm ⁻¹' colorAllowed B σ

def flatRates {N C : ℕ} (σ : Assignment N C) : Direction N → ℝ :=
  fun p => colorCoefficients σ p.1

def flatPotential {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C) (σ : Assignment N C)
    (V : Defs.Paths.Configuration N L → ℝ) :
    Contrib.BHYP.Periodic (Direction N) L → ℝ :=
  fun x => sectorGap B σ + V ((flatten N L).symm x)

theorem flatRates_pos {N C : ℕ} (σ : Assignment N C) (p : Direction N) :
    0 < flatRates σ p := colorCoefficients_pos σ p.1

theorem flatPotential_measurable {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C) (σ : Assignment N C)
    (V : Defs.Paths.Configuration N L → ℝ) (hV : Measurable V) :
    Measurable (flatPotential B σ V) :=
  measurable_const.add (hV.comp (measurable_unflatten N L))

theorem flatPotential_bound {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C) (σ : Assignment N C)
    (V : Defs.Paths.Configuration N L → ℝ) (M : ℝ)
    (hM : ∀ x, |V x| ≤ M) (x : Contrib.BHYP.Periodic (Direction N) L) :
    |flatPotential B σ V x| ≤ |sectorGap B σ| + max 0 M := by
  exact (abs_add_le _ _).trans (add_le_add_right ((hM _).trans (le_max_right _ _)) _)

theorem periodic_instance (h : Contrib.BHYP.FeynmanKacStatement)
    {N C : ℕ} {L : Length} (B : ColorGeometry (Torus L) N C)
    (hgeometry : Fix2.SAND.GeometricRealization B (torusCharts L))
    (σ : Assignment N C) (V : Defs.Paths.Configuration N L → ℝ)
    (hV : Measurable V) (M : ℝ) (hM : ∀ x, |V x| ≤ M) :
    (∀ t x y, Contrib.BHYP.periodicMass (Direction N) L (flatRates σ)
      (flatAllowed B σ) (flatPotential B σ V) t x y ≠ ⊤) ∧
    Contrib.BHYP.KernelEnergyStatement (Contrib.BHYP.periodicLaw (Direction N) L)
      (Contrib.BHYP.periodicFormDomain (Direction N) L (flatAllowed B σ))
      (Contrib.BHYP.scalarForm (Contrib.BHYP.periodicLaw (Direction N) L)
        (flatRates σ) (flatPotential B σ V))
      (Contrib.BHYP.periodicKernel (Direction N) L (flatRates σ)
        (flatAllowed B σ) (flatPotential B σ V))
      (|sectorGap B σ| + max 0 M) := by
  exact h.2.1 (Direction N) L (flatRates σ) (flatRates_pos σ)
    (flatAllowed B σ) ((colorAllowed_open B hgeometry σ).preimage
      (flatten N L).symm.continuous)
    (flatPotential B σ V) (flatPotential_measurable B σ V hV)
    (|sectorGap B σ| + max 0 M) (add_nonneg (abs_nonneg _) (le_max_left _ _))
    (flatPotential_bound B σ V M hM)

end SFLean.Full.W.WSFK
