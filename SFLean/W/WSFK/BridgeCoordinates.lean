module

public import SFLean.W.WSFK.Coordinates
public import Mathlib.MeasureTheory.Group.AddCircle

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.WSFK
open SFLean.Full.Challenge.V2.Stiffness
open Paths
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.SUPT

def flatStart {N : ℕ} (X : Start N) : Contrib.BHYP.Euclidean (Direction N) :=
  WithLp.toLp 2 (fun p => X p.1 p.2)

def flatSector (N : ℕ) : Sector N ≃ (Direction N → ℤ) :=
  (Equiv.curry (Fin N) (Fin 3) ℤ).symm

theorem flat_representative {N : ℕ} {L : Length} (X : Defs.Paths.Configuration N L) :
    WithLp.toLp 2 (Contrib.BHYP.periodicRepresentative (Direction N) L (flatten N L X)) =
      flatStart (Paths.representative N L X) := rfl

theorem flat_endpoint {N : ℕ} {L : Length} (Y : Defs.Paths.Configuration N L)
    (k : Sector N) :
    WithLp.toLp 2 (fun p =>
      Contrib.BHYP.periodicRepresentative (Direction N) L (flatten N L Y) p +
        L.val * (flatSector N k p : ℝ)) =
      flatStart (liftedEndpoint N L (Paths.representative N L Y) k) := by
  rfl

theorem mixed_bridgePoint {N C : ℕ} (σ : Assignment N C) (t : Duration)
    (X Y : Start N) (w : Direction N → Noise) (s : Time) (i : Fin N) (c : Fin 3) :
    Contrib.BHYP.bridgePoint (Direction N) (flatRates σ) t (flatStart X) (flatStart Y)
      w s (i,c) = mixedPaths N t (colorCoefficients σ) X Y w s i c := by
  simp only [Contrib.BHYP.bridgePoint, flatRates, flatStart, mixedPaths, 
    ContinuousMap.coe_mk]
  congr 2
  ring

theorem projected_mixed_bridgePoint {N C : ℕ} {L : Length} (σ : Assignment N C)
    (t : Duration) (X Y : Start N) (w : Direction N → Noise) (s : Time) :
    (flatten N L).symm
      (Contrib.BHYP.periodicProject (Direction N) L (fun p =>
        Contrib.BHYP.bridgePoint (Direction N) (flatRates σ) t (flatStart X) (flatStart Y)
          w s p)) = projectedPath N L (mixedPaths N t (colorCoefficients σ) X Y w) s := by
  funext i c
  exact congrArg (fun r : ℝ => (r : AddCircle L.val))
    (mixed_bridgePoint σ t X Y w s i c)

theorem bridgeNoiseLaw_eq (N : ℕ) :
    Contrib.BHYP.bridgeNoiseLaw (Direction N) = independentNoise N := rfl

theorem clampTime_eq (u : ℝ) : Fix2.OP.clampTime u = Thermal.clampTime u := by
  apply Subtype.ext
  simp [Fix2.OP.clampTime, Thermal.clampTime, min_max_distrib_left]

theorem unitTimeLaw_finite : IsFiniteMeasure unitTimeLaw := by
  unfold unitTimeLaw Challenge.V2.Stiffness.Operators.realLebesgue
  rw [OrthonormalBasis.addHaar_eq_volume]
  infer_instance

theorem unitTimeLaw_univ : unitTimeLaw univ = 1 := by
  rw [unitTimeLaw, Measure.restrict_apply_univ]
  simp only [Challenge.V2.Stiffness.Operators.realLebesgue, OrthonormalBasis.addHaar_eq_volume,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

theorem pathPotential_integrable {N : ℕ} {L : Length}
    (V : Defs.Paths.Configuration N L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (x : ConfigurationPath N L) :
    Integrable (fun u => V (x (Thermal.clampTime u))) unitTimeLaw := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : BorelSpace (Torus L) := inferInstance
  let := unitTimeLaw_finite
  have hc : Continuous Thermal.clampTime := by
    unfold Thermal.clampTime
    fun_prop
  exact Integrable.of_bound
    (hV.comp (x.continuous.comp hc).measurable).aestronglyMeasurable M
    (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hM _)

theorem flat_path_integral {N C : ℕ} {L : Length}
    (B : ColorGeometry (Torus L) N C) (σ : Assignment N C)
    (V : Defs.Paths.Configuration N L → ℝ) (hV : Measurable V)
    (M : ℝ) (hM : ∀ x, |V x| ≤ M) (x : ConfigurationPath N L) :
    (∫ s, flatPotential B σ V (flatten N L (x s)) ∂Fix2.OP.timeLaw) =
      sectorGap B σ + pathPotential V x := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  let : BorelSpace (Torus L) := inferInstance
  let := unitTimeLaw_finite
  have hc : Measurable Fix2.OP.clampTime := by unfold Fix2.OP.clampTime; fun_prop
  rw [Fix2.OP.timeLaw, integral_map hc.aemeasurable]
  · simp only [flatPotential, Homeomorph.symm_apply_apply, clampTime_eq]
    change (∫ u, sectorGap B σ + V (x (Thermal.clampTime u)) ∂unitTimeLaw) = _
    rw [integral_add (integrable_const _) (pathPotential_integrable V hV M hM x)]
    simp only [integral_const, measureReal_def, unitTimeLaw_univ, ENNReal.toReal_one,
      one_smul, pathPotential]
  · exact (measurable_const.add (hV.comp x.continuous.measurable)).aestronglyMeasurable

end SFLean.Full.W.WSFK
