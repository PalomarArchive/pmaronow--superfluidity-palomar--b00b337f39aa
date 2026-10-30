module

public import SFLean.W.ACAL40.Convolution

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff BigOperators

namespace SFLean.Full.W.ACAL40
open Thermal.Energy Thermal.Spatial

def configurationLaw (j : ℕ) : Measure (Config j) :=
  Measure.pi fun _ => euclideanLaw

theorem configurationLaw_haar (j : ℕ) : (configurationLaw j).IsAddHaarMeasure := by
  dsimp [configurationLaw, euclideanLaw, realLaw]
  infer_instance

theorem configLaw_absolutelyContinuous (g : Geometry) (j : ℕ) :
    configLaw g j ≪ configurationLaw j := by
  let : realLaw.IsAddHaarMeasure := by unfold realLaw; infer_instance
  let : euclideanLaw.IsAddHaarMeasure := by unfold euclideanLaw; infer_instance
  cases g with
  | container U => exact Measure.AbsolutelyContinuous.rfl
  | torus L =>
    have hp : pointLaw (.torus L) =
        euclideanLaw.restrict (univ.pi fun _ : Fin 3 => Ico 0 L.val) :=
      (Measure.restrict_pi_pi (fun _ : Fin 3 => realLaw) _).symm
    change Measure.pi (fun _ : Fin j => pointLaw (.torus L)) ≪ configurationLaw j
    simp_rw [hp]
    rw [← Measure.restrict_pi_pi]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

def mollifierRadius (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem mollifierRadius_pos (n : ℕ) : 0 < mollifierRadius n := by
  unfold mollifierRadius
  positivity

theorem mollifierRadius_tendsto : Tendsto mollifierRadius atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
    tendsto_natCast_atTop_atTop)

def configurationBump (j n : ℕ) : ContDiffBump (0 : Config j) where
  rIn := mollifierRadius n / 2
  rOut := mollifierRadius n
  rIn_pos := half_pos (mollifierRadius_pos n)
  rIn_lt_rOut := half_lt_self (mollifierRadius_pos n)

theorem mollified_periodic {g : Geometry} {j : ℕ} {G : Config j → ℝ}
    (hG : periodicReal g j G) (φ : ContDiffBump (0 : Config j)) :
    periodicReal g j (mollified (configurationLaw j) φ G) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z X
    apply congrArg Complex.ofReal
    change (∫ y, φ.normed (configurationLaw j) y *
      G ((fun i c => X i c + L.val * (z i c : ℝ)) - y) ∂configurationLaw j) = _
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    have he : ((fun i c => X i c + L.val * (z i c : ℝ)) - y) =
        (fun i c => (X - y) i c + L.val * (z i c : ℝ)) := by
      ext i c
      simp only [Pi.sub_apply]
      ring
    dsimp only
    rw [he, Complex.ofReal_injective (hG z (X - y))]
    rfl

end SFLean.Full.W.ACAL40
