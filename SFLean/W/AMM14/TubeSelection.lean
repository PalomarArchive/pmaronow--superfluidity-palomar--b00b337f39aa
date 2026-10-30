module

public import SFLean.W.AMM14.Contributing
public import SFLean.W.AMM14.ExitGeometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM14
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

def tubeConstant : ℝ := (1+latticeSum^3)/tubeMass.toReal

theorem tubeConstant_pos : 0 < tubeConstant := by
  have hp := ENNReal.toReal_pos tubeMass_pos.ne' tubeMass_ne_top
  have hS := latticeSum_pos
  exact div_pos (by positivity) hp

theorem tubeConstant_payment :
    ENNReal.ofReal tubeConstant*tubeMass = ENNReal.ofReal (1+latticeSum^3) := by
  have hp := ENNReal.toReal_pos tubeMass_pos.ne' tubeMass_ne_top
  rw [← ENNReal.ofReal_toReal tubeMass_ne_top, ← ENNReal.ofReal_mul tubeConstant_pos.le]
  congr 1
  exact div_mul_cancel₀ _ hp.ne'

theorem tube_comparison (M W K : ℝ≥0∞)
    (hM : M ≤ ENNReal.ofReal (1+latticeSum^3)*W)
    (hK : W*tubeMass ≤ K) : M ≤ ENNReal.ofReal tubeConstant*K := by
  calc
    M ≤ ENNReal.ofReal (1+latticeSum^3)*W := hM
    _ = ENNReal.ofReal tubeConstant*(W*tubeMass) := by
      rw [← tubeConstant_payment]
      ac_rfl
    _ ≤ _ := mul_le_mul_right hK _

theorem TubeSelectionStatement_of_exitDiameter
    (h : SFLean.Full.Contrib.AMM14.ExitDiameterStatement) :
    SFLean.Full.Contrib.AMM.TubeSelectionStatement := by
  intro _ s _ _
  refine ⟨tubeConstant, tubeConstant_pos, ?_⟩
  intro k j hC hj hp
  have ht : 0 < j.q.t := hj.1.2.2.2.2.2.2.1
  have ht1 : j.q.t ≤ 1 := hj.1.2.2.2.2.2.2.2.1
  have hu : 0 < 3*delta j.q := by unfold delta; positivity
  have hu6 : (duration (3*delta j.q)).val ≤ 6 := by
    simp only [duration, if_pos hu]
    unfold delta
    linarith
  have hgeom := hj.1.1
  apply le_trans _ (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)
  cases hg : j.q.geometry with
  | container U =>
    have hsub := container_contributing_tube h s j U hg hp
    have hlower := tube_kernel_lower (duration (3*delta j.q)) hu6 j.y j.z _ hsub
    apply tube_comparison _ (endpointWeight 1 (duration (3*delta j.q))
      (fun _ => j.y) (fun _ => j.z)) _
    · rw [freeBridge, F2SAN009.euclideanBridge_mass]
      have hQ : (1:ℝ≥0∞) ≤ ENNReal.ofReal (1+latticeSum^3) := by
        exact ENNReal.one_le_ofReal.mpr (by linarith [pow_nonneg latticeSum_pos.le 3])
      simpa only [one_mul] using mul_le_mul_left hQ
        (endpointWeight 1 (duration (3*delta j.q)) (fun _ => j.y) (fun _ => j.z))
    · simpa only [auxiliaryKernel, hg, freeBridge] using hlower
  | torus L =>
    have hL : 100 ≤ L.val := by
      rw [hg] at hgeom
      obtain ⟨K, hK, hLK⟩ := hgeom
      rw [hLK]
      exact_mod_cast hK
    obtain ⟨k₀, hk₀, hsub⟩ := torus_contributing_tube h s j L hg hL hp
    let W := endpointWeight 1 (duration (3*delta j.q))
      (fun _ => j.y) (fun _ => j.z+L.val • integerVector k₀)
    apply tube_comparison _ W _
    · have hupper := nearest_winding_mass L hL (duration (3*delta j.q)) hu6
        j.y j.z k₀ hk₀
      have htime : (duration (3*delta j.q)).val = 3*delta j.q := by
        simp only [duration, if_pos hu]
      rw [htime, ← hg] at hupper
      have hQ : ENNReal.ofReal (latticeSum^3) ≤ ENNReal.ofReal (1+latticeSum^3) :=
        ENNReal.ofReal_le_ofReal (by linarith)
      simpa only [hg] using hupper.trans (mul_le_mul_left hQ W)
    · have hlower := tube_kernel_lower (duration (3*delta j.q)) hu6
        j.y (j.z+L.val • integerVector k₀) _ hsub
      rw [hg] at hlower
      apply hlower.trans
      change _ ≤ freeBridge (.torus L) 1 (3*delta j.q)
        (fun _ => j.y) (fun _ => j.z) _
      unfold freeBridge
      let F := fun k : Sector 1 => euclideanBridge 1 (duration (3*delta j.q))
        (fun _ => j.y) (liftedEndpoint 1 L (fun _ => j.z) k)
      exact (ENNReal.le_tsum (f := fun k => F k
        {w | ∀ a : Time, w a 0 ∈ neighborhood (.torus L) j.A j.n})
          (fun _ : Fin 1 => k₀)).trans (Measure.le_sum_apply F _)

theorem TubeSelectionStatement_holds : SFLean.Full.Contrib.AMM.TubeSelectionStatement :=
  TubeSelectionStatement_of_exitDiameter ExitDiameterStatement_holds

end SFLean.Full.W.AMM14
