module

public import SFLean.Full.Contrib.RESID2.ContainerDifferential
public import SFLean.W.RESID226.Regularity
public import SFLean.W.RESID226.WeakInsertion
public import SFLean.W.RESID226.GradientUnique

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.RESID226
open SFLean.Full.Thermal.Energy

theorem normalized_multiplier_bound {g : Geometry} {r : ℝ} {w : Orbital} {j : ℕ}
    (hw : orbitalValid g w) (Y : Config (j+1)) :
    ‖SFLean.Full.Contrib.DEDUP06.multiplier g r w Y‖ ≤ 2 * Real.sqrt w.bound := by
  have hsq := THW036.normalizedOrbital_sq_le g r w (Fin.tail Y) (Y 0)
  have hwq := hw.2.2.2.2.2.1 (Y 0)
  have hnorm : ‖SFLean.Full.Contrib.DEDUP06.multiplier g r w Y‖ ^ 2 =
      normalizedOrbital g r w (Fin.tail Y) (Y 0) ^ 2 := by
    simp [SFLean.Full.Contrib.DEDUP06.multiplier, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  nlinarith [Real.sq_sqrt hw.2.2.2.2.1, Real.sqrt_nonneg w.bound,
    norm_nonneg (SFLean.Full.Contrib.DEDUP06.multiplier g r w Y)]

theorem normalized_multiplier_zero_off_support {U : Set Point} {j : ℕ}
    (r : ℝ) (w : Orbital) (Y : Config (j+1)) (hY : Y 0 ∉ tsupport w.value) :
    SFLean.Full.Contrib.DEDUP06.multiplier (.container U) r w Y = 0 := by
  simp only [SFLean.Full.Contrib.DEDUP06.multiplier, normalizedOrbital,
    raw_eq_zero_off_support U r w (Fin.tail Y) hY, zero_div, Complex.ofReal_zero]

theorem ContainerInsertionProductRuleStatement_holds :
    SFLean.Full.Contrib.RESID2.ContainerInsertionProductRuleStatement := by
  intro U _hU r w j u v hr hw hu hv hrel
  let : euclideanLaw.IsAddHaarMeasure := by unfold euclideanLaw realLaw; infer_instance
  let a : Config (j+1) → ℂ := SFLean.Full.Contrib.DEDUP06.multiplier (.container U) r w
  obtain ⟨K, hK⟩ := normalized_multiplier_lipschitz hr U w hw j
  have ha : LipschitzWith K a := hK
  let S := tsupport w.value
  have hS : IsCompact S := hw.2.1.1
  have hSf : pointLaw (.container U) S ≠ ⊤ := hS.measure_ne_top (μ := euclideanLaw)
  have hz : ∀ Y, Y 0 ∉ S → a Y = 0 := normalized_multiplier_zero_off_support r w
  have hdz := derivative_zero_off_head hS.isClosed hz
  have hbound : ∃ B : ℝ≥0, ∀ Y, ‖a Y‖ ≤ B :=
    ⟨⟨2 * Real.sqrt w.bound, by positivity⟩, normalized_multiplier_bound hw⟩
  have hatop : MemLp a ∞ (configLaw (.container U) (j+1)) :=
    memLp_top_of_bound ha.continuous.aestronglyMeasurable (2 * Real.sqrt w.bound)
      (Eventually.of_forall (normalized_multiplier_bound hw))
  let I := insertionJetMap S hS.measurableSet hSf a hatop (derivative (j+1) a)
    (derivative_mem_top ha) u
  change v.1 =ᵐ[configLaw (.container U) (j+1)]
    (fun Y => u.1 (Fin.tail Y) * a Y) at hrel
  have hs : v.1 =ᵐ[configLaw (.container U) (j+1)] I.1 :=
    hrel.trans (insertionJetMap_scalar hS.measurableSet hSf hatop
      (derivative_mem_top ha) hz u).symm
  have heq : v.2 = I.2 := container_gradient_unique hv hs
    (insertionJetMap_domain_ibp hS ha hbound hz hatop hSf hu)
  have hn := ae_all_iff.mpr (fun c : Fin 3 => insertionJetMap_zero
    hS.measurableSet hSf hatop (derivative_mem_top ha) hdz u c)
  have ho := ae_all_iff.mpr (fun q : Direction j => insertionJetMap_succ
    hS.measurableSet hSf hatop (derivative_mem_top ha) hz hdz u q)
  filter_upwards [hn, ho] with Y hnew hold
  rw [heq]
  exact ⟨hnew, fun q => by simpa only [mul_comm] using hold q⟩

end SFLean.Full.W.RESID226
