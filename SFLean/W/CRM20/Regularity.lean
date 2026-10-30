module

public import SFLean.W.ARM1801.NormalizedRegularity
public import SFLean.W.DEDUP05.ContainerRatio

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.CRM20
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.ARM1801

theorem container_multiplier_lipschitz (U : Set Point) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.container U) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (insertionMultiplier (j := j) (.container U) r w) := by
  have hW : ContDiff ℝ ∞ (fun y => (w.value y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hw.1
  have hc : HasCompactSupport (fun y => (w.value y : ℂ)) :=
    hw.2.1.1.comp_left (g := Complex.ofReal) rfl
  obtain ⟨A, hA⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hW (by simp)
  obtain ⟨B, hB⟩ := SFLean.Full.W.DEDUP05.containerRatio_lipschitz U r w hw j
  have hhead := hA.comp (LipschitzWith.eval (α := fun _ : Fin (j+1) => Point) 0)
  have hratio := Complex.isometry_ofReal.lipschitzWith.comp hB
  let M : ℝ≥0 := ⟨Real.sqrt w.bound, Real.sqrt_nonneg _⟩
  have hD := SFLean.Full.W.ARM1801.bounded_mul_lipschitz (A := M) (B := 2) hhead hratio
      (fun Y => by
        change ‖(w.value (Y 0) : ℂ)‖ ≤ Real.sqrt w.bound
        rw [Complex.norm_real, Real.norm_eq_abs]
        nlinarith [Real.sq_sqrt hw.2.2.2.2.1, Real.sqrt_nonneg w.bound,
          hw.2.2.2.2.2.1 (Y 0), sq_abs (w.value (Y 0))])
      (fun Y => by simpa using SFLean.Full.W.DEDUP05.containerRatio_bound U r w Y)
  refine ⟨M*(1*B)+2*(A*1), ?_⟩
  convert hD using 1
  funext Y
  simp only [insertionMultiplier, SFLean.Full.W.DEDUP05.normalized_container_factor,
    Complex.ofReal_mul, Function.comp_apply]

theorem multiplier_lipschitz {g : Geometry} {r : ℝ} {w : Orbital}
    (hr : 0 < r) (hw : orbitalValid g w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (insertionMultiplier (j := j) g r w) := by
  cases g with
  | torus L =>
    exact SFLean.Full.W.ARM1801.NormalizedMultiplierLipschitzStatement_holds L r w j hr hw
  | container U => exact container_multiplier_lipschitz U r w hw j

theorem orbital_support_finite {g : Geometry} {w : Orbital} (hw : orbitalValid g w) :
    pointLaw g (tsupport w.value) ≠ ⊤ := by
  cases g with
  | torus L =>
    let := SFLean.Full.W.ARM18.torusPointFinite L
    exact measure_ne_top _ _
  | container U =>
    have : IsLocallyFiniteMeasure (pointLaw (.container U)) := by
      unfold pointLaw euclideanLaw realLaw
      infer_instance
    exact hw.2.1.1.measure_lt_top.ne

end SFLean.Full.W.CRM20
