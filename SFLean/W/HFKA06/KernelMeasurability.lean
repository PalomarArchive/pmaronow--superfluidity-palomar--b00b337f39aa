module

public import SFLean.W.HFKA.PeriodicMass
public import Mathlib

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA06

open Operators Contrib.BHYP HFKA

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

omit [Fintype ι] [DecidableEq ι] in
theorem measurable_periodicRepresentative : Measurable (periodicRepresentative ι L) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun x : AddCircle L.val =>
      (AddCircle.equivIco (hp := ⟨L.property⟩) L.val 0 x).val) := by
    apply measurable_of_continuousOn_compl_singleton (0 : AddCircle L.val)
    intro x hx
    exact (continuousAt_subtype_val.comp
      (AddCircle.continuousAt_equivIco L.val 0 (by simpa using hx))).continuousWithinAt
  exact h.comp (measurable_pi_apply i)

theorem measurable_periodicBridgePath_joint (κ : ι → ℝ) (t : Defs.Paths.Duration) :
    Measurable (fun z : (Euclidean ι × Euclidean ι) × (ι → Defs.Paths.Noise) =>
      periodicBridgePath ι L κ t z.1.1 z.1.2 z.2) := by
  let F (z : (Euclidean ι × Euclidean ι) × (ι → C(Defs.Paths.Time, ℝ))) :
      C(Defs.Paths.Time, Periodic ι L) :=
    ⟨fun s => periodicProject ι L (fun i => z.1.1 i + s.val*(z.1.2 i-z.1.1 i) +
      Real.sqrt (2*κ i*t.val)*z.2 i s), by unfold periodicProject; fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z :
      ((Euclidean ι × Euclidean ι) × (ι → C(Defs.Paths.Time, ℝ))) × Defs.Paths.Time =>
      fun i => ((z.1.1.1 i + z.2.val*(z.1.1.2 i-z.1.1.1 i) +
        Real.sqrt (2*κ i*t.val)*z.1.2 i z.2 : ℝ) : AddCircle L.val))
    fun_prop
  exact hF.measurable.comp (measurable_fst.prodMk (Measurable.of_eval fun i =>
    Defs.Paths.measurable_bridge.comp ((measurable_pi_apply i).comp measurable_snd)))

theorem measurable_zeroBridgeExpectation (κ : ι → ℝ) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : Defs.Paths.Duration) :
    Measurable (fun z : Euclidean ι × Euclidean ι =>
      ∫ noise, pathWeight G (fun _ => 0) t
        (periodicBridgePath ι L κ t z.1 z.2 noise) ∂bridgeNoiseLaw ι) := by
  let : IsProbabilityMeasure (bridgeNoiseLaw ι) := by
    unfold bridgeNoiseLaw Defs.Paths.noiseLaw
    infer_instance
  have h := (measurable_pathWeight G hG (fun _ => 0) measurable_const 0
    (by intro _; simp) t).comp (measurable_periodicBridgePath_joint ι L κ t)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_periodicMass_zero (κ : ι → ℝ) (G : Set (Periodic ι L))
    (hG : IsOpen G) (t : Defs.Paths.Duration) :
    Measurable (fun z : Periodic ι L × Periodic ι L =>
      periodicMass ι L κ G (fun _ => 0) t z.1 z.2) := by
  have hg : Measurable (fun z : Euclidean ι × Euclidean ι => gaussianDensity ι κ t z.1 z.2) := by
    apply Continuous.measurable
    unfold gaussianDensity
    fun_prop
  have hrep := measurable_periodicRepresentative ι L
  unfold periodicMass
  apply Measurable.tsum
  intro k
  have hlift : Measurable (fun z : Periodic ι L × Periodic ι L =>
      (WithLp.toLp 2 (periodicRepresentative ι L z.1),
        WithLp.toLp 2 (fun i => periodicRepresentative ι L z.2 i + L.val*(k i : ℝ)))) := by
    apply Measurable.prodMk
    · exact (WithLp.measurable_toLp 2 (ι → ℝ)).comp (hrep.comp measurable_fst)
    · apply (WithLp.measurable_toLp 2 (ι → ℝ)).comp
      exact Measurable.of_eval fun i =>
        (((measurable_pi_apply i).comp hrep).comp measurable_snd).add_const _
  exact ((hg.mul (measurable_zeroBridgeExpectation ι L κ G hG t)).comp hlift).ennreal_ofReal

theorem periodicKernel_zero_eq (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Defs.Paths.Duration) (x y : Periodic ι L) :
    periodicKernel ι L κ G (fun _ => 0) t x y =
      ((periodicMass ι L κ G (fun _ => 0) t x y).toReal : ℝ) := by
  unfold periodicKernel
  rw [ite_eq_right (PeriodicMassFinitenessStatement_holds ι L κ hκ G hG
    (fun _ => 0) measurable_const 0 le_rfl (by intro _; simp) t x y)]

theorem measurable_periodicKernel_zero (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) (hG : IsOpen G) (t : Defs.Paths.Duration) :
    Measurable (fun z : Periodic ι L × Periodic ι L =>
      periodicKernel ι L κ G (fun _ => 0) t z.1 z.2) := by
  simp_rw [periodicKernel_zero_eq ι L κ hκ G hG t]
  exact Complex.measurable_ofReal.comp (measurable_periodicMass_zero ι L κ G hG t).ennreal_toReal

end SFLean.Full.W.HFKA06
