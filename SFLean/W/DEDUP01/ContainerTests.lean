module

public import SFLean.W.DEDUP01.ContainerGeometry
public import SFLean.W.THW001.Measures

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP01
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.THW007

theorem container_test_smooth {U : Set Point} {r : ℝ} {j : ℕ}
    (f : SFLean.Full.Operators.Fix.Reuse.OPW012.testFunctions j (ambientRegion U) r) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun X => f.val (configAmbient j X)) :=
  f.property.1.comp (configAmbient j).contDiff

theorem container_test_compact {U : Set Point} {r : ℝ} {j : ℕ}
    (f : SFLean.Full.Operators.Fix.Reuse.OPW012.testFunctions j (ambientRegion U) r) :
    HasCompactSupport (fun X => f.val (configAmbient j X)) :=
  f.property.2.1.comp_homeomorph (configAmbient j).toHomeomorph

theorem container_test_memLp {U : Set Point} {r : ℝ} {j : ℕ}
    (f : SFLean.Full.Operators.Fix.Reuse.OPW012.testFunctions j (ambientRegion U) r) :
    MemLp (fun X => f.val (configAmbient j X)) 2 (configLaw (.container U) j) := by
  let := SFLean.Full.W.THW018.containerLaw_locallyFinite U j
  exact (container_test_smooth f).continuous.memLp_of_hasCompactSupport (container_test_compact f)

theorem container_test_derivative_memLp {U : Set Point} {r : ℝ} {j : ℕ}
    (f : SFLean.Full.Operators.Fix.Reuse.OPW012.testFunctions j (ambientRegion U) r)
    (p : Direction j) :
    MemLp (derivative j (fun X => f.val (configAmbient j X)) p) 2
      (configLaw (.container U) j) :=
  SFLean.Full.W.THW018.compact_smooth_derivative_memLp U j
    (container_test_smooth f) (container_test_compact f) p

def containerTestJet (U : Set Point) (r : ℝ) (j : ℕ) :
    SFLean.Full.Operators.Fix.Reuse.OPW012.testFunctions j (ambientRegion U) r →ₗ[ℂ]
      Jet (.container U) j where
  toFun f := ((container_test_memLp f).toLp _,
    fun p => (container_test_derivative_memLp f p).toLp _)
  map_add' f g := by
    apply Prod.ext
    · exact MemLp.toLp_add (container_test_memLp f) (container_test_memLp g)
    · funext p
      change (container_test_derivative_memLp (f + g) p).toLp _ =
        (container_test_derivative_memLp f p).toLp _ +
        (container_test_derivative_memLp g p).toLp _
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun
        (derivative_add ((container_test_smooth f).differentiable (by simp))
          ((container_test_smooth g).differentiable (by simp)) p)))
  map_smul' c f := by
    apply Prod.ext
    · exact MemLp.toLp_const_smul c (container_test_memLp f)
    · funext p
      change (container_test_derivative_memLp (c • f) p).toLp _ =
        c • (container_test_derivative_memLp f p).toLp _
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr _ _ (Eventually.of_forall (congrFun
        (derivative_smul ((container_test_smooth f).differentiable (by simp)) c p)))

theorem containerTestJet_mem {U : Set Point} {r : ℝ} {j : ℕ}
    (f : SFLean.Full.Operators.Fix.Reuse.OPW012.testFunctions j (ambientRegion U) r) :
    containerTestJet U r j f ∈ smoothCore (.container U) r j univ true := by
  refine ⟨fun X => f.val (configAmbient j X), container_test_smooth f, trivial,
    container_test_compact f, ?_, ?_, container_test_memLp f,
    container_test_derivative_memLp f, rfl⟩
  · intro X hX
    apply (configAmbient_allowed U r j X).mp
    exact f.property.2.2.1
      (tsupport_comp_subset_preimage f.val (configAmbient j).continuous hX)
  · intro _ π X
    exact f.property.2.2.2 π (configAmbient j X)

theorem containerTestJet_scalar_injective (U : Set Point) (r : ℝ) (j : ℕ) :
    Function.Injective (fun f => (containerTestJet U r j f).1) := by
  let : (configLaw (.container U) j).IsAddHaarMeasure :=
    SFLean.Full.W.THW001.ambientLaw_haar j
  intro f g h
  have he : (fun X => f.val (configAmbient j X)) = (fun X => g.val (configAmbient j X)) :=
    Measure.eq_of_ae_eq
      ((MemLp.toLp_eq_toLp_iff (container_test_memLp f) (container_test_memLp g)).mp h)
      (container_test_smooth f).continuous (container_test_smooth g).continuous
  apply Subtype.ext
  funext Z
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    congrFun he ((configAmbient j).symm Z)

end SFLean.Full.W.DEDUP01
