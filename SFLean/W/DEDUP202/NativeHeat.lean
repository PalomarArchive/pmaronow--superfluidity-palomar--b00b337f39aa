module

public import SFLean.W.DEDUP202.NativeSpectrum
public import SFLean.W.DEDUP202.QuotientHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.DEDUP202
open SFLean.Full.Contrib.AMM
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

def originalKernel (a : Application) (t : ℝ) (X Y : Start a.q.N) : ℝ :=
  (SFLean.Full.Thermal.Slab.symmetricKernel (SFLean.Full.Contrib.SUPT.native a.q).geometry
    a.q.N (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)) t X Y).toReal

theorem originalKernel_project (a : Application) (t : ℝ) (ht : 0 < t) (X Y : Start a.q.N) :
    (originalKernel a t X Y : ℂ) = SFLean.Full.Fix2.OP.torusKernel a.q.N
      (SFLean.Full.Contrib.SUPT.length a.q)
      (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)) t
      (projectConfiguration a.q.N (SFLean.Full.Contrib.SUPT.length a.q) X)
      (projectConfiguration a.q.N (SFLean.Full.Contrib.SUPT.length a.q) Y) := by
  unfold originalKernel
  change ((SFLean.Full.Thermal.Slab.symmetricKernel
    (.torus (SFLean.Full.Contrib.SUPT.length a.q)) a.q.N _ t X Y).toReal : ℂ) = _
  rw [F2SAN006.symmetric_torus_project]
  have hd : SFLean.Full.Thermal.Slab.duration t = ⟨t, ht⟩ := by
    apply Subtype.ext
    simp [SFLean.Full.Thermal.Slab.duration, ht]
  rw [hd]
  simp only [SFLean.Full.Fix2.OP.torusKernel, dif_pos ht]

theorem originalLaw_finite (a : Application) : IsFiniteMeasure a.pathJob.law := by
  letI : IsFiniteMeasure (startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q)) :=
    ⟨PATH024.startLaw_finite _ _⟩
  change IsFiniteMeasure ((startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q)).restrict _)
  exact isFiniteMeasure_of_le (startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q))
    Measure.restrict_le_self

theorem originalKernel_measurable (a : Application) (t : ℝ) :
    Measurable (fun z : Start a.q.N × Start a.q.N => (originalKernel a t z.1 z.2 : ℂ)) := by
  exact Complex.measurable_ofReal.comp
    (F2SAN006.measurable_symmetricKernel
      (.torus (SFLean.Full.Contrib.SUPT.length a.q)) a.q.N
      (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)) t
      isOpen_univ).ennreal_toReal

theorem originalKernel_bounded (a : Application) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Start a.q.N × Start a.q.N,
      ‖(originalKernel a t z.1 z.2 : ℂ)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := F2OP007.torusKernel_uniform_bound a.q.N
    (SFLean.Full.Contrib.SUPT.length a.q) t ht
  refine ⟨C, hC, fun z => ?_⟩
  rw [originalKernel_project a t ht]
  exact hb _ _ _

theorem originalHeatLinked (a : Application) (ha : a.Valid) :
    OriginalHeatLinked a (originalHamiltonian a ha) := by
  refine ⟨originalHamiltonian_regular a ha, fun t ht => ?_⟩
  letI := originalLaw_finite a
  let μ := startLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
  let ν := SFLean.Full.Operators.torusLaw a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
  let A : Set (Start a.q.N) := originalAllowed a.pathJob.geometry
  let p := projectConfiguration a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
  let Q := SFLean.Full.Operators.heatOperator
    (SFLean.Full.Operators.torusFormDomain a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
      (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)))
    SFLean.Full.Operators.kinetic SFLean.Full.Operators.kineticPair t
  let k := SFLean.Full.Fix2.OP.torusKernel a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
    (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q)) t
  let T := (originalInclusion a).toContinuousLinearMap.comp
    ((heat (originalHamiltonian a ha) t).comp (originalInclusion a).toContinuousLinearMap.adjoint)
  have hA : MeasurableSet A := (AMM17.geometry_colorBounds _ ha.2.2).2.2.2.2.1
  obtain ⟨C, _, hb⟩ := originalKernel_bounded a t ht
  have hm := originalKernel_measurable a t
  change RealKernelRepresents (μ.restrict A) T (originalKernel a t)
  letI : IsFiniteMeasure (μ.restrict A) := originalLaw_finite a
  refine ⟨MemLp.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall hb), fun f => ?_⟩
  let F := labelledEmbedding a ha f
  have hq : ∀ᵐ Z ∂ν, Integrable (fun Y => k Z Y * F Y) ν ∧
      Q F Z = ∫ Y, k Z Y * F Y ∂ν := by
    simpa only [k, Q, ν, SFLean.Full.Fix2.OP.torusKernel, dif_pos ht] using
      (torus_kernel_represents a.q.N ha.2.1.2.1 (SFLean.Full.Contrib.SUPT.length a.q)
        (SFLean.Full.Thermal.Slab.radius (SFLean.Full.Contrib.SUPT.native a.q))
        (application_radius_pos a ha) (application_allowed_nonempty a ha) t ht).2 F
  have hF : (fun Y => F (p Y)) =ᵐ[μ] A.indicator f :=
    (cellEquiv_project _ _ _).trans
      (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_coe μ A hA f)
  have hT : (fun X => Q F (p X)) =ᵐ[a.pathJob.law] T f := by
    rw [← labelledEmbedding_heat a ha t ht f]
    exact labelledEmbedding_project a ha _
  have hi := SFLean.Full.Contrib.CC01.HalfTrace.bounded_kernel_section_integrable
    (fun z => (originalKernel a t z.1 z.2 : ℂ)) hm C hb f
  have hq' : ∀ᵐ X ∂a.pathJob.law, Integrable (fun Y => k (p X) Y * F Y) ν ∧
      Q F (p X) = ∫ Y, k (p X) Y * F Y ∂ν :=
    ae_restrict_of_ae ((project_preserving _ _).quasiMeasurePreserving.ae hq)
  filter_upwards [hq', hT]
    with X hqX hTX
  refine ⟨hi X, ?_⟩
  change T f X = ∫ Y, (originalKernel a t X Y : ℂ) * f Y ∂a.pathJob.law
  calc
    T f X = Q F (p X) := hTX.symm
    _ = ∫ Y, k (p X) Y * F Y ∂ν := hqX.2
    _ = ∫ Y, k (p X) (p Y) * F (p Y) ∂μ := by
      have hp := project_preserving a.q.N (SFLean.Full.Contrib.SUPT.length a.q)
      have hm' : AEStronglyMeasurable (fun Y => k (p X) Y * F Y) (μ.map p) := by
        rw [hp.map_eq]
        exact hqX.1.aestronglyMeasurable
      have he := integral_map hp.measurable.aemeasurable hm'
      rw [hp.map_eq] at he
      exact he
    _ = ∫ Y, (originalKernel a t X Y : ℂ) * A.indicator f Y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF] with Y hY
      rw [hY, originalKernel_project a t ht X Y]
    _ = ∫ Y, (originalKernel a t X Y : ℂ) * f Y ∂a.pathJob.law := by
      change (∫ Y, (originalKernel a t X Y : ℂ) * A.indicator f Y ∂μ) =
        ∫ Y, (originalKernel a t X Y : ℂ) * f Y ∂μ.restrict A
      rw [← integral_indicator hA]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun Y => by
        by_cases hY : Y ∈ A <;> simp [hY]

end SFLean.Full.W.DEDUP202
