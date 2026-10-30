module

public import SFLean.W.CMM06.TorusSpectrum
public import SFLean.W.DEDUP202.QuotientHeat

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.CMM06.Torus
open SFLean.Full.Contrib.CMM
open SFLean.Full.W.DEDUP202 (cellEquiv_project project_preserving torus_kernel_represents)
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths

def originalKernel (a : Application) (L : Length) (t : ℝ) (X Y : Start a.q.N) : ℝ :=
  (SFLean.Full.Thermal.Slab.symmetricKernel (torusJob a L).q.geometry
    a.q.N (SFLean.Full.Thermal.Slab.radius (torusJob a L).q) t X Y).toReal

theorem originalKernel_project (a : Application) (L : Length) (t : ℝ) (ht : 0 < t) (X Y : Start a.q.N) :
    (originalKernel a L t X Y : ℂ) = SFLean.Full.Fix2.OP.torusKernel a.q.N
      L
      (SFLean.Full.Thermal.Slab.radius (torusJob a L).q) t
      (projectConfiguration a.q.N L X)
      (projectConfiguration a.q.N L Y) := by
  unfold originalKernel
  change ((SFLean.Full.Thermal.Slab.symmetricKernel
    (.torus L) a.q.N _ t X Y).toReal : ℂ) = _
  rw [F2SAN006.symmetric_torus_project]
  have hd : SFLean.Full.Thermal.Slab.duration t = ⟨t, ht⟩ := by
    apply Subtype.ext
    simp [SFLean.Full.Thermal.Slab.duration, ht]
  rw [hd]
  simp only [SFLean.Full.Fix2.OP.torusKernel, dif_pos ht]

theorem originalLaw_finite (a : Application) (L : Length) : IsFiniteMeasure (torusJob a L).law := by
  letI : IsFiniteMeasure (startLaw a.q.N L) :=
    ⟨PATH024.startLaw_finite _ _⟩
  change IsFiniteMeasure ((startLaw a.q.N L).restrict _)
  exact isFiniteMeasure_of_le (startLaw a.q.N L)
    Measure.restrict_le_self

theorem originalKernel_measurable (a : Application) (L : Length) (t : ℝ) :
    Measurable (fun z : Start a.q.N × Start a.q.N => (originalKernel a L t z.1 z.2 : ℂ)) := by
  exact Complex.measurable_ofReal.comp
    (F2SAN006.measurable_symmetricKernel
      (.torus L) a.q.N
      (SFLean.Full.Thermal.Slab.radius (torusJob a L).q) t
      isOpen_univ).ennreal_toReal

theorem originalKernel_bounded (a : Application) (L : Length) (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : Start a.q.N × Start a.q.N,
      ‖(originalKernel a L t z.1 z.2 : ℂ)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := F2OP007.torusKernel_uniform_bound a.q.N
    L t ht
  refine ⟨C, hC, fun z => ?_⟩
  rw [originalKernel_project a L t ht]
  exact hb _ _ _

theorem originalHeatLinked (a : Application) (L : Length) (ha : (torusJob a L).Valid) :
    OriginalHeatLinked (torusJob a L) (originalHamiltonian a L ha) := by
  refine ⟨originalHamiltonian_regular a L ha, fun t ht => ?_⟩
  letI := originalLaw_finite a L
  let μ := startLaw a.q.N L
  let ν := SFLean.Full.Operators.torusLaw a.q.N L
  let A : Set (Start a.q.N) := originalAllowed (torusJob a L).geometry
  let p := projectConfiguration a.q.N L
  let Q := SFLean.Full.Operators.heatOperator
    (SFLean.Full.Operators.torusFormDomain a.q.N L
      (SFLean.Full.Thermal.Slab.radius (torusJob a L).q))
    SFLean.Full.Operators.kinetic SFLean.Full.Operators.kineticPair t
  let k := SFLean.Full.Fix2.OP.torusKernel a.q.N L
    (SFLean.Full.Thermal.Slab.radius (torusJob a L).q) t
  let T := (originalInclusion (torusJob a L)).toContinuousLinearMap.comp
    ((heat (originalHamiltonian a L ha) t).comp (originalInclusion (torusJob a L)).toContinuousLinearMap.adjoint)
  have hA : MeasurableSet A := (AMM17.geometry_colorBounds _ ha).2.2.2.2.1
  obtain ⟨C, _, hb⟩ := originalKernel_bounded a L t ht
  have hm := originalKernel_measurable a L t
  change RealKernelRepresents (μ.restrict A) T (originalKernel a L t)
  letI : IsFiniteMeasure (μ.restrict A) := originalLaw_finite a L
  refine ⟨MemLp.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall hb), fun f => ?_⟩
  let F := labelledEmbedding a L ha f
  have hq : ∀ᵐ Z ∂ν, Integrable (fun Y => k Z Y * F Y) ν ∧
      Q F Z = ∫ Y, k Z Y * F Y ∂ν := by
    simpa only [k, Q, ν, SFLean.Full.Fix2.OP.torusKernel, dif_pos ht] using
      (torus_kernel_represents a.q.N ha.2.1.2.1 L
        (SFLean.Full.Thermal.Slab.radius (torusJob a L).q)
        (radius_pos (torusJob a L) ha) (application_allowed_nonempty a L ha) t ht).2 F
  have hF : (fun Y => F (p Y)) =ᵐ[μ] A.indicator f :=
    (cellEquiv_project _ _ _).trans
      (SFLean.Full.Challenge.V2.L2Correspondence.zeroExtension_coe μ A hA f)
  have hT : (fun X => Q F (p X)) =ᵐ[(torusJob a L).law] T f := by
    rw [← labelledEmbedding_heat a L ha t ht f]
    exact labelledEmbedding_project a L ha _
  have hi := SFLean.Full.Contrib.CC01.HalfTrace.bounded_kernel_section_integrable
    (fun z => (originalKernel a L t z.1 z.2 : ℂ)) hm C hb f
  have hq' : ∀ᵐ X ∂(torusJob a L).law, Integrable (fun Y => k (p X) Y * F Y) ν ∧
      Q F (p X) = ∫ Y, k (p X) Y * F Y ∂ν :=
    ae_restrict_of_ae ((project_preserving _ _).quasiMeasurePreserving.ae hq)
  filter_upwards [hq', hT]
    with X hqX hTX
  refine ⟨hi X, ?_⟩
  change T f X = ∫ Y, (originalKernel a L t X Y : ℂ) * f Y ∂(torusJob a L).law
  calc
    T f X = Q F (p X) := hTX.symm
    _ = ∫ Y, k (p X) Y * F Y ∂ν := hqX.2
    _ = ∫ Y, k (p X) (p Y) * F (p Y) ∂μ := by
      have hp := project_preserving a.q.N L
      have hm' : AEStronglyMeasurable (fun Y => k (p X) Y * F Y) (μ.map p) := by
        rw [hp.map_eq]
        exact hqX.1.aestronglyMeasurable
      have he := integral_map hp.measurable.aemeasurable hm'
      rw [hp.map_eq] at he
      exact he
    _ = ∫ Y, (originalKernel a L t X Y : ℂ) * A.indicator f Y ∂μ := by
      apply integral_congr_ae
      filter_upwards [hF] with Y hY
      rw [hY, originalKernel_project a L t ht X Y]
    _ = ∫ Y, (originalKernel a L t X Y : ℂ) * f Y ∂(torusJob a L).law := by
      change (∫ Y, (originalKernel a L t X Y : ℂ) * A.indicator f Y ∂μ) =
        ∫ Y, (originalKernel a L t X Y : ℂ) * f Y ∂μ.restrict A
      rw [← integral_indicator hA]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun Y => by
        by_cases hY : Y ∈ A <;> simp [hY]

end SFLean.Full.W.CMM06.Torus
