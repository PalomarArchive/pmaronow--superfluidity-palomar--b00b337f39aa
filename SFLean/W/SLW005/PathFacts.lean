module

public import SFLean.Full.Slabs.AreaRefinements
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.W.PATH007.AreaBorel
public import SFLean.W.PATH013.Winding
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH024.Geometry
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW005
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] rawSlab euclideanBridge torusBridge

theorem piece_measurable : PieceMeasurableStatement := by
  constructor
  · intro N L a _
    exact SFLean.Full.W.PATH013.measurable_winding
      lift_exists lift_displacement_unique N L
  · intro N L a Ω x₀ _
    change Measurable (area N x₀)
    unfold area
    apply Finset.measurable_sum
    intro i _
    apply (SFLean.Full.W.PATH007.AreaBorelStatement_holds x₀).1.comp
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ContainerSample N × Time => p.1.2 p.2 i)
    fun_prop

theorem cut_finite_torus (N : ℕ) (L : Length) (a : ℝ) :
    IsFiniteMeasure (cutMeasure (torusGas N L a)) := by
  haveI : IsFiniteMeasure (startLaw N L) :=
    ⟨SFLean.Full.W.PATH024.startLaw_finite N L⟩
  change IsFiniteMeasure (((startLaw N L).map (projectConfiguration N L)).restrict _)
  infer_instance

theorem cut_finite_container (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3)
    (hΩ : Bornology.IsBounded Ω) :
    IsFiniteMeasure (cutMeasure (containerGas N L a Ω x₀)) := by
  haveI : IsFiniteMeasureOnCompacts (configurationLebesgue N) := by
    unfold configurationLebesgue euclideanLebesgue
    infer_instance
  have hU : Bornology.IsBounded (dilatedContainer Ω L) := hΩ.smul₀ L.val
  have hconf : Bornology.IsBounded (containerAllowed N L a Ω) :=
    (Bornology.IsBounded.pi (fun _ : Fin N => hU)).subset
      (fun _ h => by simpa only [Set.mem_pi, Set.mem_univ, forall_const] using h.1)
  constructor
  change ((configurationLebesgue N).restrict (containerAllowed N L a Ω)) univ < ⊤
  rw [Measure.restrict_apply_univ]
  exact hconf.measure_lt_top

theorem raw_measurable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (s : Duration)
    (hb : Measurable (fun c : Config N X × Config N X => G.bridge s c.1 c.2))
    (hs : MeasurableSet G.survival) : Measurable (rawSlab G s) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [rawSlab, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hE]
  apply Measurable.const_mul
  apply Measurable.tsum
  intro π
  have hi : Measurable (fun x : SlabPath N X => ((⟨π, π.bijective⟩ : PermCode N), x)) :=
    measurable_const.prodMk measurable_id
  simp only [Measure.map_apply hi hE, Measure.restrict_apply (hi hE)]
  have hr : Measurable (fun c : Config N X × Config N X =>
      (c.1, fun i => c.2 (π i))) :=
    measurable_fst.prodMk (Measurable.of_eval fun i =>
      (measurable_pi_apply (π i)).comp measurable_snd)
  exact (Measure.measurable_coe ((hi hE).inter hs)).comp (hb.comp hr)

theorem physical_raw_measurable : Physical fun _ _ _ _ G =>
    ∀ s : Duration, Measurable (rawSlab G s) := by
  constructor
  · intro N L a _ s
    apply raw_measurable
    · change Measurable (fun c : Configuration N L × Configuration N L =>
        torusBridge N L s (representative N L c.1) (representative N L c.2))
      exact (SFLean.Full.W.PATH024.measurable_torusBridge
        SFLean.Full.W.PATH024.measurable_euclideanBridge N L s).comp
        ((SFLean.Full.W.PATH024.measurable_representative N L).prodMap
          (SFLean.Full.W.PATH024.measurable_representative N L))
    · exact (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet
  · intro N L a Ω x₀ h s
    exact raw_measurable _ s (SFLean.Full.W.PATH013.measurable_euclideanBridge N s)
      (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω h.2.2.1).2.measurableSet

end SFLean.Full.W.SLW005
