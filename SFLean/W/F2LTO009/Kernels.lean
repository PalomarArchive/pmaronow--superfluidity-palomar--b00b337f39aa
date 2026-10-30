module

public import SFLean.W.F2LTO009.Gluing
public import SFLean.W.PATH013.Winding
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped Topology Classical

namespace SFLean.Full.W.F2LTO009
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem continuous_containerParticlePath (N : ℕ) (i : Fin N) :
    Continuous (fun x : ContainerPath N => containerParticlePath N x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ContainerPath N × Time => z.1 z.2 i)
  fun_prop

theorem measurable_normalizedHalfBridge (p : SlabParams) :
    Measurable (fun z : R3 × R3 => normalizedHalfBridge p z.1 z.2) := by
  have he : Measurable (fun z : R3 × R3 =>
      ((fun _ : Fin 1 => z.1), (fun _ : Fin 1 => z.2))) := by fun_prop
  exact (Measure.measurable_map _ (continuous_containerParticlePath 1 0).measurable).comp
    ((PATH013.measurable_normalizedEuclideanBridge 1 p.t).comp he)

theorem probability_normalizedHalfBridge (p : SlabParams) (x y : R3) :
    IsProbabilityMeasure (normalizedHalfBridge p x y) := by
  have : IsProbabilityMeasure (normalizedEuclideanBridge 1 p.t (fun _ => x) (fun _ => y)) := by
    unfold normalizedEuclideanBridge independentNoise noiseLaw
    infer_instance
  unfold normalizedHalfBridge
  infer_instance

theorem measurable_nearestLift (p : SlabParams) (center : R3) :
    Measurable (nearestLift p center) := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  unfold nearestLift
  apply measurable_const.add
  apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
  apply Measurable.of_eval
  intro c
  exact measurable_subtype_coe.comp
    ((AddCircle.measurableEquivIco (side p).val (-((side p).val/2))).measurable.comp
      ((measurable_pi_apply c).sub measurable_const))

theorem measurable_halfBridge_product {α : Type*} [MeasurableSpace α]
    (p : SlabParams) (x u y : α → R3)
    (hx : Measurable x) (hu : Measurable u) (hy : Measurable y) :
    Measurable (fun a => (normalizedHalfBridge p (x a) (u a)).prod
      (normalizedHalfBridge p (u a) (y a))) := by
  let F (a : α) : ProbabilityMeasure C(Time, R3) :=
    ⟨normalizedHalfBridge p (x a) (u a), probability_normalizedHalfBridge p _ _⟩
  let G (a : α) : ProbabilityMeasure C(Time, R3) :=
    ⟨normalizedHalfBridge p (u a) (y a), probability_normalizedHalfBridge p _ _⟩
  have hF : Measurable F :=
    ((measurable_normalizedHalfBridge p).comp (hx.prodMk hu)).subtype_mk
  have hG : Measurable G :=
    ((measurable_normalizedHalfBridge p).comp (hu.prodMk hy)).subtype_mk
  exact ProbabilityMeasure.measurable_fun_prod.comp (hF.prodMk hG)

theorem measurable_trialLawV2 (p : SlabParams) (v : Cell p) (i : Row p) :
    Measurable (fun z : SlabSample p × R3 => trialLawV2 p z.1 v i z.2) := by
  have he : Measurable (fun z : Configuration p.N (side p) × Row p => z.1 z.2) :=
    measurable_from_prod_countable_left fun j => measurable_pi_apply j
  have hs : Measurable (fun z : SlabSample p × R3 => z.1.1.2 (z.1.2.1.val i)) :=
    he.comp (f := fun z : SlabSample p × R3 => (z.1.1.2, z.1.2.1.val i))
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_pi_apply i).comp (measurable_subtype_coe.comp
          (measurable_fst.comp (measurable_snd.comp measurable_fst)))))
  apply (Measure.measurable_map _ (measurable_glueTrial p)).comp
  apply measurable_halfBridge_product
  · exact (measurable_nearestLift p (cellCenter p v)).comp (by fun_prop)
  · exact measurable_snd
  · exact (measurable_nearestLift p (cellCenter p v)).comp hs

end SFLean.Full.W.F2LTO009
