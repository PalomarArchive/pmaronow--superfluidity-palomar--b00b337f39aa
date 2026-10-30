module

public import SFLean.Full.Winding.ScalingNodes
public import SFLean.Proofs.Normal.UniformIntegrability
public import SFLean.Proofs.Normal.DistributionMoments
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! Transport coordinate moments from the proved L4 distributional results. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.PATH034

open SFLean.Full.Defs.Paths SFLean.Full.Winding

theorem WeakMomentTransportStatement_holds :
    SFLean.Full.Winding.WeakMomentTransportStatement := by
  intro ν νInf hν hνInf hconv C hC hbound
  let : ∀ k, IsProbabilityMeasure (ν k) := hν
  let : IsProbabilityMeasure νInf := hνInf
  have hdist : TendstoInDistribution (fun _ => (id : R3 → R3)) atTop id ν νInf :=
    (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ => measurable_id.aemeasurable) measurable_id.aemeasurable).mpr hconv
  have hfourth : ∀ k, ∫⁻ x : R3, ENNReal.ofReal (‖x‖ ^ 4) ∂ν k ≤
      ENNReal.ofReal C := by
    intro k
    simpa only [radialMoment, id_eq, Real.rpow_ofNat] using hbound k
  obtain ⟨hfirst, hprod⟩ := SFLean.Normal.node_n12b SFLean.Normal.node_n12
    ν (fun _ => id) νInf id hdist C hC hfourth
  have hsquares : Integrable (fun x : R3 => ∑ i : Fin 3, x i * x i) νInf := by
    exact integrable_finsetSum Finset.univ (fun i _ => (hprod i i).1)
  have hL2 : MemLp (id : R3 → R3) 2 νInf := by
    apply (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mpr
    simpa only [id_eq, ← pow_two, ← EuclideanSpace.real_norm_sq_eq] using hsquares
  exact ⟨hL2, fun i => ⟨(hfirst i).1, (hfirst i).2.2⟩,
    fun i j => ⟨(hprod i j).1, (hprod i j).2.2⟩⟩

end SFLean.Full.W.PATH034
