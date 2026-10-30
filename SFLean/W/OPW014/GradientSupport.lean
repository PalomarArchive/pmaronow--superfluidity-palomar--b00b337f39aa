module

public import SFLean.Full.Operators.Foundation
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

/-! Support of the gradient components of closed container form jets. -/
noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace SFLean.Full.W.OPW014

open SFLean.Full.Operators

/-- The support condition is closed even for a set with no measurability assumption. -/
theorem isClosed_ae_zero_off {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (p : ℝ≥0∞) [Fact (1 ≤ p)] (s : Set α) :
    IsClosed {f : Lp E p μ | ∀ᵐ x ∂μ, x ∉ s → f x = 0} := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hfg).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr hf, hns] with x hx hlim
  intro hxs
  have heq : (fun n => f (ns n) x) = fun _ => (0 : E) :=
    funext (fun n => hx (ns n) hxs)
  have hz : Tendsto (fun n => f (ns n) x) atTop (𝓝 (0 : E)) := by
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim hz

/-- The support condition for smooth gradients persists under form-norm closure. -/
theorem ContainerGradientSupportStatement_holds :
    SFLean.Full.Operators.ContainerGradientSupportStatement := by
  intro N U a u hu p
  have hclosed : IsClosed {v : ContainerJet N |
      ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → gradient v p X = 0} :=
    (isClosed_ae_zero_off (ambientLaw N) 2 (containerAllowed N U a)).preimage
      (PiLp.continuous_apply 2 (fun _ : Option (Direction N) => ContainerL2 N) (some p))
  apply (closure_minimal ?_ hclosed) hu
  rintro v ⟨f, -, -, hs, -, hf, hg, rfl⟩
  change ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a →
    ((hg p).toLp (ambientDerivative N f p)) X = 0
  filter_upwards [(hg p).coeFn_toLp] with X hX
  intro hnot
  rw [hX]
  unfold ambientDerivative
  rw [fderiv_of_notMem_tsupport ℝ (fun h => hnot (hs h))]
  rfl

end SFLean.Full.W.OPW014
