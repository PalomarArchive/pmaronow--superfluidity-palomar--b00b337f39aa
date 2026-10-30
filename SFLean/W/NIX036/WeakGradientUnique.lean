module

public import SFLean.Full.Normal.WeakNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.NIX036

open SFLean.Full.Operators SFLean.Full.Normal
open SFLean.Full.Operators.Fix.Reuse.OPW007

theorem l2MeasureEquiv_coeFn {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} (h : μ = ν) (u : Lp ℂ 2 μ) :
    (fun x => l2MeasureEquiv μ ν h u x) =ᵐ[ν] u := by
  subst ν
  exact Filter.EventuallyEq.rfl

theorem transported_inner_test (n : ℕ) (L : Length) (u : TorusL2 n L)
    (τ : OAI.HardSphere.smoothAlgebra n L) :
    inner ℂ
      (ContinuousMap.toLp 2 (MeasureSpace.volume : Measure (Configuration n L)) ℂ τ.val)
      (scalarTransport n L u) =
        ∫ Z, u Z * star (τ.val Z) ∂torusLaw n L := by
  rw [L2.inner_def]
  have hi := congrArg
    (fun μ : Measure (Configuration n L) => ∫ Z, u Z * star (τ.val Z) ∂μ)
    (torusLaw_eq_donor n L)
  rw [hi]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2)
      (MeasureSpace.volume : Measure (Configuration n L)) τ.val,
    l2MeasureEquiv_coeFn (torusLaw_eq_donor n L) u] with Z hτ hu
  change inner ℂ _ (l2MeasureEquiv _ _ _ u Z) = _
  rw [hτ, hu, RCLike.inner_apply]
  rfl

theorem eq_of_smooth_integrals_eq (n : ℕ) (L : Length) (u v : TorusL2 n L)
    (htest : ∀ τ : OAI.HardSphere.smoothAlgebra n L,
      (∫ Z, u Z * star (τ.val Z) ∂torusLaw n L) =
        ∫ Z, v Z * star (τ.val Z) ∂torusLaw n L) : u = v := by
  apply (scalarTransport n L).injective
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine (OAI.HardSphere.smoothAlgebra_toLp_dense n L).induction_on
    (p := fun w => inner ℂ w (scalarTransport n L u - scalarTransport n L v) = 0)
    (scalarTransport n L u - scalarTransport n L v)
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
  intro τ
  rw [inner_sub_right, transported_inner_test, transported_inner_test, htest, sub_self]

theorem WeakGradientUniqueStatement_holds :
    SFLean.Full.Normal.WeakGradientUniqueStatement := by
  intro n L f g h hg hh
  funext p
  apply eq_of_smooth_integrals_eq n L (g p) (h p)
  intro τ
  have hτ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y => star (τ.val (project n L Y))) :=
    Complex.conjCLE.contDiff.comp τ.property
  exact neg_injective ((hg.2 (fun Z => star (τ.val Z)) hτ p).2.2.symm.trans
    (hh.2 (fun Z => star (τ.val Z)) hτ p).2.2)

end SFLean.Full.W.NIX036
