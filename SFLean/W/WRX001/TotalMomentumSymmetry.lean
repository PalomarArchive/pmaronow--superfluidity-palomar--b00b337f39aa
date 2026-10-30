module

public import SFLean.Full.Response.BlockOperatorNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped Topology BigOperators

namespace SFLean.Full.W.WRX001

open SFLean.Full.Operators
open SFLean.Full.Operators.Fix.Reuse.OPW007

lemma donor_smooth_integration_by_parts {N : ℕ} {L : Length} {a : ℝ}
    (u v : OAI.HardSphere.SmoothTest N L a) (p : Direction N) :
    inner ℂ v.jet.1 (u.jet.2 p) + inner ℂ (v.jet.2 p) u.jet.1 = 0 := by
  rw [L2.inner_def, L2.inner_def]
  have h₁ : (∫ X, inner ℂ (v.jet.1 X) (u.jet.2 p X)
      ∂(MeasureSpace.volume : Measure (Configuration N L))) =
      ∫ X, star (v.toFun X) * OAI.HardSphere.coordDerivative N L u.toFun p X
        ∂(MeasureSpace.volume : Measure (Configuration N L)) := by
    apply integral_congr_ae
    filter_upwards [v.memLp.coeFn_toLp, (u.partial_memLp p).coeFn_toLp] with X hv hu
    change inner ℂ (v.memLp.toLp v.toFun X)
      ((u.partial_memLp p).toLp (OAI.HardSphere.coordDerivative N L u.toFun p) X) = _
    rw [hv, hu, RCLike.inner_apply, mul_comm, starRingEnd_apply]
  have h₂ : (∫ X, inner ℂ (v.jet.2 p X) (u.jet.1 X)
      ∂(MeasureSpace.volume : Measure (Configuration N L))) =
      ∫ X, star (OAI.HardSphere.coordDerivative N L v.toFun p X) * u.toFun X
        ∂(MeasureSpace.volume : Measure (Configuration N L)) := by
    apply integral_congr_ae
    filter_upwards [(v.partial_memLp p).coeFn_toLp, u.memLp.coeFn_toLp] with X hv hu
    change inner ℂ
      ((v.partial_memLp p).toLp (OAI.HardSphere.coordDerivative N L v.toFun p) X)
      (u.memLp.toLp u.toFun X) = _
    rw [hv, hu, RCLike.inner_apply, mul_comm, starRingEnd_apply]
  rw [h₁, h₂]
  exact OAI.HardSphere.integral_integration_by_parts v.smooth u.smooth p

lemma donor_integration_by_parts {N : ℕ} {L : Length} {a : ℝ}
    {u v : OAI.HardSphere.Jet N L}
    (hu : u ∈ OAI.HardSphere.dirichletDomain N L a)
    (hv : v ∈ OAI.HardSphere.dirichletDomain N L a) (p : Direction N) :
    inner ℂ v.1 (u.2 p) + inner ℂ (v.2 p) u.1 = 0 := by
  have hstep (w : OAI.HardSphere.SmoothTest N L a) :
      inner ℂ w.jet.1 (u.2 p) + inner ℂ (w.jet.2 p) u.1 = 0 := by
    have hc : IsClosed {x : OAI.HardSphere.Jet N L |
        inner ℂ w.jet.1 (x.2 p) + inner ℂ (w.jet.2 p) x.1 = 0} :=
      isClosed_eq ((continuous_const.inner ((continuous_apply p).comp continuous_snd)).add
        (continuous_const.inner continuous_fst)) continuous_const
    exact closure_minimal (by
      rintro _ ⟨z, rfl⟩
      exact donor_smooth_integration_by_parts z w p) hc hu
  have hc : IsClosed {x : OAI.HardSphere.Jet N L |
      inner ℂ x.1 (u.2 p) + inner ℂ (x.2 p) u.1 = 0} :=
    isClosed_eq ((continuous_fst.inner continuous_const).add
      (((continuous_apply p).comp continuous_snd).inner continuous_const)) continuous_const
  exact closure_minimal (by rintro _ ⟨w, rfl⟩; exact hstep w) hc hv

lemma torus_integration_by_parts {N : ℕ} {L : Length} {a : ℝ}
    {u v : TorusJet N L} (hu : u ∈ torusFormDomain N L a)
    (hv : v ∈ torusFormDomain N L a) (p : Direction N) :
    inner ℂ (scalar v) (gradient u p) + inner ℂ (gradient v p) (scalar u) = 0 := by
  have h := donor_integration_by_parts (donorJet_mem_dirichlet hu)
    (donorJet_mem_dirichlet hv) p
  change inner ℂ (scalarTransport N L (scalar v)) (scalarTransport N L (gradient u p)) +
    inner ℂ (scalarTransport N L (gradient v p)) (scalarTransport N L (scalar u)) = 0 at h
  simpa only [(scalarTransport N L).inner_map_map] using h

theorem TotalMomentumSymmetryStatement_holds :
    SFLean.Full.Response.TotalMomentumSymmetryStatement := by
  intro N L a u v hu hv b
  have h (j : Fin N) := torus_integration_by_parts hu hv (j, b)
  simp only [inner_smul_right, inner_smul_left, inner_sum, sum_inner,
    map_neg, Complex.conj_I]
  have hs := Finset.sum_eq_zero (s := Finset.univ) (fun j _ => h j)
  rw [Finset.sum_add_distrib] at hs
  linear_combination -Complex.I * hs

end SFLean.Full.W.WRX001
