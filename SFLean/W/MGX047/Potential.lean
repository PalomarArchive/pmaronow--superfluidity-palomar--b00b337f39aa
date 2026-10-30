module

public import SFLean.W.MGX047.Bounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX047
open SFLean.Full.Defs SFLean.Full.Magnetic

def meanPotential (p : Problem) (t : ℝ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) : ℝ :=
  ∫ s, p.potential (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w s)) ∂timeLaw

theorem abs_meanPotential_le {p : Problem} (hp : Valid p) (t : ℝ) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) :
    |meanPotential p t X w| ≤ p.bound := by
  letI := probability_timeLaw
  have h := norm_integral_le_of_norm_le_const (μ := timeLaw)
    (f := fun s => p.potential
      (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w s)))
    (C := p.bound) (Filter.Eventually.of_forall fun s => hp.2.2.2.2.2.1 _)
  simpa only [meanPotential, Real.norm_eq_abs, probReal_univ, mul_one] using h

theorem project_representative (p : Problem) (X : State p) :
    Paths.projectConfiguration p.N p.M (Paths.representative p.N p.M X) = X := by
  funext i c
  exact (QuotientAddGroup.equivIcoMod p.M.property 0).symm_apply_apply (X i c)

theorem continuous_projection (p : Problem) :
    Continuous (Paths.projectConfiguration p.N p.M) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  unfold Paths.projectConfiguration Paths.project
  fun_prop

theorem tendsto_projected_trajectory (p : Problem) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) (s : Paths.Time) :
    Tendsto (fun t : ℝ => Paths.projectConfiguration p.N p.M (liftedFreePath p t X w s))
      (𝓝 0) (𝓝 X) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  have hc : Continuous (fun t : ℝ =>
      Paths.projectConfiguration p.N p.M (liftedFreePath p t X w s)) := by
    apply (continuous_projection p).comp
    change Continuous (fun t : ℝ => fun i => Paths.representative p.N p.M X i +
      Real.sqrt (2*t) • WithLp.toLp 2 (fun c => w (i,c) s))
    exact continuous_pi fun i => continuous_const.add
      ((Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).smul continuous_const)
  have h0 : Paths.projectConfiguration p.N p.M (liftedFreePath p 0 X w s) = X := by
    have hlift : liftedFreePath p 0 X w s = Paths.representative p.N p.M X := by
      funext i
      simp [liftedFreePath, euclideanTrajectory]
    rw [hlift]
    exact project_representative p X
  simpa only [h0] using hc.tendsto 0

theorem tendsto_meanPotential {p : Problem} (hp : Regular p) (X : State p)
    (w : Paths.Direction p.N → C(Paths.Time, ℝ)) :
    Tendsto (fun t : ℝ => meanPotential p t X w) (𝓝 0) (𝓝 (p.potential X)) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  letI := probability_timeLaw
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun s => p.potential
      (Paths.projectConfiguration p.N p.M (liftedFreePath p t X w s))) timeLaw := by
    exact (hp.2.comp ((continuous_projection p).comp
      (liftedFreePath p t X w).continuous)).aestronglyMeasurable
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := timeLaw) (l := 𝓝 (0 : ℝ)) (f := fun _ => p.potential X)
    (fun _ => p.bound) (Filter.Eventually.of_forall hmeas) ?_ (integrable_const _) ?_
  · simpa only [meanPotential, integral_const, probReal_univ, one_smul] using h
  · exact Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun s =>
      hp.1.2.2.2.2.2.1 _
  · exact Filter.Eventually.of_forall fun s =>
      hp.2.continuousAt.tendsto.comp (tendsto_projected_trajectory p X w s)

end SFLean.Full.W.MGX047
