module

public import SFLean.Full.Routes.ProbabilityNodes
public import OAI.Analysis.HardSphere.Paths.NearPotential

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Routes

theorem noiseLaw_proved : NoiseLawStatement := by
  refine ⟨?_,?_,?_,?_⟩
  · change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
    infer_instance
  · infer_instance
  · intro j l k
    exact OAI.HardSphere.DyadicSkeleton.measurable_uniform j l k
  · intro j i
    exact OAI.HardSphere.DyadicSkeleton.measurable_velocity j i

theorem velocityBounds_proved : VelocityBoundsStatement := by
  have hv : 0 < cvel := OAI.HardSphere.DyadicSkeleton.cvel_pos
  refine ⟨hv,?_,?_⟩
  · unfold cdensity
    positivity
  · intro ω j i
    refine ⟨OAI.HardSphere.DyadicSkeleton.summable_velocity ω j i,
      OAI.HardSphere.DyadicSkeleton.velocity_abs_le ω j i,?_⟩
    intro s t
    have h := OAI.HardSphere.DyadicSkeleton.position_lipschitz ω j s t
    change |position ω j s-position ω j t| ≤ |(s:ℝ)-t|/2 at h
    convert h using 1
    congr 1
    rcases le_total s t with hst | hst
    · have hst' : (s:ℝ) ≤ t := by exact_mod_cast hst
      rw [Nat.dist_eq_sub_of_le hst,Nat.cast_sub hst,abs_of_nonpos (sub_nonpos.mpr hst')]
      ring
    · have hst' : (t:ℝ) ≤ s := by exact_mod_cast hst
      rw [Nat.dist_eq_sub_of_le_right hst,Nat.cast_sub hst,abs_of_nonneg (sub_nonneg.mpr hst')]

theorem freshBlock_proved : FreshBlockStatement := by
  intro u k hk
  obtain ⟨l,b,h1,h2,h3⟩ := OAI.HardSphere.DyadicSkeleton.exists_fresh_block u k (by omega)
  refine ⟨l,b,h1,h2,h3,?_⟩
  have hpow : 0 < 2^l := by positivity
  nlinarith

end SFLean.Full.Routes
