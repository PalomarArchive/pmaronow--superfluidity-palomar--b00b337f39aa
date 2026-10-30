module

public import SFLean.W.PATH001.Mesh
public import OAI.Analysis.HardSphere.Bridges.BridgeResidual

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open SFLean.Full.Defs.Paths

namespace SFLean.Full.W.PATH001

theorem covariance_add_fun_left {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g h : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) :
    covariance (fun ω => f ω + g ω) h μ = covariance f h μ + covariance g h μ :=
  covariance_add_left hf hg hh

theorem covariance_add_fun_right {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g h : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hh : MemLp h 2 μ) :
    covariance f (fun ω => g ω + h ω) μ = covariance f g μ + covariance f h μ :=
  covariance_add_right hf hg hh

def scalarVertices (m : ℕ) (z : C(Time, ℝ)) (j : Fin (2 ^ m + 1)) : ℝ :=
  z (meshTime m j.val)

def scalarResidual (m : ℕ) (z : C(Time, ℝ)) (k : Fin (2 ^ m)) : ℝ :=
  z (midpointTime m k.val) - (1 / 2 : ℝ) *
    (z (meshTime m k.val) + z (meshTime m (k.val + 1)))

theorem scalarVertices_continuous (m : ℕ) : Continuous (scalarVertices m) := by
  unfold scalarVertices
  fun_prop

theorem scalarResidual_continuous (m : ℕ) : Continuous (scalarResidual m) := by
  unfold scalarResidual
  fun_prop

theorem scalar_joint_gaussian (m : ℕ) :
    HasGaussianLaw (fun ω =>
      (scalarVertices m (OAI.HardSphere.Wiener.bridge ω),
        scalarResidual m (OAI.HardSphere.Wiener.bridge ω))) OAI.HardSphere.Wiener.law := by
  let loc : Fin (2 ^ m + 1) ⊕ Fin (2 ^ m) → Time :=
    Sum.elim (fun j => meshTime m j.val) (fun k => midpointTime m k.val)
  let ev (i : Fin (2 ^ m + 1) ⊕ Fin (2 ^ m)) :
      ((Fin (2 ^ m + 1) ⊕ Fin (2 ^ m)) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L : ((Fin (2 ^ m + 1) ⊕ Fin (2 ^ m)) → ℝ) →L[ℝ]
      ((Fin (2 ^ m + 1) → ℝ) × (Fin (2 ^ m) → ℝ)) :=
    (ContinuousLinearMap.pi (fun j => ev (Sum.inl j))).prod
      (ContinuousLinearMap.pi (fun k => ev (Sum.inr k) -
        (1 / 2 : ℝ) • (ev (Sum.inl k.castSucc) + ev (Sum.inl k.succ))))
  convert (OAI.HardSphere.Wiener.finite_bridge_gaussian loc).map_fun L using 1
  rfl

theorem scalar_eval_memLp (s : Time) :
    MemLp (fun ω => OAI.HardSphere.Wiener.bridge ω s) 2 OAI.HardSphere.Wiener.law :=
  (OAI.HardSphere.Wiener.bridge_eval_law s).hasGaussianLaw.memLp_two

theorem scalar_residual_memLp (m : ℕ) (k : Fin (2 ^ m)) :
    MemLp (fun ω => scalarResidual m (OAI.HardSphere.Wiener.bridge ω) k)
      2 OAI.HardSphere.Wiener.law :=
  ((scalar_joint_gaussian m).snd.eval k).memLp_two

theorem scalar_eval_residual_cov (m : ℕ) (s : Time) (k : Fin (2 ^ m)) :
    covariance (fun ω => OAI.HardSphere.Wiener.bridge ω s)
      (fun ω => scalarResidual m (OAI.HardSphere.Wiener.bridge ω) k)
      OAI.HardSphere.Wiener.law =
    min s.val (midpointTime m k.val).val -
      (min s.val (meshTime m k.val).val + min s.val (meshTime m (k.val + 1)).val) / 2 := by
  unfold scalarResidual
  have hadd : MemLp (fun ω => OAI.HardSphere.Wiener.bridge ω (meshTime m k.val) +
      OAI.HardSphere.Wiener.bridge ω (meshTime m (k.val + 1))) 2 OAI.HardSphere.Wiener.law :=
    (scalar_eval_memLp _).add (scalar_eval_memLp _)
  rw [covariance_fun_sub_right (scalar_eval_memLp s) (scalar_eval_memLp (midpointTime m k.val))
    (hadd.const_mul (1/2)),
    covariance_const_mul_right,
    covariance_add_fun_right (scalar_eval_memLp s) (scalar_eval_memLp (meshTime m k.val))
      (scalar_eval_memLp (meshTime m (k.val + 1)))]
  simp only [OAI.HardSphere.Wiener.bridge_covariance]
  rw [midpointTime_average]
  ring

theorem scalar_eval_residual_cov_zero (m : ℕ) (s : Time) (k : Fin (2 ^ m))
    (hs : s.val ≤ (meshTime m k.val).val ∨
      (meshTime m (k.val + 1)).val ≤ s.val) :
    covariance (fun ω => OAI.HardSphere.Wiener.bridge ω s)
      (fun ω => scalarResidual m (OAI.HardSphere.Wiener.bridge ω) k)
      OAI.HardSphere.Wiener.law = 0 := by
  rw [scalar_eval_residual_cov]
  rcases hs with hs | hs
  · rw [min_eq_left (hs.trans (meshTime_le_midpoint m k)), min_eq_left hs,
      min_eq_left (hs.trans ((meshTime_le_midpoint m k).trans (midpoint_le_meshTime m k)))]
    ring
  · rw [min_eq_right ((midpoint_le_meshTime m k).trans hs),
      min_eq_right (((meshTime_le_midpoint m k).trans (midpoint_le_meshTime m k)).trans hs),
      min_eq_right hs, midpointTime_average]
    ring

theorem scalar_coarse_residual_cov (m : ℕ) (j : Fin (2 ^ m + 1)) (k : Fin (2 ^ m)) :
    covariance (fun ω => scalarVertices m (OAI.HardSphere.Wiener.bridge ω) j)
      (fun ω => scalarResidual m (OAI.HardSphere.Wiener.bridge ω) k)
      OAI.HardSphere.Wiener.law = 0 :=
  scalar_eval_residual_cov_zero m _ k (coarse_outside m j k)

theorem scalar_residual_cov (m : ℕ) (j k : Fin (2 ^ m)) :
    covariance (fun ω => scalarResidual m (OAI.HardSphere.Wiener.bridge ω) j)
      (fun ω => scalarResidual m (OAI.HardSphere.Wiener.bridge ω) k)
      OAI.HardSphere.Wiener.law = if j = k then 1 / (4 * (2 : ℝ) ^ m) else 0 := by
  have hadd : MemLp (fun ω => OAI.HardSphere.Wiener.bridge ω (meshTime m j.val) +
      OAI.HardSphere.Wiener.bridge ω (meshTime m (j.val + 1))) 2 OAI.HardSphere.Wiener.law :=
    (scalar_eval_memLp _).add (scalar_eval_memLp _)
  change covariance (fun ω => OAI.HardSphere.Wiener.bridge ω (midpointTime m j.val) -
    (1 / 2 : ℝ) * (OAI.HardSphere.Wiener.bridge ω (meshTime m j.val) +
      OAI.HardSphere.Wiener.bridge ω (meshTime m (j.val + 1)))) _ _ = _
  rw [covariance_fun_sub_left (scalar_eval_memLp (midpointTime m j.val))
    (hadd.const_mul (1/2)) (scalar_residual_memLp m k),
    covariance_const_mul_left,
    covariance_add_fun_left (scalar_eval_memLp (meshTime m j.val))
      (scalar_eval_memLp (meshTime m (j.val + 1))) (scalar_residual_memLp m k)]
  have hz0 := scalar_eval_residual_cov_zero m (meshTime m j.val) k
    (by simpa using coarse_outside m j.castSucc k)
  have hz1 := scalar_eval_residual_cov_zero m (meshTime m (j.val + 1)) k
    (by simpa using coarse_outside m j.succ k)
  rw [hz0, hz1]
  simp only [add_zero, mul_zero, sub_zero]
  split_ifs with hjk
  · subst j
    rw [scalar_eval_residual_cov, min_self,
      min_eq_right (meshTime_le_midpoint m k), min_eq_left (midpoint_le_meshTime m k),
      midpointTime_average]
    have hgap := meshTime_gap m k
    have hid : 1 / (4 * (2 : ℝ) ^ m) = (1 / (2 : ℝ) ^ m) / 4 := by ring
    rw [hid]
    linarith
  · exact scalar_eval_residual_cov_zero m _ k (midpoint_outside m j k hjk)

theorem scalar_independent (m : ℕ) :
    IndepFun (fun ω => scalarVertices m (OAI.HardSphere.Wiener.bridge ω))
      (fun ω => scalarResidual m (OAI.HardSphere.Wiener.bridge ω)) OAI.HardSphere.Wiener.law :=
  (scalar_joint_gaussian m).indepFun_of_covariance_eval (scalar_coarse_residual_cov m)

theorem scalar_eval_mean (s : Time) :
    (∫ ω, OAI.HardSphere.Wiener.bridge ω s ∂OAI.HardSphere.Wiener.law) = 0 := by
  rw [(OAI.HardSphere.Wiener.bridge_eval_law s).integral_eq, integral_id_gaussianReal]

theorem scalar_residual_mean (m : ℕ) (k : Fin (2 ^ m)) :
    (∫ ω, scalarResidual m (OAI.HardSphere.Wiener.bridge ω) k
      ∂OAI.HardSphere.Wiener.law) = 0 := by
  have hi (s : Time) := (OAI.HardSphere.Wiener.bridge_eval_law s).hasGaussianLaw.integrable
  have hadd : Integrable (fun ω => OAI.HardSphere.Wiener.bridge ω (meshTime m k.val) +
      OAI.HardSphere.Wiener.bridge ω (meshTime m (k.val + 1))) OAI.HardSphere.Wiener.law :=
    (hi _).add (hi _)
  unfold scalarResidual
  rw [integral_sub (hi (midpointTime m k.val)) (hadd.const_mul (1/2)), integral_const_mul,
    integral_add (hi _) (hi _), scalar_eval_mean, scalar_eval_mean, scalar_eval_mean]
  ring

theorem scalar_residual_law (m : ℕ) :
    HasLaw (fun ω => scalarResidual m (OAI.HardSphere.Wiener.bridge ω))
      (Measure.pi (fun _ : Fin (2 ^ m) =>
        gaussianReal 0 (Real.toNNReal (1 / (4 * (2 : ℝ) ^ m)))))
      OAI.HardSphere.Wiener.law := by
  have hg := (scalar_joint_gaussian m).snd
  have hind := hg.iIndepFun_of_covariance_eq_zero (fun j k hjk => by
    rw [scalar_residual_cov, ite_eq_right hjk])
  apply hind.hasLaw_pi
  intro k
  refine ⟨(hg.eval k).aemeasurable, ?_⟩
  rw [(hg.eval k).map_eq_gaussianReal, scalar_residual_mean, ← covariance_self,
    scalar_residual_cov, ite_eq_left rfl]
  exact (hg.eval k).aemeasurable

theorem scalar_joint_law (m : ℕ) :
    OAI.HardSphere.Wiener.law.map (fun ω =>
      (scalarVertices m (OAI.HardSphere.Wiener.bridge ω),
        scalarResidual m (OAI.HardSphere.Wiener.bridge ω))) =
    (OAI.HardSphere.Wiener.law.map (fun ω => scalarVertices m (OAI.HardSphere.Wiener.bridge ω))).prod
      (Measure.pi (fun _ : Fin (2 ^ m) =>
        gaussianReal 0 (Real.toNNReal (1 / (4 * (2 : ℝ) ^ m))))) := by
  rw [(scalar_independent m).map_prod_eq_prod_map_map
    (scalar_joint_gaussian m).fst.aemeasurable (scalar_joint_gaussian m).snd.aemeasurable,
    (scalar_residual_law m).map_eq]

end SFLean.Full.W.PATH001
