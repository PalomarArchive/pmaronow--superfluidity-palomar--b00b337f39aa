module

public import SFLean.Full.Contrib.UFK24.Nodes
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK24

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.HFKA02
open SFLean.Full.Contrib.UFK24 SFLean.Full.Operators SFLean.Full.W.HFKA02

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem embedded_laplace_eq_integral {G : Set (Euclidean ι)}
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (f : Space ι G) :
    (OAI.HardSphere.semigroupLaplace (E := Space ι G) P f : EuclideanL2 ι) =
      ∫ t in Ioi (0 : ℝ), (Space ι G).subtypeL
        (OAI.HardSphere.laplaceIntegrand P f t) ∂volume := by
  exact ((Space ι G).subtypeL.integral_comp_comm
    (OAI.HardSphere.laplaceIntegrand_integrable P hP.2.2.2.1
      hP.2.2.2.2.2 f 0)).symm

theorem InnerLaplaceConvergenceStatement_of_projectedHeat
    (hheat : ProjectedHeatStrongConvergenceStatement) :
    InnerLaplaceConvergenceStatement := by
  intro ι _ _ G hG hb P hP Pₙ hPₙ f
  let F (n : ℕ) (t : ℝ) : EuclideanL2 ι :=
    (Space ι (innerDomain G n)).subtypeL
      (OAI.HardSphere.laplaceIntegrand (Pₙ n)
        (projectInput (innerDomain G n) (f : EuclideanL2 ι)) t)
  let G₀ (t : ℝ) : EuclideanL2 ι :=
    (Space ι G).subtypeL (OAI.HardSphere.laplaceIntegrand P f t)
  have hFi (n : ℕ) : IntegrableOn (F n) (Ioi (0 : ℝ)) volume := by
    exact (Space ι (innerDomain G n)).subtypeL.integrable_comp
      (OAI.HardSphere.laplaceIntegrand_integrable (Pₙ n)
        (hPₙ n).2.2.2.1 (hPₙ n).2.2.2.2.2
        (projectInput (innerDomain G n) (f : EuclideanL2 ι)) 0)
  have hbound (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ Real.exp (-t) * ‖f‖ := by
    change ‖Real.exp (-t) • (Pₙ n (max 0 t)
      (projectInput (innerDomain G n) (f : EuclideanL2 ι)) : EuclideanL2 ι)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    exact ((hPₙ n).2.2.2.2.2 (max 0 t) (le_max_left 0 t)
      (projectInput (innerDomain G n) (f : EuclideanL2 ι))).trans
      (projectInput_norm_le (innerDomain G n) (f : EuclideanL2 ι))
  have hlim : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      Tendsto (fun n => F n t) atTop (𝓝 (G₀ t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change Tendsto (fun n => Real.exp (-t) •
      (Pₙ n (max 0 t) (projectInput (innerDomain G n) (f : EuclideanL2 ι)) :
        EuclideanL2 ι)) atTop (𝓝 (Real.exp (-t) • (P (max 0 t) f : EuclideanL2 ι)) )
    exact (hheat ι G hG hb P hP Pₙ hPₙ f (max 0 t)
      (lt_of_lt_of_le ht (le_max_right 0 t))).const_smul _
  have hconv := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (f := G₀)
    (fun t => Real.exp (-t) * ‖f‖)
    (fun n => (hFi n).aestronglyMeasurable)
    ((integrableOn_exp_neg_Ioi (0 : ℝ)).mul_const ‖f‖)
    (fun n => Eventually.of_forall (hbound n)) hlim
  have he (n : ℕ) : extendedLaplace (innerDomain G n) (Pₙ n)
      (f : EuclideanL2 ι) = ∫ t in Ioi (0 : ℝ), F n t ∂volume := by
    exact embedded_laplace_eq_integral (P := Pₙ n) (hP := hPₙ n)
      (projectInput (innerDomain G n) (f : EuclideanL2 ι))
  have heG : (∫ t in Ioi (0 : ℝ), G₀ t ∂volume) =
      (OAI.HardSphere.semigroupLaplace (E := Space ι G) P f : EuclideanL2 ι) :=
    (embedded_laplace_eq_integral P hP f).symm
  rw [heG] at hconv
  simpa only [← he] using hconv

end SFLean.Full.W.UFK24
