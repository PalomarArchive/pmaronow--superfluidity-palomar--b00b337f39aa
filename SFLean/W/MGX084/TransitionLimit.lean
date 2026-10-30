module

public import SFLean.W.MGX084.Multiplier
public import OAI.Analysis.HardSphere.Geometry.NormSqIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX084
open SFLean.Full.Magnetic
open SFLean.Full.Defs

theorem tendsto_L2_multiplier {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : ℕ → Lp ℂ 2 μ) (F₀ : Lp ℂ 2 μ)
    (w : ℕ → α → ℂ) (w₀ g : α → ℂ) (C : ℝ)
    (hF : ∀ n, (F n : α → ℂ) =ᵐ[μ] (fun x => w n x * g x))
    (hF₀ : (F₀ : α → ℂ) =ᵐ[μ] (fun x => w₀ x * g x))
    (hg : MemLp g 2 μ)
    (hb : ∀ n x, ‖w n x‖ ≤ C) (hb₀ : ∀ x, ‖w₀ x‖ ≤ C)
    (hw : ∀ᵐ x ∂μ, Tendsto (fun n => w n x) atTop (𝓝 (w₀ x))) :
    Tendsto F atTop (𝓝 F₀) := by
  apply OAI.IndicatorStrong.tendsto_L2_of_norm_dominated
    (fun x => (2*C)^2 * ‖g x‖^2)
    ((hg.integrable_norm_pow (by norm_num)).const_mul ((2*C)^2))
  · intro n
    filter_upwards [Lp.coeFn_sub (F n) F₀, hF n, hF₀] with x hx hxn hx₀
    rw [hx, Pi.sub_apply, hxn, hx₀]
    have hd : ‖w n x * g x - w₀ x * g x‖ ≤ (2*C) * ‖g x‖ := by
      rw [← sub_mul, norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (by linarith [hb n x, hb₀ x])
    calc
      ‖w n x * g x - w₀ x * g x‖ ^ 2 ≤ ((2*C) * ‖g x‖)^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hd 2
      _ = (2*C)^2 * ‖g x‖^2 := by ring
  · filter_upwards [hw, ae_all_iff.mpr (fun n => Lp.coeFn_sub (F n) F₀),
      ae_all_iff.mpr hF, hF₀] with x hx hsub hxn hx₀
    have heq (n : ℕ) : (F n - F₀) x = w n x * g x - w₀ x * g x := by
      rw [hsub n, Pi.sub_apply, hxn n, hx₀]
    simp_rw [heq]
    simpa using ((hx.mul_const (g x)).sub_const (w₀ x * g x))

theorem N15TransitionLimitStatement_holds :
    SFLean.Full.Magnetic.N15TransitionLimitStatement := by
  intro h8 hocc p hp V hV t ht f
  have hpV (n : ℕ) : Valid (withPotential p (V n)) :=
    valid_withPotential p hp (V n) (hV.1 n).1 (hV.1 n).2
  let F (n : ℕ) : Lp ℂ 2 (freeLaw p t) :=
    weightedPath h8 (withPotential p (V n)) (hpV n) t ht.le f
  let F₀ : Lp ℂ 2 (freeLaw p t) := weightedPath h8 p hp t ht.le f
  have hF (n : ℕ) : (F n : Path p → ℂ) =ᵐ[freeLaw p t]
      (fun x => multiplier (withPotential p (V n)) t x * f (x Paths.oneTime)) :=
    weightedPath_ae h8 (withPotential p (V n)) (hpV n) t ht.le f
  have hF₀ : (F₀ : Path p → ℂ) =ᵐ[freeLaw p t]
      (fun x => multiplier p t x * f (x Paths.oneTime)) :=
    weightedPath_ae h8 p hp t ht.le f
  have hL : Tendsto F atTop (𝓝 F₀) := by
    apply tendsto_L2_multiplier (freeLaw p t) F F₀
      (fun n (x : Path p) => multiplier (withPotential p (V n)) t x)
      (multiplier p t) (fun x => f (x Paths.oneTime)) (Real.exp (p.bound*t))
      hF hF₀
    · exact (Lp.memLp f).comp_measurePreserving (endpoint_preserving p t Paths.oneTime)
    · intro n x
      exact multiplier_bound (withPotential p (V n)) (hpV n) t ht.le x
    · exact multiplier_bound p hp t ht.le
    · exact (hocc p hp V hV t ht).mono fun x hx => multiplier_tendsto p V t x hx
  have hfinal := ((endpointPull p t Paths.zeroTime).adjoint.continuous.tendsto F₀).comp hL
  rw [transition_factor h8 p hp t ht.le f]
  apply hfinal.congr'
  apply Eventually.of_forall
  intro n
  exact (transition_factor h8 (withPotential p (V n)) (hpV n) t ht.le f).symm

end SFLean.Full.W.MGX084
