module

public import SFLean.W.HFKA05.Duhamel
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.UFK
open Contrib.HFKA05

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem evolution_fixed_continuous {P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP : HeatEvolutionStatement P M) {A : Type} [TopologicalSpace A]
    (r : A → ℝ) (hr : Continuous r) (hn : ∀ s, 0 ≤ r s) (g : H) :
    Continuous (fun s => P (r s) g) := by
  have hc := (hP.2.2.1 g).comp hr
  convert hc using 1
  funext s
  dsimp only [Function.comp_def]
  rw [max_eq_right (hn s)]

theorem contraction_varying_continuous {P : ℝ → H →L[ℂ] H}
    (hP : HeatEvolutionStatement P 0) {A : Type} [TopologicalSpace A]
    (r : A → ℝ) (hr : Continuous r) (hn : ∀ s, 0 ≤ r s)
    (v : A → H) (hv : Continuous v) : Continuous (fun s => P (r s) (v s)) := by
  apply continuous_iff_continuousAt.mpr
  intro s₀
  have hp := evolution_fixed_continuous hP r hr hn (v s₀)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  simp only [dist_eq_norm]
  have hlim : Tendsto (fun s => ‖v s - v s₀‖ +
      ‖P (r s) (v s₀) - P (r s₀) (v s₀)‖) (𝓝 s₀) (𝓝 0) := by
    have h₁ := ((hv.continuousAt (x := s₀)).tendsto.sub
      (tendsto_const_nhds (x := v s₀))).norm
    have h₂ := ((hp.continuousAt (x := s₀)).tendsto.sub
      (tendsto_const_nhds (x := P (r s₀) (v s₀)))).norm
    simpa only [sub_self, norm_zero, add_zero] using h₁.add h₂
  apply squeeze_zero (fun _ => norm_nonneg _) ?_ hlim
  intro s
  calc
    ‖P (r s) (v s) - P (r s₀) (v s₀)‖ ≤
        ‖P (r s) (v s) - P (r s) (v s₀)‖ +
          ‖P (r s) (v s₀) - P (r s₀) (v s₀)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ‖v s - v s₀‖ + ‖P (r s) (v s₀) - P (r s₀) (v s₀)‖ := by
      rw [← map_sub]
      have hb : ‖P (r s) (v s-v s₀)‖ ≤ ‖v s-v s₀‖ := by
        simpa only [zero_mul, Real.exp_zero, one_mul] using
          hP.2.2.2.2 (r s) (hn s) (v s-v s₀)
      exact add_le_add hb le_rfl

theorem duhamelAverage_integrable {P₀ P : ℝ → H →L[ℂ] H} {M : ℝ}
    (hP₀ : HeatEvolutionStatement P₀ 0) (hP : HeatEvolutionStatement P M)
    (B : H →L[ℂ] H) (g : H) (t : ℝ) (ht : 0 < t) :
    Integrable (HFKA05.duhamelAverage P₀ P B g t) Fix2.OP.timeLaw := by
  let : IsProbabilityMeasure Fix2.OP.timeLaw := ⟨HFKA.timeLaw_mass⟩
  have hv : Continuous (fun s : Defs.Paths.Time => B (P (t*s.val) g)) :=
    B.continuous.comp (evolution_fixed_continuous hP (fun s : Defs.Paths.Time => t*s.val)
      (by fun_prop) (fun s => mul_nonneg ht.le s.property.1) g)
  have hc : Continuous (HFKA05.duhamelAverage P₀ P B g t) :=
    contraction_varying_continuous hP₀ (fun s : Defs.Paths.Time => t*(1-s.val))
      (by fun_prop) (fun s => mul_nonneg ht.le (sub_nonneg.mpr s.property.2)) _ hv
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end SFLean.Full.W.UFK
