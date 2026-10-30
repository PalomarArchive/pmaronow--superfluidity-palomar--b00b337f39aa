module

public import SFLean.Full.Contrib.UFK.EuclideanFieldLeaves
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK11S

open SFLean.Full.Contrib.BHYP

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]

omit [SigmaFinite μ] in
theorem setIntegral_norm_le (s : Set X) (hs : MeasurableSet s) (hfin : μ s ≠ ∞)
    (f : Lp ℂ 2 μ) :
    ∫ x in s, ‖f x‖ ∂μ ≤ ‖indicatorConstLp 2 hs hfin (1 : ℝ)‖ * ‖f‖ := by
  let F : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
  have he : ∫ x in s, ‖f x‖ ∂μ = ∫ x in s, F x ∂μ := by
    exact integral_congr_ae ((MemLp.coeFn_toLp (Lp.memLp f).norm).symm.filter_mono
      (ae_mono Measure.restrict_le_self))
  have hn : ‖F‖ = ‖f‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), ← Lp.norm_def]
  rw [he, ← L2.inner_indicatorConstLp_one hs hfin F]
  exact (real_inner_le_norm _ _).trans_eq (by rw [hn])

def kernelFormLinear (S : Submodule ℂ (Lp ℂ 2 μ)) (k : X → X → ℂ)
    (ρ : Measure (X × X)) (hρ : ρ ≤ μ.prod μ)
    (hi : ∀ f g : S, Integrable (kernelPair μ k f g) ρ) :
    S →ₗ⋆[ℂ] S →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun g f => ∫ z, kernelPair μ k f g z ∂ρ)
    (by
      intro g h f
      rw [← integral_add (hi f g) (hi f h)]
      apply integral_congr_ae
      have he := (Measure.quasiMeasurePreserving_fst (ν := μ)).ae_eq_comp
        (Lp.coeFn_add (g : Lp ℂ 2 μ) (h : Lp ℂ 2 μ))
      filter_upwards [he.filter_mono (ae_mono hρ)] with z hz
      change star (((g : Lp ℂ 2 μ) + h) z.1) * k z.1 z.2 * f.val z.2 = _
      change ((g : Lp ℂ 2 μ) + h) z.1 = g.val z.1 + h.val z.1 at hz
      simp only [kernelPair]
      rw [hz, star_add]
      ring)
    (by
      intro c g f
      rw [← integral_smul]
      apply integral_congr_ae
      have he := (Measure.quasiMeasurePreserving_fst (ν := μ)).ae_eq_comp
        (Lp.coeFn_smul c (g : Lp ℂ 2 μ))
      filter_upwards [he.filter_mono (ae_mono hρ)] with z hz
      change star ((c • (g : Lp ℂ 2 μ)) z.1) * k z.1 z.2 * f.val z.2 = _
      change (c • (g : Lp ℂ 2 μ)) z.1 = c * g.val z.1 at hz
      simp only [kernelPair, smul_eq_mul, starRingEnd_apply]
      rw [hz, star_mul]
      ring)
    (by
      intro g f h
      rw [← integral_add (hi f g) (hi h g)]
      apply integral_congr_ae
      have he := (Measure.quasiMeasurePreserving_snd (μ := μ)).ae_eq_comp
        (Lp.coeFn_add (f : Lp ℂ 2 μ) (h : Lp ℂ 2 μ))
      filter_upwards [he.filter_mono (ae_mono hρ)] with z hz
      change star (g.val z.1) * k z.1 z.2 * (((f : Lp ℂ 2 μ) + h) z.2) = _
      change ((f : Lp ℂ 2 μ) + h) z.2 = f.val z.2 + h.val z.2 at hz
      simp only [kernelPair]
      rw [hz]
      ring)
    (by
      intro c g f
      rw [← integral_smul]
      apply integral_congr_ae
      have he := (Measure.quasiMeasurePreserving_snd (μ := μ)).ae_eq_comp
        (Lp.coeFn_smul c (f : Lp ℂ 2 μ))
      filter_upwards [he.filter_mono (ae_mono hρ)] with z hz
      change star (g.val z.1) * k z.1 z.2 * ((c • (f : Lp ℂ 2 μ)) z.2) = _
      change (c • (f : Lp ℂ 2 μ)) z.2 = c * f.val z.2 at hz
      simp only [kernelPair, smul_eq_mul, RingHom.id_apply]
      rw [hz]
      ring)

theorem exists_truncated_form (S : Submodule ℂ (Lp ℂ 2 μ)) (k : X → X → ℂ)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ x y, ‖k x y‖ ≤ C)
    (hi : ∀ f g : S, Integrable (kernelPair μ k f g) (μ.prod μ))
    (s : Set X) (hs : MeasurableSet s) (hfin : μ s ≠ ∞) :
    ∃ B : S →L⋆[ℂ] S →L[ℂ] ℂ, ∀ g f : S,
      B g f = ∫ z, kernelPair μ k f g z ∂((μ.restrict s).prod (μ.restrict s)) := by
  let ν := μ.restrict s
  let ρ := ν.prod ν
  have hρ : ρ ≤ μ.prod μ := by
    dsimp [ρ, ν]
    rw [Measure.prod_restrict]
    exact Measure.restrict_le_self
  let A := ‖indicatorConstLp 2 hs hfin (1 : ℝ)‖
  let F := kernelFormLinear S k ρ hρ (fun f g => (hi f g).mono_measure hρ)
  refine ⟨F.mkContinuous₂ (C*A^2) ?_, fun _ _ => rfl⟩
  intro g f
  have hgi : Integrable (fun x => ‖(g : Lp ℂ 2 μ) x‖) ν :=
    (integrableOn_Lp_of_measure_ne_top (g : Lp ℂ 2 μ) (by norm_num) hfin).norm
  have hfi : Integrable (fun x => ‖(f : Lp ℂ 2 μ) x‖) ν :=
    (integrableOn_Lp_of_measure_ne_top (f : Lp ℂ 2 μ) (by norm_num) hfin).norm
  have hm : Integrable (fun z : X × X => C *
      (‖(g : Lp ℂ 2 μ) z.1‖ * ‖(f : Lp ℂ 2 μ) z.2‖)) ρ :=
    (hgi.mul_prod hfi).const_mul C
  change ‖∫ z, kernelPair μ k f g z ∂ρ‖ ≤ _
  calc
    _ ≤ ∫ z, C * (‖(g : Lp ℂ 2 μ) z.1‖ * ‖(f : Lp ℂ 2 μ) z.2‖) ∂ρ := by
      apply norm_integral_le_of_norm_le hm
      apply Eventually.of_forall
      intro z
      simp only [kernelPair, norm_mul, norm_star]
      calc
        _ ≤ ‖(g : Lp ℂ 2 μ) z.1‖ * C * ‖(f : Lp ℂ 2 μ) z.2‖ := by
          gcongr
          exact hb z.1 z.2
        _ = _ := by ring
    _ = C * ((∫ x in s, ‖(g : Lp ℂ 2 μ) x‖ ∂μ) *
        (∫ x in s, ‖(f : Lp ℂ 2 μ) x‖ ∂μ)) := by
      rw [integral_const_mul]
      exact congrArg (fun r : ℝ => C*r)
        (integral_prod_mul (μ := μ.restrict s) (ν := μ.restrict s)
          (fun x => ‖(g : Lp ℂ 2 μ) x‖) (fun x => ‖(f : Lp ℂ 2 μ) x‖))
    _ ≤ C * ((A * ‖g‖) * (A * ‖f‖)) := by
      gcongr
      · exact setIntegral_norm_le s hs hfin (g : Lp ℂ 2 μ)
      · exact setIntegral_norm_le s hs hfin (f : Lp ℂ 2 μ)
    _ = (C*A^2) * ‖g‖ * ‖f‖ := by ring

end SFLean.Full.W.UFK11S
