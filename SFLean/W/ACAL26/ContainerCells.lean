module

public import SFLean.W.ACAL26.Sums
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.ACAL26
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

lemma euclideanLaw_eq_volume : euclideanLaw = (MeasureSpace.volume : Measure Point) := by
  change Measure.pi (fun _ : Fin 3 => (MeasureSpace.volume : Measure ℝ)) = _
  exact MeasureTheory.volume_pi.symm

lemma euclidean_integrable_sub (f : Point → ℝ) (hf : Integrable f euclideanLaw) (v : Point) :
    Integrable (fun x => f (x-v)) euclideanLaw := by
  rw [euclideanLaw_eq_volume] at hf ⊢
  exact hf.comp_sub_right v

lemma euclidean_integral_sub (f : Point → ℝ) (v : Point) :
    (∫ x, f (x-v) ∂euclideanLaw) = ∫ x, f x ∂euclideanLaw := by
  rw [euclideanLaw_eq_volume]
  exact integral_sub_right_eq_self f v

lemma compact_square_integrable (f : Point → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) : Integrable (fun x => f x ^ 2) euclideanLaw := by
  rw [euclideanLaw_eq_volume]
  have hc2 : HasCompactSupport (fun x => f x ^ 2) :=
    hc.comp_left (g := fun t : ℝ => t^2) (by norm_num)
  have hf2 : Continuous (fun x => f x ^ 2) := hf.pow 2
  exact hf2.integrable_of_hasCompactSupport hc2

lemma compact_gradient_integrable (f : Point → ℝ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f) (hc : HasCompactSupport f) :
    Integrable (spatialGradient f) euclideanLaw := by
  change Integrable (fun x => spatialGradient f x) euclideanLaw
  simp only [spatialGradient, Real.norm_eq_abs, sq_abs]
  apply integrable_finsetSum
  intro c hc'
  have hd : Continuous (fun x => fderiv ℝ f x (Pi.single c 1)) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  exact compact_square_integrable _ hd (hc.fderiv_apply ℝ (Pi.single c 1))

lemma container_cell_orbitals : ∃ B E : ℝ, 0 < B ∧ 0 < E ∧
    ∀ U : Set Point, ∀ v : Site, interiorSites (.container U) {v} →
    ∃ w : Orbital, orbitalValid (.container U) w ∧
      tsupport w.value ⊆ centralRegion (.container U) {v} (1/8) ∧
      w.bound ≤ B ∧ w.cost ≤ E := by
  let b : ContDiffBump (0 : Point) := ⟨1/64, 1/32, by norm_num, by norm_num⟩
  have hbs : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (b : Point → ℝ) := b.contDiff
  have hbi : Integrable (fun x : Point => b x ^ 2) euclideanLaw :=
    compact_square_integrable b hbs.continuous b.hasCompactSupport
  let m : ℝ := ∫ x : Point, b x ^ 2 ∂euclideanLaw
  have hm : 0 < m := by
    dsimp [m]
    rw [euclideanLaw_eq_volume]
    have hbi' : Integrable (fun x : Point => b x ^ 2) (MeasureSpace.volume : Measure Point) := by
      rw [← euclideanLaw_eq_volume]
      exact hbi
    apply integral_pos_of_integrable_nonneg_nonzero (hbs.continuous.pow 2) hbi'
      (fun x => sq_nonneg _) (x := (0 : Point))
    have hb0 : b (0 : Point) = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [hb0]
  let a : ℝ := (Real.sqrt m)⁻¹
  have ha : a ^ 2 = m⁻¹ := by dsimp [a]; rw [inv_pow, Real.sq_sqrt hm.le]
  have hgi := compact_gradient_integrable b hbs b.hasCompactSupport
  let D : ℝ := ∫ x, spatialGradient b x ∂euclideanLaw
  have hD : 0 ≤ D := integral_nonneg (fun x => Finset.sum_nonneg (fun c hc => sq_nonneg _))
  refine ⟨m⁻¹, m⁻¹ * D + 1, inv_pos.mpr hm, by positivity, ?_⟩
  intro U v hv
  let f : Point → ℝ := fun x => b (x - sitePoint v)
  have hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f :=
    hbs.comp (contDiff_id.sub contDiff_const)
  have hfn (x : Point) (hx : x ∈ tsupport f) : ‖x - sitePoint v‖ ≤ 1/32 := by
    have hh : x - sitePoint v ∈ tsupport (b : Point → ℝ) :=
      tsupport_comp_subset_preimage b (continuous_id.sub continuous_const) hx
    rw [b.tsupport_eq] at hh
    simpa only [Metric.mem_closedBall, dist_zero_right] using hh
  have hfc : HasCompactSupport f := by
    apply (isCompact_closedBall (sitePoint v) (1/32 : ℝ)).of_isClosed_subset (isClosed_tsupport f)
    intro x hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hfn x hx
  have hfs (x : Point) (hx : x ∈ tsupport f) :
      ∀ c, |x c - (v c : ℝ)| ≤ 1/32 := fun c =>
    (norm_le_pi_norm (x - sitePoint v) c).trans (hfn x hx)
  have hfi : Integrable (fun x => f x ^ 2) euclideanLaw :=
    euclidean_integrable_sub (fun x : Point => b x ^ 2) hbi (sitePoint v)
  have hfm : (∫ x, f x ^ 2 ∂euclideanLaw) = m :=
    euclidean_integral_sub (fun x : Point => b x ^ 2) (sitePoint v)
  have hfg (x : Point) : spatialGradient f x = spatialGradient b (x - sitePoint v) := by
    simp only [spatialGradient, f, fderiv_comp_sub]
  have hgf : Integrable (spatialGradient f) euclideanLaw := by
    change Integrable (fun x => spatialGradient f x) euclideanLaw
    simp_rw [hfg]
    exact euclidean_integrable_sub (spatialGradient b) hgi (sitePoint v)
  have hgm : (∫ x, spatialGradient f x ∂euclideanLaw) = D := by
    simp_rw [hfg]
    exact euclidean_integral_sub (spatialGradient b) (sitePoint v)
  let w : Orbital := ⟨fun x => a * f x, m⁻¹, m⁻¹ * D⟩
  have hws : tsupport w.value ⊆ tsupport f := tsupport_mul_subset_right
  have hwg (x : Point) : orbitalGradient w x = a^2 * spatialGradient f x :=
    spatialGradient_const_mul a f (hf.differentiable (by simp)) x
  refine ⟨w, ?_, ?_, le_rfl, by dsimp [w]; linarith⟩
  · refine ⟨contDiff_const.mul hf, ⟨hfc.mul_left, ?_⟩, ?_, ?_, inv_nonneg.mpr hm.le, ?_, ?_, ?_⟩
    · intro x hx
      exact hv.2 v (by simp) x (fun c => (hfs x (hws hx) c).trans (by norm_num))
    · change Integrable (fun x => (a * f x)^2) euclideanLaw
      simp_rw [mul_pow]
      exact hfi.const_mul _
    · change (∫ x, (a * f x)^2 ∂euclideanLaw) = 1
      simp_rw [mul_pow]
      rw [integral_const_mul, ha, hfm, inv_mul_cancel₀ hm.ne']
    · intro x
      change (a * f x)^2 ≤ m⁻¹
      rw [mul_pow, ha]
      have hb : f x ^ 2 ≤ 1 := by
        have h0 := b.nonneg' (x - sitePoint v)
        have h1 := (b.le_one : b (x - sitePoint v) ≤ 1)
        dsimp [f]
        nlinarith
      exact mul_le_of_le_one_right (inv_nonneg.mpr hm.le) hb
    · change Integrable (fun x => orbitalGradient w x) euclideanLaw
      simp_rw [hwg]
      exact hgf.const_mul _
    · change (∫ x, orbitalGradient w x ∂euclideanLaw) ≤ m⁻¹ * D
      simp_rw [hwg]
      rw [integral_const_mul, ha, hgm]
  · intro x hx
    refine ⟨v, by simp, fun c => ?_⟩
    change |x c - (v c : ℝ)| < 1/8
    exact (hfs x (hws hx) c).trans_lt (by norm_num)

end SFLean.Full.W.ACAL26
