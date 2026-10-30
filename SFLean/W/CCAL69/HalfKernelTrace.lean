module

public import SFLean.Full.Contrib.CCAL69.TraceData

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CCAL69
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.CCAL69

theorem rawRow_ae (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X : Config (n+1))
    (hr : MemLp (fun Y => (halfKernel p h n W X Y : ℂ)) 2
      (configLaw p.geometry (n+1))) :
    rawRow p h n W X =ᵐ[configLaw p.geometry (n+1)]
      fun Y => (halfKernel p h n W X Y : ℂ) := by
  simpa only [rawRow, dite_eq_left hr] using hr.coeFn_toLp

theorem inner_rawRow (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ) (X Y : Config (n+1))
    (hX : MemLp (fun Z => (halfKernel p h n W X Z : ℂ)) 2
      (configLaw p.geometry (n+1)))
    (hY : MemLp (fun Z => (halfKernel p h n W Y Z : ℂ)) 2
      (configLaw p.geometry (n+1)))
    (hs : ∀ᵐ Z ∂configLaw p.geometry (n+1),
      halfKernel p h n W Y Z = halfKernel p h n W Z Y) :
    Integrable (fun Z => halfKernel p h n W X Z * halfKernel p h n W Z Y)
      (configLaw p.geometry (n+1)) ∧
    (inner ℂ (rawRow p h n W X) (rawRow p h n W Y)).re =
      splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X Y := by
  have he : (fun Z => (inner ℂ (rawRow p h n W X Z) (rawRow p h n W Y Z)).re)
      =ᵐ[configLaw p.geometry (n+1)]
        fun Z => halfKernel p h n W X Z * halfKernel p h n W Z Y := by
    filter_upwards [rawRow_ae p h n W X hX, rawRow_ae p h n W Y hY, hs]
      with Z hx hy hz
    simp [hx, hy, hz, RCLike.inner_apply, mul_comm]
  have hi := (L2.integrable_inner (𝕜 := ℂ) (rawRow p h n W X) (rawRow p h n W Y)).re
  refine ⟨hi.congr he, ?_⟩
  change RCLike.re (inner ℂ (rawRow p h n W X) (rawRow p h n W Y)) =
    ∫ Z, halfKernel p h n W X Z * halfKernel p h n W Z Y
    ∂configLaw p.geometry (n+1)
  rw [L2.inner_def, ← integral_re
    (L2.integrable_inner (𝕜 := ℂ) (rawRow p h n W X) (rawRow p h n W Y))]
  exact integral_congr_ae he

theorem projection_norm_sq_sum (g : Geometry) (n : ℕ) (u : Scalar g (n+1)) :
    ‖oldProjection g n u‖ ^ 2 = (n.factorial : ℝ)⁻¹ *
      ∑ π : Equiv.Perm (Fin n), (inner ℂ u (oldPullback g π⁻¹ u)).re := by
  rw [oldProjection_norm_sq, oldProjection_apply, inner_smul_right, inner_sum]
  have hs := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun π => inner ℂ u (oldPullback g π u))
  rw [← hs]
  have hc : (n.factorial : ℂ)⁻¹ = ((n.factorial : ℝ)⁻¹ : ℂ) := by simp
  rw [hc]
  simp

theorem projected_norm_sq_ae (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ)
    (hr : ∀ᵐ X ∂configLaw p.geometry (n+1),
      MemLp (fun Y => (halfKernel p h n W X Y : ℂ)) 2
        (configLaw p.geometry (n+1)))
    (hs : ∀ᵐ X ∂configLaw p.geometry (n+1), ∀ᵐ Y ∂configLaw p.geometry (n+1),
      halfKernel p h n W X Y = halfKernel p h n W Y X)
    (hc : ∀ π : Equiv.Perm (Fin n), ∀ᵐ X ∂configLaw p.geometry (n+1),
      rawRow p h n W (oldConfig π X) =
        oldPullback p.geometry π⁻¹ (rawRow p h n W X)) :
    ∀ᵐ X ∂configLaw p.geometry (n+1),
      ‖projectedRow p h n W X‖ ^ 2 = (n.factorial : ℝ)⁻¹ *
        ∑ π : Equiv.Perm (Fin n),
          splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X) := by
  have hrp : ∀ᵐ X ∂configLaw p.geometry (n+1), ∀ π : Equiv.Perm (Fin n),
      MemLp (fun Y => (halfKernel p h n W (oldConfig π X) Y : ℂ)) 2
        (configLaw p.geometry (n+1)) :=
    ae_all_iff.mpr (fun π =>
      (oldConfig_preserving p.geometry π).quasiMeasurePreserving.tendsto_ae.eventually hr)
  have hsp : ∀ᵐ X ∂configLaw p.geometry (n+1), ∀ π : Equiv.Perm (Fin n),
      ∀ᵐ Y ∂configLaw p.geometry (n+1),
        halfKernel p h n W (oldConfig π X) Y = halfKernel p h n W Y (oldConfig π X) :=
    ae_all_iff.mpr (fun π =>
      (oldConfig_preserving p.geometry π).quasiMeasurePreserving.tendsto_ae.eventually hs)
  filter_upwards [hr, hrp, hsp, ae_all_iff.mpr hc] with X hX hXp hsp hcp
  rw [projectedRow, projection_norm_sq_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  rw [← hcp π]
  exact (inner_rawRow p h n W X (oldConfig π X) hX (hXp π) (hsp π)).2

theorem split_nonneg_ae (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ)
    (hs : ∀ᵐ X ∂configLaw p.geometry (n+1), ∀ᵐ Y ∂configLaw p.geometry (n+1),
      halfKernel p h n W X Y = halfKernel p h n W Y X)
    (hn : ∀ᵐ X ∂configLaw p.geometry (n+1), ∀ᵐ Y ∂configLaw p.geometry (n+1),
      0 ≤ halfKernel p h n W X Y) (π : Equiv.Perm (Fin n)) :
    ∀ᵐ X ∂configLaw p.geometry (n+1),
      0 ≤ splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X) := by
  filter_upwards [hn,
    (oldConfig_preserving p.geometry π).quasiMeasurePreserving.tendsto_ae.eventually hs,
    (oldConfig_preserving p.geometry π).quasiMeasurePreserving.tendsto_ae.eventually hn]
    with X hX hsπ hnπ
  apply integral_nonneg_of_ae
  filter_upwards [hX, hsπ, hnπ] with Z hz hsZ hnZ
  change 0 ≤ halfKernel p h n W X Z * halfKernel p h n W Z (oldConfig π X)
  rw [← hsZ]
  exact mul_nonneg hz hnZ

theorem split_diagonal_measurable (p : Parameters) (h : HeatKernelData p.geometry)
    (n : ℕ) (W : Point → ℝ)
    (hm : Measurable (Function.uncurry (halfKernel p h n W)))
    (π : Equiv.Perm (Fin n)) :
    Measurable (fun X =>
      splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X)) := by
  let _ := SFLean.Full.W.THW079.configLaw_sigmaFinite p.geometry (n+1)
  have h1 : Measurable (fun Z : Config (n+1) × Config (n+1) =>
      halfKernel p h n W Z.1 Z.2) := hm
  have h2 : Measurable (fun Z : Config (n+1) × Config (n+1) =>
      halfKernel p h n W Z.2 (oldConfig π Z.1)) :=
    hm.comp (measurable_snd.prodMk ((oldConfig_preserving p.geometry π).measurable.comp
      measurable_fst))
  exact (h1.mul h2).stronglyMeasurable.integral_prod_right'.measurable

theorem permutation_trace_eq_projected_norm (p : Parameters)
    (h : HeatKernelData p.geometry) (n : ℕ) (W : Point → ℝ)
    (hm : Measurable (Function.uncurry (halfKernel p h n W)))
    (hr : ∀ᵐ X ∂configLaw p.geometry (n+1),
      MemLp (fun Y => (halfKernel p h n W X Y : ℂ)) 2
        (configLaw p.geometry (n+1)))
    (hs : ∀ᵐ X ∂configLaw p.geometry (n+1), ∀ᵐ Y ∂configLaw p.geometry (n+1),
      halfKernel p h n W X Y = halfKernel p h n W Y X)
    (hn : ∀ᵐ X ∂configLaw p.geometry (n+1), ∀ᵐ Y ∂configLaw p.geometry (n+1),
      0 ≤ halfKernel p h n W X Y)
    (hc : ∀ π : Equiv.Perm (Fin n), ∀ᵐ X ∂configLaw p.geometry (n+1),
      rawRow p h n W (oldConfig π X) =
        oldPullback p.geometry π⁻¹ (rawRow p h n W X)) :
    ENNReal.ofReal ((n.factorial : ℝ)⁻¹) *
      ∑ π : Equiv.Perm (Fin n), ∫⁻ X : Config (n+1), ENNReal.ofReal
        (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X))
        ∂configLaw p.geometry (n+1) =
      ∫⁻ X, ENNReal.ofReal (‖projectedRow p h n W X‖ ^ 2)
        ∂configLaw p.geometry (n+1) := by
  have hsq := projected_norm_sq_ae p h n W hr hs hc
  have hnn := ae_all_iff.mpr (split_nonneg_ae p h n W hs hn)
  calc
    _ = ∫⁻ X, ENNReal.ofReal ((n.factorial : ℝ)⁻¹) *
        ∑ π : Equiv.Perm (Fin n), ENNReal.ofReal
          (splitKernel p.geometry h (radius p) (n+1) W p.T⁻¹ X (oldConfig π X))
          ∂configLaw p.geometry (n+1) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_finsetSum _ (fun π _ => (split_diagonal_measurable p h n W hm π).ennreal_ofReal)]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hsq, hnn] with X hX hnX
      rw [hX, ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
        ENNReal.ofReal_sum_of_nonneg (fun π _ => hnX π)]

end SFLean.Full.W.CCAL69
