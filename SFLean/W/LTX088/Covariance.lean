module

public import SFLean.Full.Torus.UpstreamContracts
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LTX088

open SFLean.Full.Defs.Paths

theorem normalizedLaw_eq_scaledLaw (N : ℕ) (L : Length) (a ρ : ℝ)
    (T : SFLean.Full.Operators.Temperature) (hρ : 0 < ρ)
    (hW : Measurable (winding N L)) :
    SFLean.Full.Torus.normalizedLaw N L.val a T.val ρ =
      SFLean.Full.Winding.scaledLaw N L a ⟨T.val⁻¹, inv_pos.mpr T.property⟩
        (Real.sqrt (T.val⁻¹ * ρ * L.val))⁻¹ := by
  unfold SFLean.Full.Torus.normalizedLaw SFLean.Full.Torus.physicalLaw
  rw [dite_eq_left ⟨L.property, T.property⟩]
  rw [Measure.map_map (by fun_prop) hW]
  congr 1
  funext x
  simp only [Function.comp_apply, SFLean.Full.Winding.scaledWinding, one_div,
    Real.sqrt_eq_rpow]
  rw [Real.rpow_neg (mul_nonneg
    (mul_nonneg (inv_pos.mpr T.property).le hρ.le) L.property.le)]

theorem public_scaledLaw_eq (N : ℕ) (L : Length) (a ρ : ℝ)
    (T : SFLean.Full.Operators.Temperature) :
    SFLean.Full.Challenge.Stiffness.scaledWindingLaw N L a T ρ =
      SFLean.Full.Winding.scaledLaw N L a ⟨T.val⁻¹, inv_pos.mpr T.property⟩
        (Real.sqrt (T.val⁻¹ * ρ * L.val))⁻¹ := rfl

theorem temperatureThreshold_eq (α0 a ρ : ℝ) :
    SFLean.Full.Challenge.Stiffness.temperatureThreshold α0 a ρ =
      SFLean.Full.Torus.Tstar α0 a ρ := by
  unfold SFLean.Full.Challenge.Stiffness.temperatureThreshold
    SFLean.Full.Challenge.Stiffness.densityScale SFLean.Full.Torus.Tstar
    SFLean.Skeleton.Tstar SFLean.Skeleton.Drho SFLean.Skeleton.kappaT
  ring

theorem scaledLaw_neg_invariant
    (hwind : SFLean.Full.Winding.ThmIdSubgaussianStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) (r : ℝ)
    (hstd : SFLean.Full.Winding.Std N L a) :
    (SFLean.Full.Winding.scaledLaw N L a β r).map (fun x => -x) =
      SFLean.Full.Winding.scaledLaw N L a β r := by
  obtain ⟨hreg, _, _, hsym, _⟩ := hwind N L a β hstd
  have hW := hreg.2.2.2.1
  have hsm : Measurable (fun x : R3 => r • x) := by fun_prop
  have hneg : (SFLean.Full.Winding.windingLaw N L a β).map (fun x => -x) =
      SFLean.Full.Winding.windingLaw N L a β := by
    have h := hsym.1 (1, fun _ => true)
    have he : SFLean.Full.Winding.signedAction (1, fun _ => true) =
        (fun x : R3 => -x) := by
      funext x
      ext i
      simp [SFLean.Full.Winding.signedAction]
    rwa [he] at h
  have hlaw : SFLean.Full.Winding.scaledLaw N L a β r =
      (SFLean.Full.Winding.windingLaw N L a β).map (fun x => r • x) := by
    rw [SFLean.Full.Winding.windingLaw, Measure.map_map hsm hW]
    rfl
  rw [hlaw]
  calc
    _ = ((SFLean.Full.Winding.windingLaw N L a β).map (fun x => -x)).map
        (fun x => r • x) := by
      rw [Measure.map_map measurable_neg hsm, Measure.map_map hsm measurable_neg]
      congr 1
      funext x
      simp
    _ = _ := by rw [hneg]

theorem weak_limit_neg_invariant (μ : ℕ → Measure R3) (ν : Measure R3)
    (hν : IsProbabilityMeasure ν)
    (hsym : ∀ᶠ k in atTop, (μ k).map (fun x => -x) = μ k)
    (hconv : SFLean.Full.Winding.weaklyConverges μ ν) :
    ν.map (fun x => -x) = ν := by
  let := hν
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : BoundedContinuousFunction R3 ℝ :=
    f.compContinuous ⟨fun x => -x, continuous_neg⟩
  have heq : ∀ᶠ k in atTop, (∫ x, g x ∂μ k) = ∫ x, f x ∂μ k := by
    filter_upwards [hsym] with k hk
    change (∫ x, f (-x) ∂μ k) = _
    rw [← integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable, hk]
  have ht := (hconv g).congr' heq
  rw [integral_map measurable_neg.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_nhds_unique ht (hconv f)

theorem integral_eq_zero_of_neg_invariant (ν : Measure R3)
    (hsym : ν.map (fun x => -x) = ν) : (∫ x, x ∂ν) = 0 := by
  have h : -(∫ x, x ∂ν) = ∫ x, x ∂ν := by
    calc
      _ = ∫ x, -x ∂ν := by rw [integral_neg]
      _ = ∫ x, x ∂ν.map (fun x => -x) :=
        (integral_map measurable_neg.aemeasurable aestronglyMeasurable_id).symm
      _ = _ := by rw [hsym]
  ext i
  have hi := congrArg (fun x : R3 => x i) h
  change -((∫ x, x ∂ν) i) = (∫ x, x ∂ν) i at hi
  change (∫ x, x ∂ν) i = 0
  linarith

theorem memLp_id_of_directions (ν : Measure R3)
    (h : ∀ u : R3, MemLp (fun x : R3 => inner ℝ u x) 2 ν) :
    MemLp (id : R3 → R3) 2 ν := by
  apply MemLp.of_eval_piLp
  intro i
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, id_eq] using
    h (EuclideanSpace.single i 1)

theorem rayleigh_covariance_eq_variance (ν : Measure R3) [IsFiniteMeasure ν]
    (hLp : MemLp (id : R3 → R3) 2 ν) (u : R3) :
    rayleigh (covariance ν id) u =
      ProbabilityTheory.variance (fun x : R3 => inner ℝ u x) ν := by
  have heq : (fun x : R3 => inner ℝ u x) = fun x => ∑ i, u i * x i := by
    funext x
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hterm (i : Fin 3) : MemLp (fun x : R3 => u i * x i) 2 ν :=
    (hLp.eval_piLp i).const_mul _
  rw [← ProbabilityTheory.covariance_self (by fun_prop), heq,
    ProbabilityTheory.covariance_fun_sum_fun_sum hterm hterm]
  unfold rayleigh covariance
  simp_rw [ProbabilityTheory.covariance_const_mul_left,
    ProbabilityTheory.covariance_const_mul_right]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [id_eq]
  ring

theorem scaledLaw_variance_upper
    (hwind : SFLean.Full.Winding.ThmIdSubgaussianStatement)
    (N : ℕ) (L : Length) (a ρ : ℝ) (β : Duration) (hρ : 0 < ρ)
    (hstd : SFLean.Full.Winding.Std N L a) (u : R3) :
    ProbabilityTheory.variance (fun x : R3 => inner ℝ u x)
      (SFLean.Full.Winding.scaledLaw N L a β
        (Real.sqrt (β.val * ρ * L.val))⁻¹) ≤
      2 * (SFLean.Full.Torus.density N L.val / ρ) * ‖u‖^2 := by
  obtain ⟨hreg, _, _, _, hvar⟩ := hwind N L a β hstd
  have hW := hreg.2.2.2.1
  have hscaled : Measurable (SFLean.Full.Winding.scaledWinding N L
      (Real.sqrt (β.val * ρ * L.val))⁻¹) := by
    unfold SFLean.Full.Winding.scaledWinding
    exact (measurable_const : Measurable (fun _ : Sample N L =>
      (Real.sqrt (β.val * ρ * L.val))⁻¹)).smul hW
  unfold SFLean.Full.Winding.scaledLaw
  rw [ProbabilityTheory.variance_map (by fun_prop) hscaled.aemeasurable]
  change ProbabilityTheory.variance
    (fun s => inner ℝ u ((Real.sqrt (β.val * ρ * L.val))⁻¹ • winding N L s))
    (bose N L a β) ≤ _
  simp_rw [real_inner_smul_right]
  rw [ProbabilityTheory.variance_const_mul]
  have hb := mul_le_mul_of_nonneg_left (hvar u).2
    (sq_nonneg ((Real.sqrt (β.val * ρ * L.val))⁻¹))
  have hc : (Real.sqrt (β.val * ρ * L.val))⁻¹ ^ 2 *
      SFLean.Full.Winding.sigmaSq N L β =
      2 * (SFLean.Full.Torus.density N L.val / ρ) := by
    unfold SFLean.Full.Winding.sigmaSq SFLean.Full.Torus.density
    rw [inv_pow, Real.sq_sqrt (mul_nonneg
      (mul_nonneg β.property.le hρ.le) L.property.le)]
    field_simp [β.property.ne', hρ.ne', L.property.ne']
  convert hb using 1 <;> first | (simp only [← mul_assoc, hc]) | rfl

theorem standard_of_configurationNonempty (N : ℕ) (L : Length) (a : ℝ)
    (hN : 0 < N) (ha : 0 < a)
    (hcfg : SFLean.Full.Torus.configurationNonempty N L.val a) :
    SFLean.Full.Winding.Std N L a := by
  obtain ⟨hL, hcfg⟩ := hcfg
  exact ⟨hN, ha, hcfg⟩

theorem PublicCovarianceBridgeStatement_holds :
    SFLean.Full.Torus.PublicCovarianceBridgeStatement := by
  intro hwind hweak α0 c0 c1 he hlower a ρ ha hρ hsmall T htemp N L hpos hN hL hden
    φ hφ ν hν hconv
  let := hν
  have hseq : SFLean.Full.Torus.Thermodynamic N (fun k => (L k).val) ρ := by
    refine ⟨tendsto_natCast_atTop_atTop.comp hN, hL, ?_⟩
    simpa only [SFLean.Skeleton.density, SFLean.Skeleton.Domain.unitSize, mul_one]
      using hden
  have hwindow : T.val < SFLean.Full.Torus.Tstar α0 a ρ := by
    rwa [temperatureThreshold_eq] at htemp
  have hev := he a ρ ha hρ hsmall T.val T.property hwindow N (fun k => (L k).val) hseq
  have hstd : ∀ᶠ k in atTop, SFLean.Full.Winding.Std (N k) (L k) a := by
    filter_upwards [hev] with k hk
    exact standard_of_configurationNonempty (N k) (L k) a (hpos k) ha hk.2.2.1
  have hstdφ := hφ.tendsto_atTop.eventually hstd
  have hlaw : ∀ᶠ k in atTop,
      SFLean.Full.Torus.normalizedLaw (N (φ k)) (L (φ k)).val a T.val ρ =
        SFLean.Full.Challenge.Stiffness.scaledWindingLaw (N (φ k)) (L (φ k)) a T ρ := by
    filter_upwards [hstdφ] with k hk
    rw [public_scaledLaw_eq]
    exact normalizedLaw_eq_scaledLaw _ _ _ _ T hρ
      (hwind _ _ _ ⟨T.val⁻¹, inv_pos.mpr T.property⟩ hk).1.2.2.2.1
  have hconv' : SFLean.Full.Winding.weaklyConverges
      (fun k => SFLean.Full.Torus.normalizedLaw (N (φ k)) (L (φ k)).val a T.val ρ) ν := by
    intro f
    apply ((hconv f).2.2).congr'
    filter_upwards [hlaw] with k hk
    rw [hk]
  have hlow := hlower a ρ ha hρ hsmall T.val T.property hwindow N
    (fun k => (L k).val) hseq φ ν hφ hν hconv'
  have hLp : MemLp (id : R3 → R3) 2 ν :=
    memLp_id_of_directions ν (fun u => (hlow u).1)
  have hsym : ∀ᶠ k in atTop,
      (SFLean.Full.Challenge.Stiffness.scaledWindingLaw
        (N (φ k)) (L (φ k)) a T ρ).map (fun x => -x) =
      SFLean.Full.Challenge.Stiffness.scaledWindingLaw (N (φ k)) (L (φ k)) a T ρ := by
    filter_upwards [hstdφ] with k hk
    rw [public_scaledLaw_eq]
    exact scaledLaw_neg_invariant hwind _ _ _ _ _ hk
  have hsymν := weak_limit_neg_invariant _ ν hν hsym (fun f => (hconv f).2.2)
  have hfinite := hweak a T.val ρ ha T.property hρ N (fun k => (L k).val) hseq
    (hev.mono fun _ hk => ⟨hk.2.1, hk.1, hk.2.2.1⟩) φ ν hφ hν hconv'
  refine ⟨hLp.integrable (by norm_num), hLp, integral_eq_zero_of_neg_invariant ν hsymν, ?_⟩
  intro u
  change 2*c1*(ρ*a^3)^(3/8 : ℝ)*‖u‖^2 ≤ rayleigh (covariance ν id) u ∧
    rayleigh (covariance ν id) u ≤ 2*‖u‖^2
  rw [rayleigh_covariance_eq_variance ν hLp u]
  refine ⟨(hlow u).2, ?_⟩
  have hratio : Tendsto
      (fun k => SFLean.Full.Torus.density (N (φ k)) (L (φ k)).val / ρ) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, div_self hρ.ne'] using
      ((SFLean.Full.Torus.thermodynamic_density hseq).comp hφ.tendsto_atTop).div_const ρ
  have hbound : Tendsto
      (fun k => 2 * (SFLean.Full.Torus.density (N (φ k)) (L (φ k)).val / ρ) * ‖u‖^2)
      atTop (𝓝 (2 * ‖u‖^2)) := by
    simpa only [mul_one] using (hratio.const_mul 2).mul_const (‖u‖^2)
  apply le_of_tendsto_of_tendsto (hfinite u).2 hbound
  filter_upwards [hstdφ] with k hk
  rw [normalizedLaw_eq_scaledLaw _ _ _ _ T hρ
    (hwind _ _ _ ⟨T.val⁻¹, inv_pos.mpr T.property⟩ hk).1.2.2.2.1]
  exact scaledLaw_variance_upper hwind _ _ _ _
    ⟨T.val⁻¹, inv_pos.mpr T.property⟩ hρ hk u

end SFLean.Full.W.LTX088
