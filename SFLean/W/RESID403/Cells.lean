module

public import SFLean.Full.Contrib.RESID403.Extension

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ContDiff BigOperators

namespace SFLean.Full.W.RESID403
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID309 SFLean.Full.Contrib.RESID403
open SFLean.Full.W.OPW020 SFLean.Full.W.MGX122

/-- The native extension, once available, yields the full quantitative cell estimate. -/
theorem NativeCellEstimateStatement_of_extension
    (hext : NativeEuclideanExtensionStatement) :
    SFLean.Full.Contrib.RESID4.NativeCellEstimateStatement := by
  classical
  intro a ha σ
  obtain ⟨R, K, hR, hK, T, hT⟩ := hext a ha σ
  have hN : 0 < a.q.N := ha.2.1.2.1
  let : NeZero (3 * a.q.N) := ⟨by omega⟩
  refine ⟨4 * R ^ 2 * K + 1, by positivity, ?_⟩
  intro n hn
  let e : Fin (n ^ (3 * a.q.N)) ≃ (Fin (3 * a.q.N) → Fin n) :=
    (finCongr (by simp)).trans (Fintype.equivFin _).symm
  let w : ℝ := R ^ (3 * a.q.N) * (2 / (n : ℝ)) ^ (3 * a.q.N)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  let P : SectorJet (d := 3) a.geometry σ →L[ℂ] SectorSpace a.geometry σ :=
    PiLp.proj (𝕜 := ℂ) 2 (fun _ => SectorSpace a.geometry σ) none
  let F : SectorJet (d := 3) a.geometry σ →L[ℂ]
      (Fin (n ^ (3 * a.q.N)) → ℂ) :=
    ContinuousLinearMap.pi (fun i =>
      (Real.sqrt w : ℂ) • ((cellAverage R n (e i)).comp (T.comp P)))
  refine ⟨F, ?_⟩
  intro z hz
  obtain ⟨f, hfd, hfs, hf, hg, hTf, hnorm, hgrad⟩ := hT z hz
  have hb := complex_scaled_cell_bound hR hn f hfd hfs hf hg
  have hsum : (∑ j, ‖F z j‖ ^ 2) =
      R ^ (3 * a.q.N) * ∑ k : Fin (3 * a.q.N) → Fin n,
        (2 / (n : ℝ)) ^ (3 * a.q.N) *
          ‖cellAverage R n k (hf.toLp f)‖ ^ 2 := by
    have hF (j : Fin (n ^ (3 * a.q.N))) :
        ‖F z j‖ ^ 2 = w * ‖cellAverage R n (e j) (hf.toLp f)‖ ^ 2 := by
      simp only [F, ContinuousLinearMap.pi_apply, smul_apply,
        ContinuousLinearMap.comp_apply, P, PiLp.proj_apply, hTf, smul_eq_mul,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg w),
        mul_pow, Real.sq_sqrt hw]
    simp_rw [hF]
    rw [show (∑ j, w * ‖cellAverage R n (e j) (hf.toLp f)‖ ^ 2) =
        ∑ k : Fin (3 * a.q.N) → Fin n, w * ‖cellAverage R n k (hf.toLp f)‖ ^ 2 from
      e.sum_comp (fun k => w * ‖cellAverage R n k (hf.toLp f)‖ ^ 2)]
    dsimp [w]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    ring
  rw [hsum]
  have hreg : 0 ≤ regularizedValue a σ z :=
    (SFLean.Full.W.F2SAN001.sectorJet_shift_bounds a.geometry 3 (by norm_num) σ z).1
  have hcoef : 0 ≤ 4 * R ^ 2 / (n : ℝ) ^ 2 := by positivity
  have hbound := mul_le_mul_of_nonneg_left hgrad hcoef
  calc
    ‖z none‖ ^ 2 ≤ ‖hf.toLp f‖ ^ 2 := hnorm
    _ ≤ (4 * R ^ 2 / (n : ℝ) ^ 2) *
        (∑ i, ‖(hg i).toLp (complexDerivative f i)‖ ^ 2) + _ := hb
    _ ≤ (4 * R ^ 2 * K + 1) / (n : ℝ) ^ 2 * regularizedValue a σ z + _ := by
      have hn2 : 0 < (n : ℝ) ^ 2 := by positivity
      have hh : 0 ≤ (1 / (n : ℝ) ^ 2) * regularizedValue a σ z :=
        mul_nonneg (by positivity) hreg
      have he : (4 * R ^ 2 / (n : ℝ) ^ 2) *
          (K * regularizedValue a σ z) +
          (1 / (n : ℝ) ^ 2) * regularizedValue a σ z =
          (4 * R ^ 2 * K + 1) / (n : ℝ) ^ 2 * regularizedValue a σ z := by ring
      linarith

end SFLean.Full.W.RESID403
