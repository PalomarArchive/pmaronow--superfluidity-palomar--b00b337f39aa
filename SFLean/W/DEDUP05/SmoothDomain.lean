module

public import SFLean.W.DEDUP05.TensorJet
public import SFLean.W.DEDUP05.JetMultiplier
public import SFLean.W.THW036.Support

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

theorem tensorFunction_tsupport_tail {n : ℕ} (f : Config n → ℂ) (W : Point → ℂ) :
    tsupport (tensorFunction f W) ⊆ Fin.tail ⁻¹' tsupport f := by
  intro Y hY
  exact tsupport_comp_subset_preimage f (continuous_pi fun i => continuous_apply i.succ)
    (tsupport_mul_subset_left hY)

theorem tensorFunction_tsupport_head {n : ℕ} (f : Config n → ℂ) (W : Point → ℂ) :
    tsupport (tensorFunction f W) ⊆ (fun Y => Y 0) ⁻¹' tsupport W := by
  intro Y hY
  exact tsupport_comp_subset_preimage W (continuous_apply 0) (tsupport_mul_subset_right hY)

theorem tensorFunction_compact {n : ℕ} (f : Config n → ℂ) (W : Point → ℂ)
    (hf : HasCompactSupport f) (hW : HasCompactSupport W) :
    HasCompactSupport (tensorFunction f W) := by
  have hc : Continuous (fun p : Point × Config n => (Fin.cons p.1 p.2 : Config (n+1))) := by
    apply continuous_pi
    intro i
    exact Fin.cases continuous_fst (fun k => (continuous_apply k).comp continuous_snd) i
  apply ((hW.prod hf).image hc).of_isClosed_subset (isClosed_tsupport _)
  intro Y hY
  exact ⟨(Y 0, Fin.tail Y),
    ⟨tensorFunction_tsupport_head f W hY, tensorFunction_tsupport_tail f W hY⟩,
    Fin.cons_self_tail Y⟩

theorem smooth_insertion_domain {U : Set Point} {r : ℝ} {n : ℕ}
    {W : Point → ℂ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    (hWs : tsupport W ⊆ U) (hWm : MemLp W 2 (pointLaw (.container U)))
    (hWd : ∀ c, MemLp (fun y => fderiv ℝ W y (Pi.single c 1)) 2 (pointLaw (.container U)))
    {b : Config (n+1) → ℂ} (hb : ContDiff ℝ ∞ b)
    (hbm : MemLp b ∞ (configLaw (.container U) (n+1)))
    (hbd : ∀ p, MemLp (derivative (n+1) b p) ∞ (configLaw (.container U) (n+1)))
    (hclear : ∀ Y ∈ tsupport b, ∀ i : Fin n, r < distance (.container U) (Y 0) (Y i.succ))
    {u : Jet (.container U) n} (hu : u ∈ formDomain (.container U) r n univ false) :
    multiplyJet b hbm hbd (prependJet (hWm.toLp W) (fun c => (hWd c).toLp _) u) ∈
      formDomain (.container U) r (n+1) univ false := by
  let J := (multiplyJet b hbm hbd).comp
    (prependJet (n := n) (hWm.toLp W) (fun c => (hWd c).toLp _))
  apply closure_minimal (s := smoothCore (.container U) r n univ false)
    (t := J ⁻¹' formDomain (.container U) r (n+1) univ false) ?_
    (isClosed_closure.preimage J.continuous) hu
  rintro _ ⟨f, hf, _, hfc, hfs, _, hfm, hfd, rfl⟩
  change multiplyJet b hbm hbd
    (prependJet (hWm.toLp W) (fun c => (hWd c).toLp _) (hfm.toLp f, fun p => (hfd p).toLp _)) ∈
      formDomain (.container U) r (n+1) univ false
  rw [prependJet_function hf hW hfm hWm hfd hWd]
  obtain ⟨hG, hD, he⟩ := multiplyJet_function hb (tensorFunction_smooth hf hW) hbm hbd
    (tensorFunction_memLp hfm hWm) (tensorFunction_derivative_memLp hf hW hfm hWm hfd hWd)
  rw [he]
  apply subset_closure
  refine ⟨b * tensorFunction f W, hb.mul (tensorFunction_smooth hf hW), trivial,
    (tensorFunction_compact f W hfc hWc).mul_left, ?_, by simp, hG, hD, rfl⟩
  intro Y hY
  have hT := tsupport_mul_subset_right hY
  apply THW036.allowed_of_tail_and_head Y
  · exact hfs (tensorFunction_tsupport_tail f W hT)
  · exact ⟨hWs (tensorFunction_tsupport_head f W hT), mem_univ _⟩
  · exact hclear Y (tsupport_mul_subset_left hY)

theorem insertion_of_smooth_ratios {U : Set Point} {r : ℝ} {n : ℕ}
    {W : Point → ℂ} (hW : ContDiff ℝ ∞ W) (hWc : HasCompactSupport W)
    (hWs : tsupport W ⊆ U) (hWm : MemLp W 2 (pointLaw (.container U)))
    (hWd : ∀ c, MemLp (fun y => fderiv ℝ W y (Pi.single c 1)) 2 (pointLaw (.container U)))
    (b : Config (n+1) → ℂ) (hbm : MemLp b ∞ (configLaw (.container U) (n+1)))
    (ψ : ℕ → Config (n+1) → ℂ) (hs : ∀ k, ContDiff ℝ ∞ (ψ k))
    (B C : ℝ≥0) (hB : ∀ k Y, ‖ψ k Y‖ ≤ B)
    (hC : ∀ k p Y, ‖derivative (n+1) (ψ k) p Y‖ ≤ C)
    (hc : ∀ k Y, Y ∈ tsupport (ψ k) → ∀ i : Fin n,
      r < distance (.container U) (Y 0) (Y i.succ))
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (ha : ∀ k Y, dist (ψ k Y) (b Y) ≤ ε k)
    {u : Jet (.container U) n} (hu : u ∈ formDomain (.container U) r n univ false) :
    ∃ v ∈ formDomain (.container U) r (n+1) univ false,
      ∀ᵐ Y ∂configLaw (.container U) (n+1),
        v.1 Y = u.1 (Fin.tail Y) * W (Y 0) * b Y := by
  have hm (k) : MemLp (ψ k) ∞ (configLaw (.container U) (n+1)) :=
    memLp_top_of_bound (hs k).continuous.aestronglyMeasurable B (Eventually.of_forall (hB k))
  have hd (k p) : MemLp (derivative (n+1) (ψ k) p) ∞ (configLaw (.container U) (n+1)) := by
    apply memLp_top_of_bound _ C (Eventually.of_forall (hC k p))
    exact (((hs k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  let z := prependJet (n := n) (hWm.toLp W) (fun c => (hWd c).toLp _) u
  let v (k) := multiplyJet (ψ k) (hm k) (hd k) z
  have hv (k) : v k ∈ formDomain (.container U) r (n+1) univ false :=
    smooth_insertion_domain hW hWc hWs hWm hWd (hs k) (hm k) (hd k) (hc k) hu
  let target := OAI.L2Multiplier.clm b hbm z.1
  have hdiff (k) : ‖(v k).1 - target‖ ≤ ε k * ‖z.1‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (v k).1 target,
      OAI.L2Multiplier.coe_clm (ψ k) (hm k) z.1,
      OAI.L2Multiplier.coe_clm b hbm z.1] with Y hsub h1 h2
    change (v k).1 Y = _ at h1
    rw [hsub, Pi.sub_apply, h1, h2, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using ha k Y) (norm_nonneg _)
  have hl : Tendsto (fun k => (v k).1) atTop (𝓝 target) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) hdiff
    simpa only [zero_mul] using hε.mul_const ‖z.1‖
  let V (k) := (THW020.hilbertJetEquiv (.container U) (n+1)).symm (v k)
  have hnorm (k) : ‖V k‖ ≤
      ‖(THW020.hilbertJetEquiv (.container U) (n+1)).symm.toContinuousLinearMap‖ * (((B : ℝ)+C)*‖z‖) :=
    ((THW020.hilbertJetEquiv (.container U) (n+1)).symm.toContinuousLinearMap.le_opNorm (v k)).trans
      (mul_le_mul_of_nonneg_left (multiplyJet_bound (ψ k) (hm k) (hd k) B C (hB k) (hC k) z)
        (norm_nonneg _))
  obtain ⟨w, hw, he⟩ := labelled_scalar_limit V
    (fun k => by simpa only [V, ContinuousLinearEquiv.apply_symm_apply] using hv k)
    target _ hnorm (by simpa only [V, ContinuousLinearEquiv.apply_symm_apply] using hl)
  refine ⟨w, hw, ?_⟩
  rw [he]
  filter_upwards [OAI.L2Multiplier.coe_clm b hbm z.1,
    headTensor_toLp_coe (.container U) n hWm u.1] with Y h1 h2
  change z.1 Y = _ at h2
  rw [h1, h2]
  ring

end SFLean.Full.W.DEDUP05
