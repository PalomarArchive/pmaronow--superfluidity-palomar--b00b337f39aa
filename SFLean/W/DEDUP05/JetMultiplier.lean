module

public import SFLean.W.DEDUP05.Tensor
public import SFLean.W.THW020.Hilbert
public import SFLean.W.THW019.FormLinearity
public import SFLean.W.NIX023.Hilbert

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

def multiplyJet {g : Geometry} {n : ℕ} (b : Config n → ℂ)
    (hb : MemLp b ∞ (configLaw g n))
    (hd : ∀ p, MemLp (derivative n b p) ∞ (configLaw g n)) :
    Jet g n →L[ℂ] Jet g n :=
  ((OAI.L2Multiplier.clm b hb).comp (.fst ℂ _ _)).prod (.pi fun p =>
    (OAI.L2Multiplier.clm b hb).comp ((ContinuousLinearMap.proj p).comp (.snd ℂ _ _)) +
    (OAI.L2Multiplier.clm _ (hd p)).comp (.fst ℂ _ _))

theorem bounded_multiplier_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {b : α → ℂ} (hb : MemLp b ∞ μ) {B : ℝ} (hB : ∀ x, ‖b x‖ ≤ B)
    (v : Lp ℂ 2 μ) : ‖OAI.L2Multiplier.clm b hb v‖ ≤ B * ‖v‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [OAI.L2Multiplier.coe_clm b hb v] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

theorem multiplyJet_bound {g : Geometry} {n : ℕ} (b : Config n → ℂ)
    (hb : MemLp b ∞ (configLaw g n))
    (hd : ∀ p, MemLp (derivative n b p) ∞ (configLaw g n))
    (B C : ℝ≥0) (hB : ∀ x, ‖b x‖ ≤ B)
    (hC : ∀ p x, ‖derivative n b p x‖ ≤ C) (u : Jet g n) :
    ‖multiplyJet b hb hd u‖ ≤ ((B : ℝ)+C)*‖u‖ := by
  have h0 : ‖u.1‖ ≤ ‖u‖ := norm_fst_le u
  have hp (p : Direction n) : ‖u.2 p‖ ≤ ‖u‖ :=
    (norm_le_pi_norm u.2 p).trans (norm_snd_le u)
  rw [Prod.norm_def]
  apply max_le
  · exact (bounded_multiplier_norm hb hB u.1).trans (by nlinarith [norm_nonneg u])
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro p
    change ‖OAI.L2Multiplier.clm b hb (u.2 p) + OAI.L2Multiplier.clm _ (hd p) u.1‖ ≤ _
    calc
      _ ≤ ‖OAI.L2Multiplier.clm b hb (u.2 p)‖ + ‖OAI.L2Multiplier.clm _ (hd p) u.1‖ :=
        norm_add_le _ _
      _ ≤ (B : ℝ)*‖u.2 p‖ + (C : ℝ)*‖u.1‖ :=
        add_le_add (bounded_multiplier_norm hb hB _) (bounded_multiplier_norm (hd p) (hC p) _)
      _ ≤ ((B : ℝ)+C)*‖u‖ := by nlinarith [hp p, B.coe_nonneg, C.coe_nonneg]

theorem multiplyJet_function {g : Geometry} {n : ℕ} {b F : Config n → ℂ}
    (hb : ContDiff ℝ ∞ b) (hF : ContDiff ℝ ∞ F)
    (hbm : MemLp b ∞ (configLaw g n))
    (hbd : ∀ p, MemLp (derivative n b p) ∞ (configLaw g n))
    (hFm : MemLp F 2 (configLaw g n))
    (hFd : ∀ p, MemLp (derivative n F p) 2 (configLaw g n)) :
    ∃ hG : MemLp (b * F) 2 (configLaw g n),
      ∃ hD : ∀ p, MemLp (derivative n (b * F) p) 2 (configLaw g n),
        multiplyJet b hbm hbd (hFm.toLp F, fun p => (hFd p).toLp _) =
          (hG.toLp (b * F), fun p => (hD p).toLp _) := by
  have he (p) : derivative n (b * F) p =
      b * derivative n F p + derivative n b p * F := by
    funext Y
    simp only [derivative, fderiv_mul (hb.differentiable (by simp) Y)
      (hF.differentiable (by simp) Y), add_apply,
      smul_apply, smul_eq_mul, Pi.mul_apply, Pi.add_apply]
    ring
  have hG : MemLp (b * F) 2 (configLaw g n) := hbm.mul hFm
  have hD (p) : MemLp (derivative n (b * F) p) 2 (configLaw g n) := by
    rw [he]
    exact (hbm.mul (hFd p)).add ((hbd p).mul hFm)
  refine ⟨hG, hD, ?_⟩
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm b hbm (hFm.toLp F),
      hFm.coeFn_toLp, hG.coeFn_toLp] with Y h1 h2 h3
    change (OAI.L2Multiplier.clm b hbm (hFm.toLp F)) Y = _
    rw [h1, h2, h3]
    rfl
  · funext p
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm b hbm ((hFd p).toLp _),
      OAI.L2Multiplier.coe_clm _ (hbd p) (hFm.toLp F),
      (hFd p).coeFn_toLp, hFm.coeFn_toLp, (hD p).coeFn_toLp,
      Lp.coeFn_add (OAI.L2Multiplier.clm b hbm ((hFd p).toLp _))
        (OAI.L2Multiplier.clm _ (hbd p) (hFm.toLp F))] with Y h1 h2 h3 h4 h5 h6
    change (OAI.L2Multiplier.clm b hbm ((hFd p).toLp _) +
      OAI.L2Multiplier.clm _ (hbd p) (hFm.toLp F)) Y = _
    rw [h6, Pi.add_apply, h1, h2, h3, h4, h5, he]
    rfl

theorem labelled_scalar_limit {g : Geometry} {n : ℕ} {r : ℝ}
    (v : ℕ → THW020.HilbertJet g n)
    (hv : ∀ i, THW020.hilbertJetEquiv g n (v i) ∈ formDomain g r n univ false)
    (target : Scalar g n) (M : ℝ) (hnorm : ∀ i, ‖v i‖ ≤ M)
    (hl : Tendsto (fun i => (THW020.hilbertJetEquiv g n (v i)).1) atTop (𝓝 target)) :
    ∃ w ∈ formDomain g r n univ false, w.1 = target := by
  let E := THW019.formSubmodule g r n univ false
  let D := THW020.hilbertDomain E
  have : IsClosed (D : Set (THW020.HilbertJet g n)) :=
    isClosed_closure.preimage (THW020.hilbertJetEquiv g n).continuous
  have : CompleteSpace D := IsClosed.completeSpace_coe
  let : InnerProductSpace ℝ D := InnerProductSpace.rclikeToReal ℂ D
  let U : ℕ → D := fun i => ⟨v i, hv i⟩
  obtain ⟨w, hw⟩ := NIX023.bounded_preimage_limit
    ((THW020.scalarEmbedding E).restrictScalars ℝ) U target M hnorm hl
  exact ⟨THW020.hilbertJetEquiv g n (w : THW020.HilbertJet g n), w.property, hw⟩

end SFLean.Full.W.DEDUP05
