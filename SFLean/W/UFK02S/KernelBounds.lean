module

public import SFLean.W.HFKA03.Kernels
public import SFLean.W.HFKA02.Carrier
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK02S

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev zeroKernel (G : Set (Euclidean ι)) (β : Duration) : Euclidean ι → Euclidean ι → ℂ :=
  euclideanKernel ι (fun _ => 1) G (fun _ => 0) β

def kernelBound (ι : Type) [Fintype ι] [DecidableEq ι] (β : Duration) : ℝ :=
  ∏ _ : ι, Real.rpow (4 * Real.pi * β.val) (-1 / 2 : ℝ)

theorem gaussianDensity_le_bound (β : Duration) (x y : Euclidean ι) :
    gaussianDensity ι (fun _ => 1) β x y ≤ kernelBound ι β := by
  have ht := β.property
  simp only [gaussianDensity, kernelBound, mul_one]
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  · intro i _
    apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

theorem kernel_norm_le_bound {G : Set (Euclidean ι)} (hG : IsOpen G)
    (β : Duration) (x y : Euclidean ι) : ‖zeroKernel G β x y‖ ≤ kernelBound ι β :=
  (HFKA03.zeroKernel_norm_le hG β x y).trans (gaussianDensity_le_bound β x y)

theorem zeroKernel_zero_left (G : Set (Euclidean ι)) (β : Duration)
    (x y : Euclidean ι) (hx : x ∉ G) : zeroKernel G β x y = 0 := by
  have he (ω : ι → Noise) : bridgePoint ι (fun _ => 1) β x y ω (0 : Time) = x := by
    ext i
    simp [bridgePoint, OAIBridge.bridge_correspondence.1,
      OAI.HardSphere.Wiener.bridge_at_zero]
  have hw (ω : ι → Noise) :
      pathWeight G (fun _ => 0) β (bridgePoint ι (fun _ => 1) β x y ω) = 0 := by
    apply if_neg
    intro h
    exact hx (he ω ▸ h (0 : Time))
  simp only [zeroKernel, euclideanKernel, hw, integral_zero, mul_zero, Complex.ofReal_zero]

theorem zeroKernel_zero_right (G : Set (Euclidean ι)) (β : Duration)
    (x y : Euclidean ι) (hy : y ∉ G) : zeroKernel G β x y = 0 := by
  have he (ω : ι → Noise) : bridgePoint ι (fun _ => 1) β x y ω (1 : Time) = y := by
    ext i
    simp [bridgePoint, OAIBridge.bridge_correspondence.1,
      OAI.HardSphere.Wiener.bridge_at_one]
  have hw (ω : ι → Noise) :
      pathWeight G (fun _ => 0) β (bridgePoint ι (fun _ => 1) β x y ω) = 0 := by
    apply if_neg
    intro h
    exact hy (he ω ▸ h (1 : Time))
  simp only [zeroKernel, euclideanKernel, hw, integral_zero, mul_zero, Complex.ofReal_zero]

theorem space_integrable {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (f : HFKA02.Space ι G) :
    Integrable (f : EuclideanL2 ι) (euclideanLaw ι) := by
  let : IsFiniteMeasureOnCompacts (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  let : IsFiniteMeasure ((euclideanLaw ι).restrict G) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hb.measure_lt_top⟩
  have hf : Integrable (f : EuclideanL2 ι) ((euclideanLaw ι).restrict G) :=
    MemLp.integrable (by norm_num) ((Lp.memLp (f : EuclideanL2 ι)).restrict G)
  apply ((integrable_indicator_iff hG.measurableSet).2 hf).congr
  filter_upwards [HFKA02.space_supported hG f] with x hx
  by_cases h : x ∈ G
  · exact indicator_of_mem h _
  · rw [indicator_of_notMem h, hx h]

theorem supported_memLp {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (f : Euclidean ι → ℂ)
    (hf : AEStronglyMeasurable f (euclideanLaw ι)) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) (hz : ∀ x, x ∉ G → f x = 0) :
    MemLp f 2 (euclideanLaw ι) := by
  let : IsFiniteMeasureOnCompacts (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  let : IsFiniteMeasure ((euclideanLaw ι).restrict G) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hb.measure_lt_top⟩
  have hr : MemLp f 2 ((euclideanLaw ι).restrict G) :=
    MemLp.of_bound hf.restrict C (Eventually.of_forall hC)
  have hi : MemLp (G.indicator f) 2 (euclideanLaw ι) :=
    (memLp_indicator_iff_restrict hG.measurableSet).mpr hr
  apply (memLp_congr_ae (Eventually.of_forall fun x => ?_)).mp hi
  by_cases h : x ∈ G
  · exact indicator_of_mem h f
  · rw [indicator_of_notMem h, hz x h]

theorem kernel_mul_integrable {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (β : Duration) (f : HFKA02.Space ι G) (x : Euclidean ι) :
    Integrable (fun y => zeroKernel G β x y * (f : EuclideanL2 ι) y) (euclideanLaw ι) := by
  have hk : AEStronglyMeasurable (zeroKernel G β x) (euclideanLaw ι) :=
    (HFKA03.zeroKernel_measurable hG β).of_uncurry_left.aestronglyMeasurable
  simpa only [mul_comm] using (space_integrable hG hb f).mul_bdd hk
    (Eventually.of_forall (kernel_norm_le_bound hG β x))

theorem kernel_pairing_integrable {G : Set (Euclidean ι)} (hG : IsOpen G)
    (hb : Bornology.IsBounded G) (β : Duration) (f g : HFKA02.Space ι G) :
    Integrable (kernelPair (euclideanLaw ι) (zeroKernel G β) f g)
      ((euclideanLaw ι).prod (euclideanLaw ι)) := by
  let : SigmaFinite (euclideanLaw ι) := by unfold euclideanLaw; infer_instance
  have hg := space_integrable hG hb g
  have hgs : Integrable (fun x => star ((g : EuclideanL2 ι) x)) (euclideanLaw ι) :=
    hg.norm.mono' hg.aestronglyMeasurable.star (Eventually.of_forall fun x => (norm_star _).le)
  have hfg := hgs.mul_prod (space_integrable hG hb f)
  have hk := (HFKA03.zeroKernel_measurable hG β).aestronglyMeasurable
    (μ := (euclideanLaw ι).prod (euclideanLaw ι))
  convert hfg.mul_bdd hk (Eventually.of_forall fun z =>
    kernel_norm_le_bound hG β z.1 z.2) using 1
  funext z
  simp only [kernelPair]
  ring

end SFLean.Full.W.UFK02S
