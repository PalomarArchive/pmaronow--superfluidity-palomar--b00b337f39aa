module

public import SFLean.W.HFKA02.WeakDerivative
public import OAI.Analysis.HardSphere.Geometry.ConfigurationPath
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA02

open SFLean.Full.Contrib.BHYP SFLean.Full.Operators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def multiplyJet (f : Euclidean ι → ℂ) (hb : MemLp f ∞ (euclideanLaw ι))
    (hd : ∀ i, MemLp (euclideanDerivative ι f i) ∞ (euclideanLaw ι)) :
    Jet ι →L[ℂ] Jet ι :=
  ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Option ι => EuclideanL2 ι)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun i : Option ι => match i with
      | none => (OAI.L2Multiplier.clm f hb).comp (PiLp.proj (𝕜 := ℂ) 2 _ none)
      | some i => (OAI.L2Multiplier.clm f hb).comp (PiLp.proj (𝕜 := ℂ) 2 _ (some i)) +
        (OAI.L2Multiplier.clm _ (hd i)).comp (PiLp.proj (𝕜 := ℂ) 2 _ none))

omit [DecidableEq ι] in
theorem derivative_mul {f g : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ι) (x : Euclidean ι) :
    euclideanDerivative ι (f * g) i x =
      f x * euclideanDerivative ι g i x + euclideanDerivative ι f i x * g x := by
  simp only [euclideanDerivative, fderiv_mul (hf.differentiable (by simp) x)
    (hg.differentiable (by simp) x), add_apply, smul_apply, smul_eq_mul]
  ring

theorem product_derivative_memLp (f : Euclidean ι → ℂ) (hf : ContDiff ℝ ∞ f)
    (hb : MemLp f ∞ (euclideanLaw ι))
    (hd : ∀ i, MemLp (euclideanDerivative ι f i) ∞ (euclideanLaw ι))
    (g : Euclidean ι → ℂ) (hg : ContDiff ℝ ∞ g) (hgm : MemLp g 2 (euclideanLaw ι))
    (hdgm : ∀ i, MemLp (euclideanDerivative ι g i) 2 (euclideanLaw ι))
    (i : ι) : MemLp (euclideanDerivative ι (f * g) i) 2 (euclideanLaw ι) := by
  have he : euclideanDerivative ι (f * g) i =
      f * euclideanDerivative ι g i + euclideanDerivative ι f i * g :=
    funext (derivative_mul hf hg i)
  rw [he]
  exact (hb.mul (hdgm i)).add ((hd i).mul hgm)

theorem multiplyJet_makeJet (f : Euclidean ι → ℂ) (hf : ContDiff ℝ ∞ f)
    (hb : MemLp f ∞ (euclideanLaw ι))
    (hd : ∀ i, MemLp (euclideanDerivative ι f i) ∞ (euclideanLaw ι))
    (g : Euclidean ι → ℂ) (hg : ContDiff ℝ ∞ g) (hgm : MemLp g 2 (euclideanLaw ι))
    (hdgm : ∀ i, MemLp (euclideanDerivative ι g i) 2 (euclideanLaw ι))
    (hm : MemLp (f * g) 2 (euclideanLaw ι))
    (hdm : ∀ i, MemLp (euclideanDerivative ι (f * g) i) 2 (euclideanLaw ι)) :
    multiplyJet f hb hd (makeJet (hgm.toLp g) (fun i => (hdgm i).toLp _)) =
      makeJet (hm.toLp (f * g)) (fun i => (hdm i).toLp _) := by
  apply PiLp.ext
  intro i
  cases i with
  | none =>
    apply Lp.ext
    filter_upwards [hm.coeFn_toLp, hgm.coeFn_toLp,
      OAI.L2Multiplier.coe_clm f hb (hgm.toLp g)] with x h1 h2 h3
    change (OAI.L2Multiplier.clm f hb (hgm.toLp g)) x = (hm.toLp _) x
    rw [h3, h2, h1]
    rfl
  | some i =>
    apply Lp.ext
    filter_upwards [(hdm i).coeFn_toLp, hgm.coeFn_toLp, (hdgm i).coeFn_toLp,
      OAI.L2Multiplier.coe_clm f hb ((hdgm i).toLp _),
      OAI.L2Multiplier.coe_clm _ (hd i) (hgm.toLp g),
      Lp.coeFn_add (OAI.L2Multiplier.clm f hb ((hdgm i).toLp _))
        (OAI.L2Multiplier.clm _ (hd i) (hgm.toLp g))] with x h1 h2 h3 h4 h5 h6
    change (OAI.L2Multiplier.clm f hb ((hdgm i).toLp _) +
      OAI.L2Multiplier.clm _ (hd i) (hgm.toLp g)) x = (hdm i).toLp _ x
    rw [h6, Pi.add_apply, h4, h5, h1, h2, h3]
    exact (derivative_mul hf hg i x).symm

theorem multiplyJet_mem_domain (f : Euclidean ι → ℂ) (hf : ContDiff ℝ ∞ f)
    (hb : MemLp f ∞ (euclideanLaw ι))
    (hd : ∀ i, MemLp (euclideanDerivative ι f i) ∞ (euclideanLaw ι))
    {G : Set (Euclidean ι)} {u : Jet ι} (hu : u ∈ euclideanFormDomain ι G) :
    multiplyJet f hb hd u ∈ euclideanFormDomain ι G := by
  apply map_mem_closure (multiplyJet f hb hd).continuous hu
  rintro _ ⟨g, hg, hgc, hgs, hgm, hdgm, rfl⟩
  have hm : MemLp (f * g) 2 (euclideanLaw ι) := hb.mul hgm
  have hdm := product_derivative_memLp f hf hb hd g hg hgm hdgm
  exact ⟨f * g, hf.mul hg, hgc.mul_left, tsupport_mul_subset_right.trans hgs,
    hm, hdm, multiplyJet_makeJet f hf hb hd g hg hgm hdgm hm hdm⟩

theorem multiplyJet_mem_domain_of_support (f : Euclidean ι → ℂ) (hf : ContDiff ℝ ∞ f)
    (hb : MemLp f ∞ (euclideanLaw ι))
    (hd : ∀ i, MemLp (euclideanDerivative ι f i) ∞ (euclideanLaw ι))
    {G H : Set (Euclidean ι)} (hs : tsupport f ⊆ G)
    {u : Jet ι} (hu : u ∈ euclideanFormDomain ι H) :
    multiplyJet f hb hd u ∈ euclideanFormDomain ι G := by
  apply map_mem_closure (multiplyJet f hb hd).continuous hu
  rintro _ ⟨g, hg, hgc, _, hgm, hdgm, rfl⟩
  have hm : MemLp (f * g) 2 (euclideanLaw ι) := hb.mul hgm
  have hdm := product_derivative_memLp f hf hb hd g hg hgm hdgm
  exact ⟨f * g, hf.mul hg, hgc.mul_left, tsupport_mul_subset_left.trans hs,
    hm, hdm, multiplyJet_makeJet f hf hb hd g hg hgm hdgm hm hdm⟩

theorem domain_of_compact_support {G H : Set (Euclidean ι)} (hG : IsOpen G)
    {K : Set (Euclidean ι)} (hK : IsCompact K) (hKG : K ⊆ G)
    {u : Jet ι} (hu : u ∈ euclideanFormDomain ι H)
    (hz : ∀ᵐ x ∂euclideanLaw ι, x ∉ K → scalar u x = 0) :
    u ∈ euclideanFormDomain ι G := by
  obtain ⟨V, hVo, hKV, hVG, hVc⟩ := exists_open_between_and_isCompact_closure hK hG hKG
  obtain ⟨f, hf, _, hfs, hf1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVo hK.isClosed hKV
  have hfc : HasCompactSupport f := by
    rw [HasCompactSupport, tsupport, hfs]
    exact hVc
  let F : Euclidean ι → ℂ := fun x => (f x : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  have hFc : HasCompactSupport F := hfc.comp_left (g := Complex.ofReal) rfl
  have hFb : MemLp F ∞ (euclideanLaw ι) :=
    hF.continuous.memLp_top_of_hasCompactSupport hFc (euclideanLaw ι)
  have hFd : ∀ i, MemLp (euclideanDerivative ι F i) ∞ (euclideanLaw ι) := by
    intro i
    exact ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_top_of_hasCompactSupport
      (hFc.fderiv_apply ℝ (EuclideanSpace.basisFun ι ℝ i)) (euclideanLaw ι)
  have he : scalar (multiplyJet F hFb hFd u) = scalar u := by
    apply Lp.ext
    filter_upwards [OAI.L2Multiplier.coe_clm F hFb (scalar u), hz] with x hx hz
    change OAI.L2Multiplier.clm F hFb (scalar u) x = scalar u x
    rw [hx]
    change (f x : ℂ) * scalar u x = scalar u x
    by_cases hk : x ∈ K
    · rw [(hf1 x).mp hk, Complex.ofReal_one, one_mul]
    · rw [hz hk, mul_zero]
  have heq := scalar_injective H (multiplyJet_mem_domain F hF hFb hFd hu) hu he
  rw [← heq]
  apply multiplyJet_mem_domain_of_support F hF hFb hFd _ hu
  exact (tsupport_comp_subset (g := Complex.ofReal) (by simp) f).trans (by
    rw [tsupport, hfs]
    exact hVG)

end SFLean.Full.W.HFKA02
