module

public import SFLean.W.HFKA02.Support
public import SFLean.W.HFKA02.WeakDerivative

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA02

open SFLean.Full.Contrib.BHYP SFLean.Full.Operators

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem real_test_scalar_mem {G : Set (Euclidean ι)}
    (g : Euclidean ι → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (hs : tsupport g ⊆ G) :
    ∃ hgm : MemLp (fun x => (g x : ℂ)) 2 (euclideanLaw ι),
      hgm.toLp (fun x => (g x : ℂ)) ∈ Space ι G := by
  let F : Euclidean ι → ℂ := fun x => (g x : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hg
  have hFc : HasCompactSupport F := hc.comp_left (g := Complex.ofReal) rfl
  have hFm : MemLp F 2 (euclideanLaw ι) := by
    change MemLp F 2 ((EuclideanSpace.basisFun ι ℝ).toBasis.addHaar)
    exact hF.continuous.memLp_of_hasCompactSupport hFc
  have hFd : ∀ i, MemLp (euclideanDerivative ι F i) 2 (euclideanLaw ι) := by
    intro i
    change MemLp _ 2 ((EuclideanSpace.basisFun ι ℝ).toBasis.addHaar)
    exact ((hF.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hFc.fderiv_apply ℝ (EuclideanSpace.basisFun ι ℝ i))
  refine ⟨hFm, ?_⟩
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  refine ⟨makeJet (hFm.toLp F) (fun i => (hFd i).toLp _), subset_closure ?_, rfl⟩
  exact ⟨F, hF, hFc, (tsupport_comp_subset (g := Complex.ofReal) (by simp) g).trans hs,
    hFm, hFd, rfl⟩

theorem supported_orthogonal_zero {G : Set (Euclidean ι)} (hG : IsOpen G)
    {f : EuclideanL2 ι} (hf : f ∈ supportedSubmodule G)
    (ho : f ∈ (Space ι G)ᗮ) : f = 0 := by
  let μ := (EuclideanSpace.basisFun ι ℝ).toBasis.addHaar
  have hfμ : MemLp f 2 μ := Lp.memLp f
  have hloc : LocallyIntegrable f μ := hfμ.locallyIntegrable (by norm_num)
  have hzero : ∀ᵐ x ∂μ, x ∈ G → f x = 0 := by
    apply hG.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hloc.locallyIntegrableOn _)
    intro g hg hc hs
    obtain ⟨hgm, hmem⟩ := real_test_scalar_mem g hg hc hs
    have hi := ho _ hmem
    rw [SFLean.Full.Operators.Fix.Reuse.OPW008.inner_real_test] at hi
    exact hi
  apply Lp.ext
  have hz : f =ᵐ[euclideanLaw ι] (0 : Euclidean ι → ℂ) := by
    filter_upwards [hzero, hf] with x hx hy
    by_cases h : x ∈ G
    · exact hx h
    · exact hy h
  exact hz.trans (Lp.coeFn_zero ℂ 2 _).symm

theorem space_eq_supported {G : Set (Euclidean ι)} (hG : IsOpen G) :
    Space ι G = supportedSubmodule G := by
  apply le_antisymm
  · intro f hf
    exact space_supported hG ⟨f, hf⟩
  · intro f hf
    obtain ⟨g, hg, h, hh, rfl⟩ := (Space ι G).exists_add_mem_mem_orthogonal f
    have hg' : g ∈ supportedSubmodule G := space_supported hG ⟨g, hg⟩
    have hh' : h ∈ supportedSubmodule G := by
      have he := (supportedSubmodule G).sub_mem hf hg'
      simpa only [add_sub_cancel_left] using he
    rw [supported_orthogonal_zero hG hh' hh, add_zero]
    exact hg

end SFLean.Full.W.HFKA02
