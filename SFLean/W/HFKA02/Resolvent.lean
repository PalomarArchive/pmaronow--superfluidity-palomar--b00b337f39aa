module

public import SFLean.W.HFKA02.Buffered

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.HFKA02

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA SFLean.Full.Contrib.HFKA02
open SFLean.Full.Operators SFLean.Full.W.HFKA

variable {ι : Type} [Fintype ι] [DecidableEq ι]
attribute [local instance] formComplete

def formResolvent (G : Set (Euclidean ι)) : Space ι G →L[ℂ] Space ι G :=
  (formEmbedding G).comp (formEmbedding G).adjoint

theorem formResolvent_positive (G : Set (Euclidean ι)) : (formResolvent G).IsPositive :=
  ContinuousLinearMap.isPositive_self_comp_adjoint (formEmbedding G)

theorem formResolvent_norm_le (G : Set (Euclidean ι)) : ‖formResolvent G‖ ≤ 1 := by
  calc
    _ ≤ ‖formEmbedding G‖ * ‖(formEmbedding G).adjoint‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul (formEmbedding_norm_le G) (formEmbedding_norm_le G)
        (norm_nonneg (formEmbedding G)) zero_le_one
    _ = _ := one_mul _

theorem formResolvent_dense (G : Set (Euclidean ι)) : DenseRange (formResolvent G) := by
  let A := formEmbedding G
  have hker : A.adjoint.ker = ⊥ := by
    rw [← A.orthogonal_range, ← Submodule.orthogonal_closure]
    have hd : Dense (A.range : Set (Space ι G)) := formEmbedding_dense G
    rw [Submodule.dense_iff_topologicalClosure_eq_top.mp hd]
    exact Submodule.top_orthogonal_eq_bot
  have hr : (A.comp A.adjoint).rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint, ContinuousLinearMap.ker_self_comp_adjoint, hker]
  change Dense ((A.comp A.adjoint).range : Set (Space ι G))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hr, Submodule.bot_orthogonal_eq_top]

theorem laplace_pairing {G : Set (Euclidean ι)}
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (v f : Space ι G) (c : ℂ)
    (hgen : Tendsto (fun n => inner ℂ
      (((bufferTime n)⁻¹ : ℂ) • (v - P (bufferTime n) v))
      (OAI.HardSphere.semigroupLaplace P f)) atTop (𝓝 c)) :
    c = inner ℂ v (f - OAI.HardSphere.semigroupLaplace P f) := by
  let L := OAI.HardSphere.semigroupLaplace P f
  have hd := OAI.HardSphere.semigroupLaplace_difference_tendsto_complex
    P hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.2 f
  rw [hP.2.1, one_apply_eq_self] at hd
  have htime : Tendsto bufferTime atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨bufferTime_tendsto,
      Eventually.of_forall fun n => bufferTime_pos n⟩
  have hright := (tendsto_const_nhds (x := v)).inner (𝕜 := ℂ) (hd.comp htime)
  have he (n : ℕ) :
      inner ℂ (((bufferTime n)⁻¹ : ℂ) • (v - P (bufferTime n) v)) L =
        inner ℂ v (((bufferTime n)⁻¹ : ℂ) • (L - P (bufferTime n) L)) := by
    rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right]
    have hs : inner ℂ (P (bufferTime n) v) L = inner ℂ v (P (bufferTime n) L) :=
      (hP.2.2.2.2.1 (bufferTime n)).isSymmetric v L
    rw [hs]
    simp only [map_inv₀, Complex.conj_ofReal]
  change Tendsto (fun n => inner ℂ (((bufferTime n)⁻¹ : ℂ) •
    (v - P (bufferTime n) v)) L) atTop (𝓝 c) at hgen
  simp_rw [he] at hgen
  exact tendsto_nhds_unique hgen hright

theorem laplace_variational (hgen : SmoothWeakGeneratorStatement)
    {G : Set (Euclidean ι)} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (f : Space ι G) (u : formSubmodule G)
    (hu : formEmbedding G u = OAI.HardSphere.semigroupLaplace P f) :
    ∀ v : formSubmodule G, inner ℂ v u = inner ℂ (formEmbedding G v) f := by
  have hclosed : IsClosed {v : formSubmodule G |
      inner ℂ v u = inner ℂ (formEmbedding G v) f} :=
    isClosed_eq (continuous_id.inner continuous_const)
      ((formEmbedding G).continuous.inner continuous_const)
  have hcore : {v : formSubmodule G | (v : Jet ι) ∈ euclideanSmoothJets ι G} ⊆
      {v | inner ℂ v u = inner ℂ (formEmbedding G v) f} := by
    intro v hv
    have hlim := hgen ι G hG hb P hP v hv u
    rw [hu] at hlim
    have hp := laplace_pairing P hP (formEmbedding G v) f _ hlim
    rw [inner_sub_right, ← hu] at hp
    change inner ℂ v u = inner ℂ (formEmbedding G v) f
    rw [form_inner]
    change inner ℂ (formEmbedding G v) (formEmbedding G u) +
      kineticPair (v : Jet ι) (u : Jet ι) = inner ℂ (formEmbedding G v) f
    linear_combination hp
  intro v
  exact hclosed.closure_subset_iff.mpr hcore (smooth_form_dense G v)

theorem laplace_eq_formResolvent (hex : KernelSemigroupExistenceStatement)
    (hcmp : FreeIncrementComparisonStatement) (hconv : InnerLaplaceConvergenceStatement)
    (hgen : SmoothWeakGeneratorStatement)
    {G : Set (Euclidean ι)} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (hfree : FreeGaussianGraphStatement ι)
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (f : Space ι G) : OAI.HardSphere.semigroupLaplace P f = formResolvent G f := by
  obtain ⟨u, hu⟩ := laplace_lift hex hcmp hconv hG hb hfree P hP f
  have hu' : u = (formEmbedding G).adjoint f := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact laplace_variational hgen hG hb P hP f u hu v
  rw [← hu, hu']
  rfl

theorem transition_eq_formHeat (hex : KernelSemigroupExistenceStatement)
    (hcmp : FreeIncrementComparisonStatement) (hconv : InnerLaplaceConvergenceStatement)
    (hgen : SmoothWeakGeneratorStatement)
    {G : Set (Euclidean ι)} (hG : IsOpen G) (hb : Bornology.IsBounded G)
    (hfree : FreeGaussianGraphStatement ι)
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (t : ℝ) (ht : 0 < t) :
    P t = SFLean.Full.W.CC01.CFK.abstractHeat (formResolvent G) t := by
  rcases subsingleton_or_nontrivial (Space ι G) with hs | hn
  · exact Subsingleton.elim _ _
  exact OAI.HardSphere.semigroup_eq_heat P hP.2.2.1 hP.2.2.2.1 hP.2.2.2.2.2
    hP.2.2.2.2.1 (formResolvent G) (formResolvent_positive G) (formResolvent_norm_le G)
    (laplace_eq_formResolvent hex hcmp hconv hgen hG hb hfree P hP) ht

end SFLean.Full.W.HFKA02
