module

public import SFLean.W.UFK24S.KernelLimit
public import SFLean.W.UFK24S.DenseLimit
public import SFLean.W.HFKA03.Core

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.UFK24S

open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.HFKA
open SFLean.Full.Contrib.HFKA02 SFLean.Full.W.HFKA02

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def projectedHeat (G : Set (Euclidean ι))
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (t : ℝ) : EuclideanL2 ι →L[ℂ] EuclideanL2 ι :=
  (Space ι G).subtypeL.comp ((P t).comp (projectInput G))

theorem innerSpace_dense {G : Set (Euclidean ι)} (hG : IsOpen G) :
    Dense {f : Space ι G | ∃ n, (f : EuclideanL2 ι) ∈ Space ι (innerDomain G n)} := by
  apply Subtype.dense_iff.mpr
  intro f hf
  have hf' : f ∈ closure (⋃ n, (Space ι (innerDomain G n) : Set (EuclideanL2 ι))) := by
    rw [← SFLean.Full.W.HFKA03.physicalSpace_eq_closure_iUnion_inner hG]
    exact hf
  apply closure_mono ?_ hf'
  intro g hg
  obtain ⟨n, hn⟩ := mem_iUnion.mp hg
  exact ⟨⟨g, SFLean.Full.W.HFKA03.physicalSpace_inner_le G n hn⟩, ⟨n, hn⟩, rfl⟩

theorem projectedHeat_weak_tendsto {G : Set (Euclidean ι)} (hG : IsOpen G)
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (Pₙ : ∀ n, ℝ → Space ι (innerDomain G n) →L[ℂ] Space ι (innerDomain G n))
    (hPₙ : ∀ n, KernelSemigroup ι (innerDomain G n) (Pₙ n))
    (t : ℝ) (ht : 0 < t) (f g : Space ι G) :
    Tendsto (fun n => inner ℂ (g : EuclideanL2 ι)
      (projectedHeat (innerDomain G n) (Pₙ n) t f)) atTop
      (𝓝 (inner ℂ (g : EuclideanL2 ι) (P t f : EuclideanL2 ι))) := by
  let A (n : ℕ) : Space ι G →L[ℂ] EuclideanL2 ι :=
    (projectedHeat (innerDomain G n) (Pₙ n) t).comp (Space ι G).subtypeL
  let B : Space ι G →L[ℂ] EuclideanL2 ι := (Space ι G).subtypeL.comp (P t)
  let D : Set (Space ι G) := {f | ∃ n, (f : EuclideanL2 ι) ∈ Space ι (innerDomain G n)}
  have hA (n : ℕ) (x : Space ι G) : ‖A n x‖ ≤ ‖x‖ := by
    change ‖Pₙ n t (projectInput (innerDomain G n) (x : EuclideanL2 ι))‖ ≤ ‖x‖
    exact ((hPₙ n).2.2.2.2.2 t ht.le _).trans
      (projectInput_norm_le (innerDomain G n) (x : EuclideanL2 ι))
  apply weak_tendsto_of_dense (Space ι G).subtypeL (fun _ => le_rfl)
    A hA B D (innerSpace_dense hG) ?_ f g
  rintro v ⟨nv, hv⟩ w ⟨nw, hw⟩
  have hint := inner_kernelPair_tendsto hG P hP ⟨t, ht⟩ v w
  have he : (fun n => inner ℂ (w : EuclideanL2 ι) (A n v)) =ᶠ[atTop]
      (fun n => ∫ z, kernelPair (euclideanLaw ι)
        (euclideanKernel ι (fun _ => 1) (innerDomain G n) (fun _ => 0) ⟨t, ht⟩)
        v w z ∂((euclideanLaw ι).prod (euclideanLaw ι))) := by
    filter_upwards [eventually_ge_atTop nv, eventually_ge_atTop nw] with n hnv hnw
    let vn : Space ι (innerDomain G n) :=
      ⟨v, SFLean.Full.W.HFKA03.physicalSpace_inner_mono G hnv hv⟩
    let wn : Space ι (innerDomain G n) :=
      ⟨w, SFLean.Full.W.HFKA03.physicalSpace_inner_mono G hnw hw⟩
    have hp : projectInput (innerDomain G n) (v : EuclideanL2 ι) = vn :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self vn
    change inner ℂ (w : EuclideanL2 ι)
      (Pₙ n t (projectInput (innerDomain G n) (v : EuclideanL2 ι)) : EuclideanL2 ι) = _
    rw [hp]
    exact ((hPₙ n).1 t ht vn wn).2
  change Tendsto (fun n => inner ℂ (w : EuclideanL2 ι) (A n v)) atTop
    (𝓝 (inner ℂ w (P t v)))
  rw [(hP.1 t ht v w).2]
  exact hint.congr' he.symm

theorem projectedHeat_norm_sq (G : Set (Euclidean ι))
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (t : ℝ) (ht : 0 ≤ t) (f : EuclideanL2 ι) :
    ‖projectedHeat G P t f‖ ^ 2 = (inner ℂ f (projectedHeat G P (t+t) f)).re := by
  change ‖P t (projectInput G f)‖ ^ 2 =
    (inner ℂ f (P (t+t) (projectInput G f) : EuclideanL2 ι)).re
  rw [← (Space ι G).inner_orthogonalProjectionOnto_eq_of_mem_right
    (P (t+t) (projectInput G f)) f]
  rw [hP.2.2.1 t t ht ht]
  change ‖P t (projectInput G f)‖ ^ 2 =
    (inner ℂ (projectInput G f) (P t (P t (projectInput G f)))).re
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (P t (projectInput G f))).trans
    (congrArg Complex.re
      ((hP.2.2.2.2.1 t).isSymmetric (projectInput G f) (P t (projectInput G f))))

theorem projectedHeat_strong_tendsto {G : Set (Euclidean ι)} (hG : IsOpen G)
    (P : ℝ → Space ι G →L[ℂ] Space ι G) (hP : KernelSemigroup ι G P)
    (Pₙ : ∀ n, ℝ → Space ι (innerDomain G n) →L[ℂ] Space ι (innerDomain G n))
    (hPₙ : ∀ n, KernelSemigroup ι (innerDomain G n) (Pₙ n))
    (t : ℝ) (ht : 0 < t) (f : Space ι G) :
    Tendsto (fun n => projectedHeat (innerDomain G n) (Pₙ n) t f) atTop
      (𝓝 (P t f : EuclideanL2 ι)) := by
  let F (n : ℕ) := projectedHeat (innerDomain G n) (Pₙ n) t f
  let y : EuclideanL2 ι := P t f
  have hy : ‖y‖ ^ 2 = (inner ℂ (f : EuclideanL2 ι)
      (P (t+t) f : EuclideanL2 ι)).re := by
    simpa only [projectedHeat, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      projectInput, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using
        projectedHeat_norm_sq G P hP t ht.le (f : EuclideanL2 ι)
  have hnorm : Tendsto (fun n => ‖F n‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (projectedHeat_weak_tendsto hG P hP Pₙ hPₙ (t+t) (by linarith) f f)
    rw [← hy] at h
    exact h.congr (fun n => (projectedHeat_norm_sq (innerDomain G n)
      (Pₙ n) (hPₙ n) t ht.le (f : EuclideanL2 ι)).symm)
  have hcross : Tendsto (fun n => (inner ℂ y (F n)).re) atTop (𝓝 (‖y‖ ^ 2)) := by
    have h := Complex.continuous_re.continuousAt.tendsto.comp
      (projectedHeat_weak_tendsto hG P hP Pₙ hPₙ t ht f (P t f))
    change Tendsto (fun n => (inner ℂ y (F n)).re) atTop (𝓝 ((inner ℂ y y).re)) at h
    have hyre : (inner ℂ y y).re = ‖y‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) y).symm
    rw [hyre] at h
    exact h
  have hsquare : Tendsto (fun n => ‖y - F n‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    have h := ((tendsto_const_nhds (x := ‖y‖ ^ 2)).sub (hcross.const_mul 2)).add hnorm
    convert h using 1
    · funext n
      exact norm_sub_sq (𝕜 := ℂ) y (F n)
    · congr 1
      ring
  have hnormSub : Tendsto (fun n => ‖y - F n‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsquare
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (hnormSub.congr (fun n => norm_sub_rev y (F n)))

end SFLean.Full.W.UFK24S
