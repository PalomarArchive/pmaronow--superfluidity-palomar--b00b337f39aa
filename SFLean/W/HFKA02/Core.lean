module

public import SFLean.Full.Contrib.HFKA.Nodes
public import SFLean.Full.Operators.Fix.Reuse.OPW006.ContainerTestLinearity
public import SFLean.Full.Operators.Fix.Reuse.OPW008.ScalarInjective
public import SFLean.W.CC01.CFK.Spectral

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA02

open SFLean.Full.Contrib.BHYP SFLean.Full.Operators
open SFLean.Full.Operators.Fix.Reuse.OPW006

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Jet (ι : Type) [Fintype ι] [DecidableEq ι] := FormJet (EuclideanL2 ι) ι
abbrev Space (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι)) :=
  physicalSpace (euclideanFormDomain ι G)

omit [DecidableEq ι] in
theorem derivative_add {f g : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : ι) :
    euclideanDerivative ι (f + g) i = euclideanDerivative ι f i +
      euclideanDerivative ι g i := by
  funext x
  simp only [euclideanDerivative, Pi.add_apply]
  rw [fderiv_add (hf.differentiable (by simp)).differentiableAt
    (hg.differentiable (by simp)).differentiableAt]
  rfl

omit [DecidableEq ι] in
theorem derivative_smul {f : Euclidean ι → ℂ}
    (hf : ContDiff ℝ ∞ f) (c : ℂ) (i : ι) :
    euclideanDerivative ι (c • f) i = c • euclideanDerivative ι f i := by
  funext x
  simp only [euclideanDerivative, Pi.smul_apply]
  rw [fderiv_const_smul (hf.differentiable (by simp)).differentiableAt c]
  rfl

theorem derivative_zero (i : ι) : euclideanDerivative ι 0 i = 0 := by
  funext x
  simp [euclideanDerivative]

theorem smooth_zero (G : Set (Euclidean ι)) :
    (0 : Jet ι) ∈ euclideanSmoothJets ι G := by
  have hd : ∀ i, MemLp (euclideanDerivative ι 0 i) 2 (euclideanLaw ι) := by
    intro i
    rw [derivative_zero]
    exact MemLp.zero
  refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, MemLp.zero, hd, ?_⟩
  apply PiLp.ext
  intro i
  cases i <;> simp [makeJet, derivative_zero]

theorem smooth_add {G : Set (Euclidean ι)} {u v : Jet ι}
    (hu : u ∈ euclideanSmoothJets ι G) (hv : v ∈ euclideanSmoothJets ι G) :
    u + v ∈ euclideanSmoothJets ι G := by
  rcases hu with ⟨f, hfs, hfc, hfa, hf, hdf, rfl⟩
  rcases hv with ⟨g, hgs, hgc, hga, hg, hdg, rfl⟩
  have hd : ∀ i, MemLp (euclideanDerivative ι (f + g) i) 2 (euclideanLaw ι) := by
    intro i
    rw [derivative_add hfs hgs]
    exact (hdf i).add (hdg i)
  refine ⟨f + g, hfs.add hgs, hfc.add hgc,
    (tsupport_add f g).trans (union_subset hfa hga), hf.add hg, hd, ?_⟩
  rw [← makeJet_add]
  congr 1
  funext i
  simp only [Pi.add_apply]
  rw [← MemLp.toLp_add]
  exact MemLp.toLp_congr ((hdf i).add (hdg i)) (hd i)
    (Eventually.of_forall fun x => (congrFun (derivative_add hfs hgs i) x).symm)

theorem smooth_smul {G : Set (Euclidean ι)} {u : Jet ι}
    (c : ℂ) (hu : u ∈ euclideanSmoothJets ι G) :
    c • u ∈ euclideanSmoothJets ι G := by
  rcases hu with ⟨f, hfs, hfc, hfa, hf, hdf, rfl⟩
  have hd : ∀ i, MemLp (euclideanDerivative ι (c • f) i) 2 (euclideanLaw ι) := by
    intro i
    rw [derivative_smul hfs]
    exact (hdf i).const_smul c
  refine ⟨c • f, hfs.const_smul c, hfc.smul_left,
    (tsupport_smul_subset_right (fun _ => c) f).trans hfa, hf.const_smul c, hd, ?_⟩
  rw [← makeJet_smul]
  congr 1
  funext i
  simp only [Pi.smul_apply]
  rw [← MemLp.toLp_const_smul]
  exact MemLp.toLp_congr ((hdf i).const_smul c) (hd i)
    (Eventually.of_forall fun x => (congrFun (derivative_smul hfs c i) x).symm)

def smoothSubmodule (G : Set (Euclidean ι)) : Submodule ℂ (Jet ι) where
  carrier := euclideanSmoothJets ι G
  zero_mem' := smooth_zero G
  add_mem' := smooth_add
  smul_mem' := by
    intro c u hu
    exact smooth_smul c hu

def formSubmodule (G : Set (Euclidean ι)) : Submodule ℂ (Jet ι) :=
  (smoothSubmodule G).topologicalClosure

theorem formSubmodule_eq (G : Set (Euclidean ι)) :
    (formSubmodule G : Set (Jet ι)) = euclideanFormDomain ι G := rfl

theorem formComplete (G : Set (Euclidean ι)) : CompleteSpace (formSubmodule G) :=
  (show IsClosed (formSubmodule G : Set (Jet ι)) from isClosed_closure).completeSpace_coe

attribute [local instance] formComplete

def formEmbedding (G : Set (Euclidean ι)) : formSubmodule G →L[ℂ] Space ι G :=
  ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => EuclideanL2 ι) none).comp
    (formSubmodule G).subtypeL).codRestrict _ (by
      intro u
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      exact ⟨(u : Jet ι), u.property, rfl⟩)

theorem formEmbedding_norm_le (G : Set (Euclidean ι)) : ‖formEmbedding G‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖(u : Jet ι).ofLp none‖ ≤ 1 * ‖(u : Jet ι)‖
  simpa only [one_mul] using PiLp.norm_apply_le (u : Jet ι) none

omit [DecidableEq ι] in
theorem smooth_mono {G H : Set (Euclidean ι)} (h : G ⊆ H) :
    euclideanSmoothJets ι G ⊆ euclideanSmoothJets ι H := by
  rintro _ ⟨f, hf, hc, hs, hfm, hdfm, rfl⟩
  exact ⟨f, hf, hc, hs.trans h, hfm, hdfm, rfl⟩

theorem domain_mono {G H : Set (Euclidean ι)} (h : G ⊆ H) :
    euclideanFormDomain ι G ⊆ euclideanFormDomain ι H :=
  closure_mono (smooth_mono h)

theorem smooth_form_dense (G : Set (Euclidean ι)) :
    Dense {v : formSubmodule G | (v : Jet ι) ∈ euclideanSmoothJets ι G} := by
  have he : Subtype.val '' {v : formSubmodule G | (v : Jet ι) ∈ euclideanSmoothJets ι G} =
      euclideanSmoothJets ι G := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      exact ⟨⟨x, subset_closure hx⟩, hx, rfl⟩
  apply Subtype.dense_iff.mpr
  intro v hv
  exact (congrArg (fun A : Set (Jet ι) => v ∈ closure A) he).mpr hv

theorem formEmbedding_dense (G : Set (Euclidean ι)) : DenseRange (formEmbedding G) := by
  let Q := formSubmodule G
  let J := formEmbedding G
  have he : scalar '' euclideanFormDomain ι G = Set.range (fun u : Q => (J u : EuclideanL2 ι)) := by
    ext f
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, u.property, rfl⟩
  have hspan : Submodule.span ℂ (scalar '' euclideanFormDomain ι G) =
      ((Space ι G).subtypeL.comp J).range := by
    rw [he]
    exact Submodule.span_eq (LinearMap.range _)
  apply Subtype.dense_iff.mpr
  intro f hf
  have h := hf
  change f ∈ (Submodule.span ℂ (scalar '' euclideanFormDomain ι G)).topologicalClosure at h
  rw [hspan] at h
  have he' : Subtype.val '' Set.range (formEmbedding G) =
      (((Space ι G).subtypeL.comp J).range : Set (EuclideanL2 ι)) := by
    ext x
    constructor
    · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨J u, ⟨u, rfl⟩, rfl⟩
  exact (congrArg (fun A : Set (EuclideanL2 ι) => f ∈ closure A) he').mpr h

theorem jet_norm (u : Jet ι) : ‖u‖ ^ 2 = ‖scalar u‖ ^ 2 + kinetic u := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  rfl

theorem form_inner (G : Set (Euclidean ι)) (u v : formSubmodule G) :
    inner ℂ u v = inner ℂ (scalar (u : Jet ι)) (scalar (v : Jet ι)) +
      kineticPair (u : Jet ι) (v : Jet ι) := by
  change inner ℂ (u : Jet ι) (v : Jet ι) = _
  rw [PiLp.inner_apply, Fintype.sum_option]
  rfl

theorem scalarForm_zero (u : Jet ι) :
    scalarForm (euclideanLaw ι) (fun _ : ι => 1) (fun _ => 0) u = kinetic u := by
  simp [scalarForm, kinetic]

end SFLean.Full.W.HFKA02
