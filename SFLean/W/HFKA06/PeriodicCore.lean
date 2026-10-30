module

public import SFLean.W.HFKA06.JetScale

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.HFKA06

open Operators Contrib.BHYP

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

theorem periodicDerivative_add (f g : Periodic ι L → ℂ)
    (hf : ContDiff ℝ ∞ (fun x => f (periodicProject ι L x)))
    (hg : ContDiff ℝ ∞ (fun x => g (periodicProject ι L x))) (i : ι) :
    periodicDerivative ι L (f + g) i =
      periodicDerivative ι L f i + periodicDerivative ι L g i := by
  funext x
  dsimp only [periodicDerivative, Pi.add_apply]
  rw [fderiv_fun_add (hf.differentiable (by norm_num)).differentiableAt
    (hg.differentiable (by norm_num)).differentiableAt]
  rfl

theorem periodicDerivative_smul (c : ℂ) (f : Periodic ι L → ℂ)
    (hf : ContDiff ℝ ∞ (fun x => f (periodicProject ι L x))) (i : ι) :
    periodicDerivative ι L (c • f) i = c • periodicDerivative ι L f i := by
  funext x
  dsimp only [periodicDerivative, Pi.smul_apply]
  rw [fderiv_fun_const_smul (hf.differentiable (by norm_num)).differentiableAt c]
  rfl

def periodicSmoothSubmodule (G : Set (Periodic ι L)) :
    Submodule ℂ (FormJet (PeriodicL2 ι L) ι) where
  carrier := periodicSmoothJets ι L G
  zero_mem' := by
    have hd (i : ι) : periodicDerivative ι L 0 i = 0 := by
      funext x
      simp [periodicDerivative]
    refine ⟨0, contDiff_const, HasCompactSupport.zero, by simp, MemLp.zero, ?_, ?_⟩
    · intro i
      rw [hd]
      exact MemLp.zero
    · apply PiLp.ext
      intro p
      cases p <;> simp [makeJet, hd]
  add_mem' := by
    rintro u v ⟨f, hf, hfc, hfs, hfm, hfd, rfl⟩ ⟨g, hg, hgc, hgs, hgm, hgd, rfl⟩
    have hd (i : ι) : MemLp (periodicDerivative ι L (f + g) i) 2 (periodicLaw ι L) := by
      rw [periodicDerivative_add ι L f g hf hg]
      exact (hfd i).add (hgd i)
    refine ⟨f + g, hf.add hg, hfc.add hgc,
      (tsupport_add f g).trans (union_subset hfs hgs), hfm.add hgm, hd, ?_⟩
    apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some i =>
      change (hfd i).toLp _ + (hgd i).toLp _ = _
      rw [← MemLp.toLp_add]
      exact MemLp.toLp_congr ((hfd i).add (hgd i)) (hd i)
        (Filter.Eventually.of_forall (congrFun (periodicDerivative_add ι L f g hf hg i).symm))
  smul_mem' := by
    rintro c u ⟨f, hf, hfc, hfs, hfm, hfd, rfl⟩
    have hd (i : ι) : MemLp (periodicDerivative ι L (c • f) i) 2 (periodicLaw ι L) := by
      rw [periodicDerivative_smul ι L c f hf]
      exact (hfd i).const_smul c
    refine ⟨c • f, hf.const_smul c, hfc.smul_left,
      (tsupport_smul_subset_right (fun _ => c) f).trans hfs, hfm.const_smul c, hd, ?_⟩
    apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some i =>
      change c • (hfd i).toLp _ = _
      rw [← MemLp.toLp_const_smul]
      exact MemLp.toLp_congr ((hfd i).const_smul c) (hd i)
        (Filter.Eventually.of_forall (congrFun (periodicDerivative_smul ι L c f hf i).symm))

def periodicCore (G : Set (Periodic ι L)) : Submodule ℂ (FormJet (PeriodicL2 ι L) ι) :=
  (periodicSmoothSubmodule ι L G).topologicalClosure

theorem periodicCore_eq (G : Set (Periodic ι L)) :
    (periodicCore ι L G : Set _) = periodicFormDomain ι L G := rfl

theorem periodicCore_closed (G : Set (Periodic ι L)) :
    IsClosed (periodicCore ι L G : Set (FormJet (PeriodicL2 ι L) ι)) := isClosed_closure

theorem periodicFormDomain_mono {G H : Set (Periodic ι L)} (h : G ⊆ H) :
    periodicFormDomain ι L G ⊆ periodicFormDomain ι L H := by
  apply closure_mono
  rintro u ⟨f, hf, hc, hs, hm, hd, he⟩
  exact ⟨f, hf, hc, hs.trans h, hm, hd, he⟩

theorem periodicCore_scalar_injective_of_univ
    (hc : Set.InjOn scalar (periodicFormDomain ι L Set.univ))
    (G : Set (Periodic ι L)) : Set.InjOn scalar (periodicFormDomain ι L G) :=
  hc.mono (periodicFormDomain_mono ι L (subset_univ G))

def weightedCore (κ : ι → ℝ) (G : Set (Periodic ι L)) :
    Submodule ℂ (FormJet (PeriodicL2 ι L) ι) :=
  (periodicCore ι L G).map (jetScale (fun i => Real.sqrt (κ i))).toLinearMap

theorem weightedCore_closed (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) :
    IsClosed (weightedCore ι L κ G : Set (FormJet (PeriodicL2 ι L) ι)) := by
  let e := jetScaleEquiv (H := PeriodicL2 ι L) (fun i => Real.sqrt (κ i))
    (fun i => (Real.sqrt_pos.mpr (hκ i)).ne')
  exact e.toHomeomorph.isClosedMap _ (periodicCore_closed ι L G)

theorem weightedCore_complete (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (G : Set (Periodic ι L)) : CompleteSpace (weightedCore ι L κ G) :=
  (weightedCore_closed ι L κ hκ G).completeSpace_coe

def formEmbedding (κ : ι → ℝ) (G : Set (Periodic ι L)) :
    weightedCore ι L κ G →L[ℂ] physicalSpace (periodicFormDomain ι L G) :=
  ((PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option ι => PeriodicL2 ι L) none).comp
    (weightedCore ι L κ G).subtypeL).codRestrict _ (by
      intro u
      obtain ⟨v, hv, he⟩ := u.property
      apply Submodule.le_topologicalClosure
      apply Submodule.subset_span
      refine ⟨v, hv, ?_⟩
      change scalar v = scalar (u : FormJet (PeriodicL2 ι L) ι)
      rw [← he]
      exact (scalar_jetScale _ v).symm)

theorem formEmbedding_norm_le (κ : ι → ℝ) (G : Set (Periodic ι L)) :
    ‖formEmbedding ι L κ G‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖(u : FormJet (PeriodicL2 ι L) ι).ofLp none‖ ≤ 1 * ‖(u : FormJet (PeriodicL2 ι L) ι)‖
  simpa only [one_mul] using PiLp.norm_apply_le (u : FormJet (PeriodicL2 ι L) ι) none

theorem formEmbedding_range (κ : ι → ℝ) (G : Set (Periodic ι L))
    (g : physicalSpace (periodicFormDomain ι L G)) :
    (∃ v : weightedCore ι L κ G, formEmbedding ι L κ G v = g) ↔
      ∃ u ∈ periodicFormDomain ι L G, scalar u = (g : PeriodicL2 ι L) := by
  constructor
  · rintro ⟨v, rfl⟩
    obtain ⟨u, hu, he⟩ := v.property
    refine ⟨u, hu, ?_⟩
    change scalar u = scalar (v : FormJet (PeriodicL2 ι L) ι)
    rw [← he]
    exact (scalar_jetScale _ u).symm
  · rintro ⟨u, hu, hgu⟩
    refine ⟨⟨jetScale (fun i => Real.sqrt (κ i)) u, u, hu, rfl⟩, ?_⟩
    apply Subtype.ext
    exact (scalar_jetScale _ u).trans hgu

theorem formEmbedding_injective (κ : ι → ℝ) (G : Set (Periodic ι L))
    (h : Set.InjOn scalar (periodicFormDomain ι L G)) :
    Function.Injective (formEmbedding ι L κ G) := by
  intro v w hvw
  obtain ⟨u, hu, he⟩ := v.property
  obtain ⟨z, hz, hf⟩ := w.property
  have hs : scalar u = scalar z := by
    have hh := congrArg (fun g : physicalSpace (periodicFormDomain ι L G) =>
      (g : PeriodicL2 ι L)) hvw
    change scalar (v : FormJet (PeriodicL2 ι L) ι) =
      scalar (w : FormJet (PeriodicL2 ι L) ι) at hh
    rw [← he, ← hf] at hh
    exact (scalar_jetScale _ u).symm.trans (hh.trans (scalar_jetScale _ z))
  have huz : u = z := h hu hz hs
  apply Subtype.ext
  exact he.symm.trans ((congrArg (jetScale (fun i => Real.sqrt (κ i))) huz).trans hf)

theorem formEmbedding_dense (κ : ι → ℝ) (G : Set (Periodic ι L)) :
    DenseRange (formEmbedding ι L κ G) := by
  let D := periodicFormDomain ι L G
  let J := formEmbedding ι L κ G
  have hr : Subtype.val '' Set.range J = scalar '' D := by
    ext x
    constructor
    · rintro ⟨g, ⟨v, rfl⟩, rfl⟩
      obtain ⟨u, hu, he⟩ := (formEmbedding_range ι L κ G (J v)).mp ⟨v, rfl⟩
      exact ⟨u, hu, he⟩
    · rintro ⟨u, hu, rfl⟩
      let g : physicalSpace D := ⟨scalar u,
        Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, rfl⟩)⟩
      obtain ⟨v, hv⟩ := (formEmbedding_range ι L κ G g).mpr ⟨u, hu, rfl⟩
      exact ⟨g, ⟨v, hv⟩, rfl⟩
  have hs : scalar '' D =
      ((periodicCore ι L G).map (PiLp.proj (𝕜 := ℂ) 2
        (fun _ : Option ι => PeriodicL2 ι L) none).toLinearMap : Set (PeriodicL2 ι L)) := rfl
  have hspan : (Submodule.span ℂ (scalar '' D) : Set (PeriodicL2 ι L)) = scalar '' D := by
    rw [hs, Submodule.span_eq]
  apply Subtype.dense_iff.mpr
  intro x hx
  change x ∈ closure (Submodule.span ℂ (scalar '' D) : Set (PeriodicL2 ι L)) at hx
  rw [hspan] at hx
  exact (congrArg (fun S : Set (PeriodicL2 ι L) => x ∈ closure S) hr).mpr hx

omit [DecidableEq ι] in
theorem scaledJet_energy (κ : ι → ℝ) (hκ : ∀ i, 0 ≤ κ i)
    (u : FormJet (PeriodicL2 ι L) ι) :
    ‖jetScale (fun i => Real.sqrt (κ i)) u‖^2 - ‖scalar u‖^2 =
      scalarForm (periodicLaw ι L) κ (fun _ => 0) u := by
  rw [jetScale_norm_sq κ hκ]
  simp [scalarForm]

end SFLean.Full.W.HFKA06
