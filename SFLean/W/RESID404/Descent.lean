module

public import SFLean.W.RESID404.L2
public import SFLean.Full.Contrib.RESID404.Chart

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.RESID404
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID311

theorem project_allowed (a : Contrib.CMM.Application) (L : Length)
    (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1))
    (x : Start a.q.N) : project a.q.N L x ∈ allowed a L σ ↔ x ∈ colorAllowed a.geometry σ := by
  change (fun i => Thermal.Slab.canonical (.torus L) (x i)) ∈ colorAllowed a.geometry σ ↔ _
  rw [← hgeo]
  exact F2SAN005.colorAllowed_canonical a σ x

theorem project_continuous (N : ℕ) (L : Length) : Continuous (project N L) :=
  (WSFK.flatten N L).continuous.comp (PATH024.continuous_projectConfiguration N L)

theorem descend_support (N : ℕ) (L : Length) (f : Start N → ℂ)
    (hf : HasCompactSupport f) :
    tsupport (fun x => f (Contrib.RESID311.representative N L x)) ⊆
      project N L '' tsupport f := by
  apply closure_minimal _ (hf.image (project_continuous N L)).isClosed
  intro x hx
  exact ⟨Contrib.RESID311.representative N L x, subset_tsupport f hx,
    RESID311.project_representative N L x⟩

theorem DescentStatement_holds : Contrib.RESID404.DescentStatement := by
  intro a ha L hgeo σ f hfs hfc hs
  let g : Flat a.q.N L → ℂ := fun x => f (Contrib.RESID311.representative a.q.N L x)
  have hgcomp : HasCompactSupport g :=
    (hfc.image (project_continuous a.q.N L)).of_isClosed_subset
      (isClosed_tsupport _) (descend_support a.q.N L f hfc)
  have hgsup : tsupport g ⊆ allowed a L σ := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := descend_support a.q.N L f hfc hx
    exact (project_allowed a L hgeo σ y).mpr (hs hy)
  have hlift : (fun y => g (Contrib.BHYP.periodicProject (Direction a.q.N) L y)) =
      (fun y : Start a.q.N => f (fun i => (pathCharts a).project (y i))) ∘
        WSFK01.regroup a.q.N := by
    funext y
    simp only [g, Function.comp_apply, pathCharts, hgeo, Thermal.Slab.canonical,
      Contrib.RESID311.representative, WSFK01.regroup, Contrib.BHYP.periodicProject,
      Defs.Paths.representative, projectConfiguration, Defs.Paths.project, WSFK.flatten]
    rfl
  have hder (p : Direction a.q.N) (x : Flat a.q.N L) :
      Contrib.BHYP.periodicDerivative (Direction a.q.N) L g p x =
        liftedDerivative (pathCharts a) f p (Contrib.RESID311.representative a.q.N L x) := by
    unfold Contrib.BHYP.periodicDerivative
    rw [hlift, fderiv_comp _ (hfs.differentiable (by simp)).differentiableAt
      (WSFK01.regroup a.q.N).differentiableAt, (WSFK01.regroup a.q.N).fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    change fderiv ℝ _ ((WSFK01.regroup a.q.N) (Contrib.BHYP.periodicRepresentative (Direction a.q.N) L x))
      ((WSFK01.regroup a.q.N) (Pi.single p 1)) = _
    rw [WSFK01.regroup_single]
    rfl
  refine ⟨g, ?_, hgcomp, hgsup, fun _ => rfl, hder, ?_⟩
  · rw [hlift]
    exact hfs.comp (WSFK01.regroup a.q.N).contDiff
  · intro p x hx
    exact periodic_derivative_zero L g p x (fun ht => hx (hgsup ht))

end SFLean.Full.W.RESID404
