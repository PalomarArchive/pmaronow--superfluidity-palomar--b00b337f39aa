module

public import SFLean.W.AMM18.Cell
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace SFLean.Full.W.RESID306
open SFLean.Full.Defs.Paths

theorem continuous_projectConfiguration (N : ℕ) (L : Length) :
    Continuous (projectConfiguration N L) := by
  unfold projectConfiguration project
  fun_prop

theorem project_representative (N : ℕ) (L : Length) (X : Configuration N L) :
    projectConfiguration N L (representative N L X) = X := by
  have : Fact (0 < L.val) := ⟨L.property⟩
  funext i c
  exact AddCircle.coe_equivIco

theorem representative_project (N : ℕ) (L : Length) {X : Start N}
    (hX : X ∈ fundamentalCube N L) :
    representative N L (projectConfiguration N L X) = X :=
  AMM18.canonical_eq_of_mem_cube hX

theorem representative_local_translation (N : ℕ) (L : Length) {X : Start N}
    (hX : representative N L (projectConfiguration N L X) ∈ AMM18.openCube N L) :
    (fun Y => representative N L (projectConfiguration N L Y)) =ᶠ[𝓝 X]
      (fun Y => Y + (representative N L (projectConfiguration N L X) - X)) := by
  let c := representative N L (projectConfiguration N L X) - X
  have hc : X + c = representative N L (projectConfiguration N L X) := by
    dsimp [c]
    abel
  have he : ∀ᶠ Y in 𝓝 X, Y + c ∈ AMM18.openCube N L :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by change AMM18.openCube N L ∈ 𝓝 (X + c)
          rw [hc]
          exact (AMM18.openCube_open N L).mem_nhds hX)
  filter_upwards [he] with Y hY
  have hadd (V W : Start N) : projectConfiguration N L (V + W) =
      projectConfiguration N L V + projectConfiguration N L W := by
    funext i j
    exact map_add (QuotientAddGroup.mk' _) _ _
  have hsub (V W : Start N) : projectConfiguration N L (V - W) =
      projectConfiguration N L V - projectConfiguration N L W := by
    funext i j
    exact map_sub (QuotientAddGroup.mk' _) _ _
  have hq : projectConfiguration N L (Y + c) = projectConfiguration N L Y := by
    rw [hadd, show c = representative N L (projectConfiguration N L X) - X from rfl,
      hsub, project_representative, sub_self, add_zero]
  exact (congrArg (representative N L) hq).symm.trans
    (representative_project N L (AMM18.openCube_subset N L hY))

def descend (N : ℕ) (L : Length) (f : Start N → ℂ) : Configuration N L → ℂ :=
  fun X => f (representative N L X)

theorem descend_tsupport_subset (N : ℕ) (L : Length) {f : Start N → ℂ}
    (hc : HasCompactSupport f) :
    tsupport (descend N L f) ⊆ projectConfiguration N L '' tsupport f := by
  apply closure_minimal _ (hc.isCompact.image (continuous_projectConfiguration N L)).isClosed
  intro X hX
  exact ⟨representative N L X, subset_tsupport f hX, project_representative N L X⟩

theorem periodic_test_smooth (N : ℕ) (L : Length) {f : Start N → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ AMM18.openCube N L) :
    ContDiff ℝ ∞ (fun Y => f (representative N L (projectConfiguration N L Y))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro X
  by_cases hX : projectConfiguration N L X ∈ projectConfiguration N L '' tsupport f
  · rcases hX with ⟨Z, hZ, hZX⟩
    have hcell : representative N L (projectConfiguration N L X) ∈ AMM18.openCube N L := by
      rw [← hZX, representative_project N L (AMM18.openCube_subset N L (hs hZ))]
      exact hs hZ
    exact (hf.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq
      ((representative_local_translation N L hcell).fun_comp f)
  · have hn : projectConfiguration N L X ∉ tsupport (descend N L f) :=
      fun h => hX (descend_tsupport_subset N L hc h)
    have he := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto
      (continuous_projectConfiguration N L).continuousAt
    exact contDiffAt_const.congr_of_eventuallyEq he

theorem periodic_test_derivative (N : ℕ) (L : Length) (f : Start N → ℂ)
    {X : Start N} (hX : X ∈ AMM18.openCube N L) (hf : DifferentiableAt ℝ f X) :
    fderiv ℝ (fun Y => f (representative N L (projectConfiguration N L Y))) X =
      fderiv ℝ f X := by
  apply HasFDerivAt.fderiv
  apply hf.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [(AMM18.openCube_open N L).mem_nhds hX] with Y hY
  rw [representative_project N L (AMM18.openCube_subset N L hY)]

end SFLean.Full.W.RESID306
