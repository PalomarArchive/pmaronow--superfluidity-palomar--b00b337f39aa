module

public import SFLean.W.F2MAG001.Charts

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2MAG001
open SFLean.Full.Defs SFLean.Full.Magnetic SFLean.Full.Fix2.MAG

def reverseScalar (N : ℕ) (M : Length) (f : Paths.Configuration N M → ℂ) :
    Operators.Ambient N → ℂ := by
  classical
  exact (ambientCube N M).indicator (f ∘ ambientProjection N M)

theorem reverse_tsupport {N : ℕ} {M : Length} {f : Paths.Configuration N M → ℂ}
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ cell N M) :
    tsupport (reverseScalar N M f) ⊆ canonicalAmbient N M '' tsupport f := by
  have hk : IsCompact (canonicalAmbient N M '' tsupport f) :=
    hc.image_of_continuousOn fun X hX => (canonical_continuousAt (hs hX)).continuousWithinAt
  apply closure_minimal _ hk.isClosed
  intro X hX
  have hx : X ∈ ambientCube N M := by
    by_contra hn
    exact hX (Set.indicator_of_notMem hn _)
  refine ⟨ambientProjection N M X, subset_tsupport _ ?_, canonical_ambientProjection hx⟩
  change f (ambientProjection N M X) ≠ 0
  change reverseScalar N M f X ≠ 0 at hX
  simpa only [reverseScalar, Set.indicator_of_mem hx, Function.comp_apply] using hX

theorem reverse_compact {N : ℕ} {M : Length} {f : Paths.Configuration N M → ℂ}
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ cell N M) :
    HasCompactSupport (reverseScalar N M f) := by
  have hk : IsCompact (canonicalAmbient N M '' tsupport f) :=
    hc.image_of_continuousOn fun X hX => (canonical_continuousAt (hs hX)).continuousWithinAt
  exact hk.of_isClosed_subset (isClosed_tsupport _) (reverse_tsupport hc hs)

theorem reverse_supported {p : Problem} (hp : Valid p) {f : State p → ℂ}
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ p.domain) :
    tsupport (reverseScalar p.N p.M f) ⊆ euclideanDomain p := by
  have hcell : tsupport f ⊆ cell p.N p.M :=
    fun X hX => hp.2.2.1 (subset_closure (hs hX))
  intro X hX
  obtain ⟨Y, hY, rfl⟩ := reverse_tsupport hc hcell hX
  exact canonical_mem_domain hp (hs hY)

theorem reverse_smooth {N : ℕ} {M : Length} {f : Paths.Configuration N M → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y : Operators.Lift N => f (Operators.project N M Y)))
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ cell N M) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (reverseScalar N M f) := by
  apply contDiff_iff_contDiffAt.mpr
  intro X
  by_cases hX : X ∈ ambientCube N M
  · have hlocal : reverseScalar N M f =ᶠ[𝓝 X] (f ∘ ambientProjection N M) := by
      filter_upwards [(ambientCube_open N M).mem_nhds hX] with Y hY
      exact Set.indicator_of_mem hY _
    exact ((hf.comp (liftAmbient N).symm.contDiff).contDiffAt).congr_of_eventuallyEq hlocal
  · have hout : X ∉ tsupport (reverseScalar N M f) := by
      intro hin
      obtain ⟨Y, hY, rfl⟩ := reverse_tsupport hc hs hin
      exact hX (canonical_mem_cube (hs hY))
    exact contDiffAt_const.congr_of_eventuallyEq
      ((notMem_tsupport_iff_eventuallyEq).mp hout)

theorem reverse_forward {N : ℕ} {M : Length} {f : Operators.Ambient N → ℂ}
    (hs : tsupport f ⊆ ambientCube N M) :
    reverseScalar N M (forwardScalar N M f) = f := by
  funext X
  by_cases hX : X ∈ ambientCube N M
  · change (ambientCube N M).indicator
      ((forwardScalar N M f) ∘ ambientProjection N M) X = f X
    rw [Set.indicator_of_mem hX]
    exact congrArg f (canonical_ambientProjection hX)
  · change (ambientCube N M).indicator _ X = f X
    rw [Set.indicator_of_notMem hX]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hX (hs h))).symm

theorem forward_reverse {N : ℕ} {M : Length} {f : Paths.Configuration N M → ℂ}
    (hs : tsupport f ⊆ cell N M) :
    forwardScalar N M (reverseScalar N M f) = f := by
  funext X
  change (ambientCube N M).indicator (f ∘ ambientProjection N M)
    (canonicalAmbient N M X) = f X
  by_cases hX : canonicalAmbient N M X ∈ ambientCube N M
  · rw [Set.indicator_of_mem hX]
    exact congrArg f (ambientProjection_canonical N M X)
  · rw [Set.indicator_of_notMem hX]
    exact (image_eq_zero_of_notMem_tsupport
      (fun h => hX (canonical_mem_cube (hs h)))).symm

end SFLean.Full.W.F2MAG001
