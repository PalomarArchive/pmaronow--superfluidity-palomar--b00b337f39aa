module

public import SFLean.Full.Contrib.AMM.Model

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.DEDUP203

open SFLean.Full.Defs.Paths (Start)
open SFLean.Full.Thermal.Slab
open SFLean.Full.Fix2.SAND

theorem symmetricKernel_zero_left (g : Geometry) (N : ℕ) (r u : ℝ)
    (hg : IsOpen (physicalRegion g)) (X Y : Start N)
    (hX : X ∉ allowed g N r) : symmetricKernel g N r u X Y = 0 := by
  have hz (π : Equiv.Perm (Fin N)) :
      labelledKernel g N r u X (fun i => Y (π i)) = 0 := by
    rw [SFLean.Full.W.F2SAN006.labelled_symmetry g N r u hg]
    exact SFLean.Full.W.F2SAN006.labelled_zero_right g N r u _ X hX
  simp only [symmetricKernel, hz, Finset.sum_const_zero, mul_zero]

/-- The native half-time product integral uses the restricted configuration law. -/
theorem half_kernel_partition (P : PathJob) (hP : P.Valid) (t : ℝ) (ht : 0 < t) :
    (∫⁻ xy : Start P.q.N × Start P.q.N,
      symmetricKernel P.q.geometry P.q.N (radius P.q) t xy.2 xy.1 *
        symmetricKernel P.q.geometry P.q.N (radius P.q) t xy.1 xy.2
      ∂P.law.prod P.law) =
      partitionAt P.q.geometry P.q.N (radius P.q) (2 * t) := by
  let : SFinite (positionLaw P.q.geometry P.q.N) :=
    SFLean.Full.W.F2SAN006.positionLaw_sfinite P.q.geometry P.q.N
  have hg := SFLean.Full.W.F2SAN006.valid_region_open P hP
  let f : Start P.q.N × Start P.q.N → ℝ≥0∞ := fun xy =>
    symmetricKernel P.q.geometry P.q.N (radius P.q) t xy.2 xy.1 *
      symmetricKernel P.q.geometry P.q.N (radius P.q) t xy.1 xy.2
  let A := allowed P.q.geometry P.q.N (radius P.q)
  have hs : Function.support f ⊆ A ×ˢ A := by
    intro xy hxy
    change f xy ≠ 0 at hxy
    by_cases hX : xy.1 ∈ A
    · by_cases hY : xy.2 ∈ A
      · exact ⟨hX, hY⟩
      · exact (hxy (by
          dsimp only [f]
          rw [symmetricKernel_zero_left _ _ _ _ hg _ _ hY, zero_mul])).elim
    · exact (hxy (by
        dsimp only [f]
        rw [symmetricKernel_zero_left _ _ _ _ hg _ _ hX, mul_zero])).elim
  have hm := SFLean.Full.W.F2SAN006.measurable_symmetricKernel
    P.q.geometry P.q.N (radius P.q) t hg
  have hfm : Measurable f := (hm.comp measurable_swap).mul hm
  change (∫⁻ xy, f xy ∂P.law.prod P.law) = _
  rw [SFLean.Full.W.F2SAN006.law_eq, Measure.prod_restrict,
    setLIntegral_eq_of_support_subset hs, lintegral_prod f hfm.aemeasurable]
  unfold partitionAt
  apply lintegral_congr
  intro X
  have he (Y : Start P.q.N) : f (X, Y) =
      symmetricKernel P.q.geometry P.q.N (radius P.q) t X Y *
        symmetricKernel P.q.geometry P.q.N (radius P.q) t Y X := mul_comm _ _
  simp_rw [he]
  rw [SFLean.Full.W.F2SAN006.symmetric_split _ _ _ _ _ hg ht ht,
    show t + t = 2 * t by ring]

end SFLean.Full.W.DEDUP203
