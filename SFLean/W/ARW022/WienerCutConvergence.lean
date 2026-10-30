module

public import SFLean.Full.Area.PartitionNodes

@[expose] public section

/-! Convergence on the pieces of a fixed finite time partition. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace SFLean.Full.W.ARW022

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem normalizedSegment_converges_iff
    (hAlgebra : AlgebraPackageStatement) (u v : Time) (huv : u.val < v.val)
    (w : Path) (a : R3) :
    converges
      ((Real.sqrt (v.val - u.val))⁻¹ • a +
        (-((Real.sqrt (v.val - u.val))⁻¹)) • w u)
      (normalizedSegment u v w) ↔ converges a (segment u v w) := by
  have hscale : (Real.sqrt (v.val - u.val))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.2 (sub_pos.2 huv)).ne'
  exact hAlgebra.2.2.2.2.2.2.1 a
    ((-((Real.sqrt (v.val - u.val))⁻¹)) • w u)
    ((Real.sqrt (v.val - u.val))⁻¹) (segment u v w) hscale

theorem ae_segment_converges
    (hAlgebra : AlgebraPackageStatement) (hWiener : WienerConvergenceStatement)
    (hLaw : SegmentWienerLawStatement) (u v : Time) (huv : u.val < v.val) :
    ∀ᵐ w ∂wiener3, ∀ a : R3, converges a (segment u v w) := by
  have hnormalized := (hLaw u v huv).quasiMeasurePreserving.ae hWiener.1
  filter_upwards [hnormalized] with w hw
  intro a
  apply (normalizedSegment_converges_iff hAlgebra u v huv w a).mp
  exact ⟨_, hw.2 _⟩

theorem WienerCutConvergenceStatement_holds :
    SFLean.Full.Area.WienerCutConvergenceStatement := by
  intro hAlgebra hWiener hLaw n p hp
  have hpieces : ∀ k : Fin n, ∀ᵐ w ∂wiener3,
      ∀ a : R3, converges a (segment (p k.castSucc) (p k.succ) w) := by
    intro k
    exact ae_segment_converges hAlgebra hWiener hLaw
      (p k.castSucc) (p k.succ) (hp.2.2 k.castSucc_lt_succ)
  filter_upwards [ae_all_iff.2 hpieces] with w hw
  exact fun a k => hw k a

end SFLean.Full.W.ARW022
