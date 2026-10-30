module

public import SFLean.W.ARW024.FiniteDrift
public import SFLean.Full.Area.AlgebraProofs
public import SFLean.W.PATH001.Mesh

@[expose] public section

noncomputable section
open scoped BigOperators

namespace SFLean.Full.W.ARW024

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem bridgePath_affine_value (t : Duration) (X Y a : R3) (w : Path) (s : Time) :
    bridgePath t X Y w s-a = (X-a) +
      s.val • (Y-X-Real.sqrt (2*t.val) • w oneTime) + Real.sqrt (2*t.val) • w s := by
  change X+s.val • (Y-X)+Real.sqrt (2*t.val) • (w s-s.val • w oneTime)-a = _
  module

theorem bridgePath_affine_increment (t : Duration) (X Y : R3) (w : Path) (s r : Time) :
    bridgePath t X Y w r-bridgePath t X Y w s =
      (r.val-s.val) • (Y-X-Real.sqrt (2*t.val) • w oneTime) +
        Real.sqrt (2*t.val) • (w r-w s) := by
  change (X+r.val • (Y-X)+Real.sqrt (2*t.val) • (w r-r.val • w oneTime)) -
    (X+s.val • (Y-X)+Real.sqrt (2*t.val) • (w s-s.val • w oneTime)) = _
  module

theorem trapezoidAverage_eq_weighted (m : ℕ) (w : Path) :
    trapezoidAverage m w = (1/2 : ℝ) • ∑ k ∈ Finset.range (2^m),
      ((meshTime m (k+1)).val-(meshTime m k).val) •
        (w (meshTime m k)+w (meshTime m (k+1))) := by
  unfold trapezoidAverage
  rw [Fin.sum_univ_eq_sum_range
    (fun k => (1/2 : ℝ) • (w (meshTime m k)+w (meshTime m (k+1)))) (2^m)]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hgap := SFLean.Full.W.PATH001.meshTime_gap m ⟨k, Finset.mem_range.mp hk⟩
  change (meshTime m (k+1)).val-(meshTime m k).val = 1/(2 : ℝ)^m at hgap
  rw [hgap]
  simp only [one_div]
  module

theorem BridgeFiniteCorrectionStatement_holds :
    SFLean.Full.Area.BridgeFiniteCorrectionStatement := by
  intro w hw m t X Y a
  have hs0 : (meshTime m 0).val = 0 := by rw [(mesh_endpoints m).1]; rfl
  have hsn : (meshTime m (2^m)).val = 1 := by rw [(mesh_endpoints m).2]; rfl
  have hw0 : w (meshTime m 0) = 0 := by rw [(mesh_endpoints m).1, hw]
  have h := pinned_affine_area (2^m) (fun k => (meshTime m k).val)
    (fun k => w (meshTime m k)) (X-a) (Y-X) (Real.sqrt (2*t.val)) hs0 hsn hw0
  rw [(mesh_endpoints m).2, ← trapezoidAverage_eq_weighted] at h
  have hc : Real.sqrt (2*t.val)^2 = 2*t.val :=
    Real.sq_sqrt (mul_nonneg (by norm_num) t.property.le)
  rw [hc] at h
  simp only [singleLeftSum, finiteBridgeCorrection, bridgePath_affine_increment]
  simpa only [bridgePath_affine_value, sub_zero] using h

end SFLean.Full.W.ARW024
