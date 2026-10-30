module

public import SFLean.Full.NCRI.AreaInputs
public import SFLean.W.ARW001.PolygonRotation
public import SFLean.W.ARW003.LimitTransforms

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.LNX007

open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem singleLeftSum_rotation (m : ℕ) (a : R3) (Q : Orthogonal)
    (hQ : determinant Q = 1) (x : Path) :
    singleLeftSum m (Q a) (rotatePath Q x) = Q (singleLeftSum m a x) := by
  simp only [singleLeftSum, rotatePath, ContinuousMap.coe_mk, ← Q.map_sub,
    SFLean.Full.W.ARW001.cross3_rotation, hQ, one_smul, ← map_sum, map_smul]

theorem singleArea_rotation (a : R3) (Q : Orthogonal)
    (hQ : determinant Q = 1) (x : Path) :
    singleArea (Q a) (rotatePath Q x) = Q (singleArea a x) := by
  exact SFLean.Full.W.ARW003.singleArea_transform Q.continuous Q.symm.continuous
    Q.symm_apply_apply (map_zero Q) (fun m => singleLeftSum_rotation m a Q hQ x)

theorem area_rotation (N : ℕ) (Q : SFLean.Full.NCRI.Rotation)
    (hQ : SFLean.Full.NCRI.properRotation Q) (x : SFLean.Full.NCRI.Sample N) :
    SFLean.Full.NCRI.area N (SFLean.Full.NCRI.rotatedSample Q x) =
      Q (SFLean.Full.NCRI.area N x) := by
  change (∑ i, singleArea 0 (rotatePath Q (containerParticlePath N x.2 i))) =
    Q (∑ i, singleArea 0 (containerParticlePath N x.2 i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [map_zero] using singleArea_rotation 0 Q hQ (containerParticlePath N x.2 i)

theorem RotationAreaStatement_holds : SFLean.Full.NCRI.RotationAreaStatement := by
  intro Ω N L a T Q _ _ _ _ hQ
  exact Filter.Eventually.of_forall (area_rotation N Q hQ)

end SFLean.Full.W.LNX007
