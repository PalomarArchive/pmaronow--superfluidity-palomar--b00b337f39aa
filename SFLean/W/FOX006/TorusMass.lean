module

public import SFLean.Full.Operators.Fix.PathSplits
public import SFLean.W.PATH024.Diagonal
public import SFLean.W.PATH028.Haar
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH013.Winding
public import SFLean.W.PATH013.Domains
public import SFLean.W.OPW001.NamedLaw

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.FOX006
open SFLean.Full.Operators SFLean.Full.Operators.Fix

attribute [local irreducible] Defs.Paths.rawBose Defs.Paths.euclideanBridge
  Defs.Paths.torusBridge Defs.Paths.killedKernel Defs.Paths.sectorLaw

theorem torus_law_eq (N : ℕ) (L : Length) :
    torusLaw N L = Defs.Paths.torusLebesgue N L := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [PATH028.torusLebesgue_eq_pi]
  simp only [torusLaw, OPW001.circleLaw_eq, PATH028.circleLebesgue]

theorem TorusLoopDisintegrationStatementV2_holds :
    SFLean.Full.Operators.Fix.TorusLoopDisintegrationStatementV2 := by
  intro N _ L a T _ _
  let β := duration T
  have hj : Defs.Paths.EuclideanKernelMeasurableStatement := PATH013.measurable_euclideanBridge
  have hd := PATH013.DomainMeasurableStatement_holds
  have hm : Measurable (fun X : Configuration N L =>
      Defs.Paths.symmetrizedKernel N L a β X X) :=
    (PATH024.measurable_symmetrizedKernel hj hd N L a β).comp
      (measurable_id.prodMk measurable_id)
  change Defs.Paths.partition N L a β = _
  rw [PATH024.partition_start_integral hj hd, torus_law_eq,
    Defs.Paths.torusLebesgue,
    lintegral_map hm (PATH024.continuous_projectConfiguration N L).measurable]
  apply lintegral_congr
  intro X
  unfold Defs.Paths.symmetrizedKernel
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  exact (PATH024.killedKernel_project PATH010.BridgeRepresentativeStatement_holds
    N L a β X (fun i => X (π i))).symm

end SFLean.Full.W.FOX006
