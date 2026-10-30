module

public import SFLean.W.UFK16S.LocalDuhamel
public import SFLean.W.UFK16S.MomentReduction
public import SFLean.W.UFK16S.TaylorPointwise

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace SFLean.Full.W.UFK16S
open Contrib.UFK Contrib.UFK16S

theorem EuclideanFieldInsertionStatement_of_local
    (hlocal : EuclideanFieldLocalDefectStatement) :
    EuclideanFieldInsertionStatement := by
  intro ι _ _ κ hκ G hG V hV M hM hb P₀ P hp₀ he₀ hp he B g t ht
  exact duhamel_normalized_of_local he₀ he B
    (hlocal ι κ hκ G hG V hV M hM hb P₀ P hp₀ he₀ hp he) g t ht

theorem EuclideanFieldInsertionStatement_of_residuals
    (hmoment : EuclideanLinearBridgeMomentStatement)
    (htaylor : EuclideanBridgeTaylorPairBoundStatement) :
    EuclideanFieldInsertionStatement :=
  EuclideanFieldInsertionStatement_of_local
    (EuclideanFieldLocalDefectStatement_of_moments hmoment htaylor)

end SFLean.Full.W.UFK16S
