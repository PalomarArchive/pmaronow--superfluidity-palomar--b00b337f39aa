module

public import SFLean.W.CMM22.Symmetry
public import SFLean.W.AMM22.Operators

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open SFLean.Full.Thermal.Sandwich SFLean.Full.Contrib.CMM

namespace SFLean.Full.W.CMM22

/-- The labelled heat pullback restricts to the prescribed symmetric tested operator. -/
theorem labelled_tested_intertwining (a : Application) (M : ColorMaps a)
    (hM : MapsLinked a M) (hB : ColorBounds a.geometry)
    (hperm : PermutationInvariantLaw a.geometry)
    (D : Fix2.SAND.SectorData (d := 3) a.geometry)
    (hD : Fix2.SAND.PathDirichletLinked a D.K)
    {J : Type} (K : Hamiltonian (Colored a) J) (hK : ColorHeatLinked a D K)
    {t : ℝ} (ht : 0 < t) :
    (originalInclusion a).toContinuousLinearMap.comp
      (M.V.adjoint.comp ((heat K t).comp M.V)) =
    (M.labelled.adjoint.comp
      ((heat (SDX035.finiteSumHamiltonian D.K) t).comp M.labelled)).comp
        (originalInclusion a).toContinuousLinearMap := by
  have hsum := SDX035.finiteSumHamiltonian_heatRegular D.K hD.1
  have hh := SDX039.InvariantHeatRestrictionStatement_holds
    K (SDX035.finiteSumHamiltonian D.K) (colorInclusion a)
    hK.1 hsum hK.2.1 hK.2.2 t ht.le
  have hv := hM.2.2.2.1
  have hvadj := AMM22.adjoint_intertwining (originalInclusion a) (colorInclusion a)
    M.labelled M.V hv (colorMap_projection a M hM hB hperm)
  apply ContinuousLinearMap.ext
  intro f
  have hvf := congrArg (fun T : Original a →L[ℂ] ColoredLabelled a.geometry => T f) hv
  have hhf := congrArg (fun T : Colored a →L[ℂ] ColoredLabelled a.geometry =>
    T (M.V f)) hh
  have haf := congrArg (fun T : Colored a →L[ℂ] OriginalLabelled a.geometry =>
    T (heat K t (M.V f))) hvadj
  simp only [ContinuousLinearMap.comp_apply] at hvf hhf haf ⊢
  exact haf.symm.trans (congrArg M.labelled.adjoint
    (hhf.symm.trans (congrArg (heat (SDX035.finiteSumHamiltonian D.K) t) hvf)))

end SFLean.Full.W.CMM22
