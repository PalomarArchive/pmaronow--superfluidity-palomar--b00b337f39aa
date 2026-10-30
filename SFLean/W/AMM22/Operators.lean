module

public import SFLean.W.AMM22.Symmetry
public import SFLean.W.SDX039.InvariantHeatRestriction

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open SFLean.Full.Thermal.Sandwich SFLean.Full.Contrib.AMM

namespace SFLean.Full.W.AMM22

section Abstract
variable {H F E D : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

/-- Projection compatibility upgrades restriction compatibility to adjoint compatibility. -/
theorem adjoint_intertwining (i : H →ₗᵢ[ℂ] E) (j : F →ₗᵢ[ℂ] D)
    (V : E →L[ℂ] D) (v : H →L[ℂ] F)
    (hv : j.toContinuousLinearMap.comp v = V.comp i.toContinuousLinearMap)
    (hP : (j.toContinuousLinearMap.comp j.toContinuousLinearMap.adjoint).comp V =
      V.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint)) :
    V.adjoint.comp j.toContinuousLinearMap =
      i.toContinuousLinearMap.comp v.adjoint := by
  have hadj := congrArg (fun T : E →L[ℂ] D => T.adjoint) hP
  simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint] at hadj
  have hres := congrArg (fun T : H →L[ℂ] D => T.adjoint) hv
  simp only [ContinuousLinearMap.adjoint_comp] at hres
  ext f
  have hj : j.toContinuousLinearMap.adjoint (j f) = f := by
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      one_apply_eq_self] using congrArg (fun T : F →L[ℂ] F => T f) j.adjoint_comp_self
  have hfix := congrArg (fun T : D →L[ℂ] E => T (j f)) hadj
  simp only [ContinuousLinearMap.comp_apply, hj] at hfix
  have hc := congrArg (fun T : D →L[ℂ] H => T (j f)) hres
  simp only [ContinuousLinearMap.comp_apply, hj] at hc
  change V.adjoint (j f) = i (v.adjoint f)
  exact hfix.trans (congrArg i hc.symm)

/-- A symmetric invariant restriction commutes with its orthogonal projection. -/
theorem reducing_of_intertwining (i : H →ₗᵢ[ℂ] E)
    (A : E →L[ℂ] E) (B : H →L[ℂ] H) (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (hi : i.toContinuousLinearMap.comp B = A.comp i.toContinuousLinearMap) :
    A.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
      (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).comp A := by
  have hadj := congrArg (fun T : H →L[ℂ] E => T.adjoint) hi
  simp only [ContinuousLinearMap.adjoint_comp, hA.clm_adjoint_eq,
    hB.clm_adjoint_eq] at hadj
  calc
    A.comp (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint) =
        (A.comp i.toContinuousLinearMap).comp i.toContinuousLinearMap.adjoint :=
      (ContinuousLinearMap.comp_assoc _ _ _).symm
    _ = (i.toContinuousLinearMap.comp B).comp i.toContinuousLinearMap.adjoint := by rw [hi]
    _ = i.toContinuousLinearMap.comp (B.comp i.toContinuousLinearMap.adjoint) :=
      ContinuousLinearMap.comp_assoc _ _ _
    _ = i.toContinuousLinearMap.comp (i.toContinuousLinearMap.adjoint.comp A) := by rw [hadj]
    _ = (i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint).comp A :=
      (ContinuousLinearMap.comp_assoc _ _ _).symm

end Abstract

/-- The labelled colored pullback restricts to the prescribed symmetric tested operator. -/
theorem labelled_tested_intertwining (a : Application) (M : ColorMaps a)
    (hM : MapsLinked a M) (hB : ColorBounds a.pathJob.geometry)
    (hperm : PermutationInvariantLaw a.pathJob.geometry)
    (D : SFLean.Full.Fix2.SAND.SectorData (d := 3) a.pathJob.geometry)
    (hD : SFLean.Full.Fix2.SAND.PathDirichletLinked a.pathJob D.K)
    {J : Type} (K : Hamiltonian (Colored a) J) (hK : ColorHeatLinked a D K)
    {t : ℝ} (ht : 0 < t) :
    (originalInclusion a).toContinuousLinearMap.comp
      (M.V.adjoint.comp ((heat K t).comp M.V)) =
    (M.labelled.adjoint.comp
      ((heat (SFLean.Full.W.SDX035.finiteSumHamiltonian D.K) t).comp M.labelled)).comp
        (originalInclusion a).toContinuousLinearMap := by
  have hsum := SFLean.Full.W.SDX035.finiteSumHamiltonian_heatRegular D.K hD.1
  have hh := SFLean.Full.W.SDX039.InvariantHeatRestrictionStatement_holds
    K (SFLean.Full.W.SDX035.finiteSumHamiltonian D.K) (colorInclusion a)
    hK.1 hsum hK.2.1 hK.2.2 t ht.le
  have hv := hM.2.2.2.1
  have hvadj := adjoint_intertwining (originalInclusion a) (colorInclusion a)
    M.labelled M.V hv (colorMap_projection a M hM hB hperm)
  apply ContinuousLinearMap.ext
  intro f
  have hvf := congrArg (fun T : Original a →L[ℂ] ColoredLabelled a.pathJob.geometry => T f) hv
  have hhf := congrArg (fun T : Colored a →L[ℂ] ColoredLabelled a.pathJob.geometry =>
    T (M.V f)) hh
  have haf := congrArg (fun T : Colored a →L[ℂ] OriginalLabelled a.pathJob.geometry =>
    T (heat K t (M.V f))) hvadj
  simp only [ContinuousLinearMap.comp_apply] at hvf hhf haf ⊢
  exact haf.symm.trans (congrArg M.labelled.adjoint
    (hhf.symm.trans (congrArg (heat (SFLean.Full.W.SDX035.finiteSumHamiltonian D.K) t) hvf)))

end SFLean.Full.W.AMM22
