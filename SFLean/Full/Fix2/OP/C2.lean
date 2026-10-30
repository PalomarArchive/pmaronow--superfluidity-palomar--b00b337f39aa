module

public import SFLean.Full.Fix2.OP.PathSplits
public import SFLean.Full.Operators.C2Assembly

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open SFLean.Full.Defs
open SFLean.Full.Operators
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Fix2.OP

theorem torusC2FromV2
    (hheat : TorusHeatTraceStatement) (hFK : TorusBoseTraceIdentityStatementV2)
    (hmoment : TorusWindingMomentStatementV2) (hphase : TorusTwistCharacteristicStatementV2)
    (hdom : ∀ N L, TwistDerivativeDominationStatement (P := Paths.Sample N L))
    (hintegral : ∀ N L, DominatedC2IntegralStatement (P := Paths.Sample N L)) : TorusC2Statement := by
  have hmass := hFK.2.2
  intro N hN L a T ha hne
  let Z := fun θ => torusPartition N L a T (axialTwist θ)
  have ht : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hZ : ∀ θ, Z θ ≠ 0 ∧ Z θ ≠ ⊤ := by
    intro θ
    have hh := hheat N hN L a ha hne (axialTwist θ) T.val⁻¹ ht
    exact ⟨ne_of_gt hh.1, hh.2.1⟩
  have hfinite : torusLoopLaw N L a T Set.univ ≠ ⊤ := by
    rw [← hmass N hN L a T ha hne]
    exact (hheat N hN L a ha hne 0 T.val⁻¹ ht).2.1
  obtain ⟨hsmooth, hmeas, hbound⟩ :=
    hdom N L (torusLoopLaw N L a T) (firstWinding N L) hfinite (hmoment N hN L a T ha hne)
  have hi := hintegral N L (torusLoopLaw N L a T) (fun θ p => twistPhase (firstWinding N L p) θ)
    hsmooth hmeas hbound
  have heq : (fun θ => (Z θ).toReal) =
      (fun θ => (∫ p, twistPhase (firstWinding N L p) θ ∂torusLoopLaw N L a T).re) := by
    funext θ
    exact congrArg Complex.re (hphase hheat hmass N hN L a T ha hne θ).2
  have hreal : ContDiff ℝ 2 (fun θ => (Z θ).toReal) := heq ▸ hi
  exact freeEnergyC2Transfer T Z hZ hreal

theorem containerC2FromV2
    (hheat : ContainerHeatTraceStatement) (hFK : ContainerBoseTraceIdentityStatementV2)
    (hmoment : ContainerRotationMomentStatementV2)
    (hphase : ContainerRotationCharacteristicStatementV2)
    (hdom : ∀ N, RotationDerivativeDominationStatement (P := Paths.ContainerSample N))
    (hintegral : ∀ N, DominatedC2IntegralStatement (P := Paths.ContainerSample N)) : ContainerC2Statement := by
  have hmass := hFK.2.2
  intro N hN U a T hopen hb ha hne n center hn
  let Z := fun ω => containerPartition N U a T n center ω
  have ht : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hZ : ∀ ω, Z ω ≠ 0 ∧ Z ω ≠ ⊤ := by
    intro ω
    have hh := hheat N hN U a hopen hb ha hne n center hn ω T.val⁻¹ ht
    exact ⟨ne_of_gt hh.1, hh.2.1⟩
  have hfinite : containerLoopLaw N U a T Set.univ ≠ ⊤ := by
    rw [← hmass N hN U a T hopen hb ha hne n center]
    exact (hheat N hN U a hopen hb ha hne n center hn 0 T.val⁻¹ ht).2.1
  obtain ⟨harea, hmeasR, hR⟩ := hmoment N hN U a T hopen hb ha hne n center hn
  obtain ⟨hsmooth, hmeas, hbound⟩ := hdom N (containerLoopLaw N U a T)
    (projectedArea N n center) (radiusTime N T n center) hfinite harea hmeasR hR
  have hi := hintegral N (containerLoopLaw N U a T)
    (fun ω p => rotationPhase (projectedArea N n center p) (radiusTime N T n center p) ω)
    hsmooth hmeas hbound
  have heq : (fun ω => (Z ω).toReal) =
      (fun ω => (∫ p, rotationPhase (projectedArea N n center p)
        (radiusTime N T n center p) ω ∂containerLoopLaw N U a T).re) := by
    funext ω
    exact congrArg Complex.re
      (hphase hheat hmass hmoment N hN U a T hopen hb ha hne n center hn ω).2
  have hreal : ContDiff ℝ 2 (fun ω => (Z ω).toReal) := heq ▸ hi
  exact freeEnergyC2Transfer T Z hZ hreal

end SFLean.Full.Fix2.OP
