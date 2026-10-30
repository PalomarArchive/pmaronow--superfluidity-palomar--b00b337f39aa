module

public import SFLean.Full.Operators.HeatAssembly

@[expose] public section

/-! Twice continuous differentiability follows from dominated path trace integrals. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

theorem freeEnergyC2Transfer : FreeEnergyC2TransferStatement := by
  intro T Z hZ hc
  have heq : (fun x => freeEnergy T (Z x)) =
      (fun x => -T.val * Real.log (Z x).toReal) := by
    funext x
    simp only [freeEnergy, ite_eq_left (hZ x)]
  rw [heq]
  exact contDiff_const.mul (hc.log (fun x =>
    (ENNReal.toReal_pos (hZ x).1 (hZ x).2).ne'))

section Paths
variable {P : Type*} [MeasurableSpace P]

theorem torusC2 (ν : TorusPathLaw P) (w : TorusWinding P) (K : TorusBoseKernel)
    (hheat : TorusHeatTraceStatement) (hFK : TorusBoseTraceIdentityStatement ν K)
    (hmoment : TorusWindingMomentStatement ν w)
    (hphase : TorusTwistCharacteristicStatement ν w)
    (hdom : TwistDerivativeDominationStatement (P := P))
    (hintegral : DominatedC2IntegralStatement (P := P)) : TorusC2Statement := by
  have hmass := hFK.2
  intro N hN L a T ha hne
  let Z := fun θ => torusPartition N L a T (axialTwist θ)
  have ht : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hZ : ∀ θ, Z θ ≠ 0 ∧ Z θ ≠ ⊤ := by
    intro θ
    have hh := hheat N hN L a ha hne (axialTwist θ) T.val⁻¹ ht
    exact ⟨ne_of_gt hh.1, hh.2.1⟩
  have hfinite : ν N L a T Set.univ ≠ ⊤ := by
    rw [← hmass N hN L a T ha hne]
    exact (hheat N hN L a ha hne 0 T.val⁻¹ ht).2.1
  obtain ⟨hsmooth, hmeas, hbound⟩ :=
    hdom (ν N L a T) (w N L a T) hfinite (hmoment N hN L a T ha hne)
  have hi := hintegral (ν N L a T) (fun θ p => twistPhase (w N L a T p) θ)
    hsmooth hmeas hbound
  have heq : (fun θ => (Z θ).toReal) =
      (fun θ => (∫ p, twistPhase (w N L a T p) θ ∂ν N L a T).re) := by
    funext θ
    exact congrArg Complex.re (hphase hheat hmass N hN L a T ha hne θ).2
  have hreal : ContDiff ℝ 2 (fun θ => (Z θ).toReal) := heq ▸ hi
  exact freeEnergyC2Transfer T Z hZ hreal

theorem containerC2 (ν : ContainerPathLaw P) (area radiusTime : ContainerPathObservable P) (K : ContainerBoseKernel)
    (hheat : ContainerHeatTraceStatement) (hFK : ContainerBoseTraceIdentityStatement ν K)
    (hmoment : ContainerRotationMomentStatement ν area radiusTime)
    (hphase : ContainerRotationCharacteristicStatement ν area radiusTime)
    (hdom : RotationDerivativeDominationStatement (P := P))
    (hintegral : DominatedC2IntegralStatement (P := P)) : ContainerC2Statement := by
  have hmass := hFK.2
  intro N hN U a T hopen hb ha hne n center hn
  let Z := fun ω => containerPartition N U a T n center ω
  have ht : 0 < T.val⁻¹ := inv_pos.mpr T.property
  have hZ : ∀ ω, Z ω ≠ 0 ∧ Z ω ≠ ⊤ := by
    intro ω
    have hh := hheat N hN U a hopen hb ha hne n center hn ω T.val⁻¹ ht
    exact ⟨ne_of_gt hh.1, hh.2.1⟩
  have hfinite : ν N U a T Set.univ ≠ ⊤ := by
    rw [← hmass N hN U a T hopen hb ha hne n center]
    exact (hheat N hN U a hopen hb ha hne n center hn 0 T.val⁻¹ ht).2.1
  obtain ⟨harea, hmeasR, hR⟩ := hmoment N hN U a T hopen hb ha hne n center hn
  obtain ⟨hsmooth, hmeas, hbound⟩ := hdom (ν N U a T)
    (area N U a T n center) (radiusTime N U a T n center) hfinite harea hmeasR hR
  have hi := hintegral (ν N U a T)
    (fun ω p => rotationPhase (area N U a T n center p) (radiusTime N U a T n center p) ω)
    hsmooth hmeas hbound
  have heq : (fun ω => (Z ω).toReal) =
      (fun ω => (∫ p, rotationPhase (area N U a T n center p)
        (radiusTime N U a T n center p) ω ∂ν N U a T).re) := by
    funext ω
    exact congrArg Complex.re
      (hphase hheat hmass hmoment N hN U a T hopen hb ha hne n center hn ω).2
  have hreal : ContDiff ℝ 2 (fun ω => (Z ω).toReal) := heq ▸ hi
  exact freeEnergyC2Transfer T Z hZ hreal
end Paths

end SFLean.Full.Operators
