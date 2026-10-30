module

public import SFLean.Full.Challenge.V2.StiffnessDefinitions
public import SFLean.Full.Challenge.V2.NCRIDefinitions

@[expose] public section

noncomputable section
open MeasureTheory Set
namespace SFLean.Full.Challenge.V2.CorrespondenceSCStatements
def spatialToNCRI (s : Stiffness.SpatialData) : NCRI.SpatialData :=
  ⟨s.alpha0, s.ell, s.theta, s.b, s.Creg⟩
def parametersToNCRI (p : Stiffness.Thermal.Parameters) : NCRI.Thermal.Parameters :=
  ⟨p.D, p.α, p.t, p.b, p.Creg, p.ell, p.theta, p.H⟩
theorem numerical_eq (s : Stiffness.SpatialData) :
    Stiffness.NumericalLocalConditions s = NCRI.NumericalLocalConditions (spatialToNCRI s) := rfl
theorem torus_supply_eq (s : Stiffness.SpatialData) :
    Stiffness.TorusJointSupply s = NCRI.TorusJointSupply (spatialToNCRI s) := rfl
theorem container_supply_eq (s : Stiffness.SpatialData) :
    Stiffness.ContainerJointSupply s = NCRI.ContainerJointSupply (spatialToNCRI s) := rfl
theorem densityScale_eq : Stiffness.densityScale = NCRI.densityScale := rfl
theorem temperatureThreshold_eq : Stiffness.temperatureThreshold = NCRI.temperatureThreshold := rfl
theorem torusSlab_eq : Stiffness.torusSlab = NCRI.torusSlab := rfl
theorem containerSlab_eq : Stiffness.containerSlab = NCRI.containerSlab := rfl
theorem shapeScale_eq : Stiffness.shapeScale = NCRI.shapeScale := rfl
theorem containerCertificate_eq {N : ℕ} (p : Stiffness.Thermal.Parameters)
    (v : Fin 3 → ℤ) (x : Stiffness.Paths.ContainerPath N) :
    Stiffness.containerCertificate p v x = NCRI.containerCertificate (parametersToNCRI p) v x := rfl
theorem fluid_eq (N : ℕ) (hN : 0 < N) (L : Stiffness.Paths.Length) (a : ℝ)
    (T : Stiffness.Operators.Temperature) :
    Stiffness.fluid N L a T = Stiffness.Operators.superfluidFraction N hN L a T := rfl
theorem ncriFraction_of_positive (N : ℕ) (Ω : Set NCRI.Paths.R3) (L : NCRI.Paths.Length)
    (a : ℝ) (T : NCRI.Operators.Temperature) (n x0 : NCRI.Paths.R3)
    (h : 0 < NCRI.Operators.physicalClassicalInertia N Ω L a T n x0) :
    NCRI.Operators.ncriFraction N Ω L a T n x0 =
      1 - NCRI.Operators.physicalInertia N Ω L a T n x0 /
        NCRI.Operators.physicalClassicalInertia N Ω L a T n x0 := by
  exact ite_eq_left h
theorem stiffness_checkpoint (h : Stiffness.StiffnessChallengeStatement) :
    Stiffness.StiffnessCheckpointStatement := by
  rintro ⟨s, hnum, hsupply⟩
  exact ⟨s, hnum, hsupply, h s hnum hsupply⟩
theorem ncri_checkpoint (h : NCRI.NCRIChallengeStatement) : NCRI.NCRICheckpointStatement := by
  rintro ⟨s, hnum, hsupply⟩
  exact ⟨s, hnum, hsupply, h s hnum hsupply⟩
/-- The same spatial witness fixes the temperature scale for both entries. -/
theorem common_checkpoint (hS : Stiffness.StiffnessChallengeStatement)
    (hC : NCRI.NCRIChallengeStatement) (h : Stiffness.CommonThermalSupplyStatement) :
    ∃ s : Stiffness.SpatialData, Stiffness.NumericalLocalConditions s ∧
      Stiffness.TorusJointSupply s ∧ Stiffness.ContainerJointSupply s ∧
      Stiffness.StiffnessPackageStatement s.alpha0 ∧ NCRI.NCRIPackageStatement s.alpha0 := by
  rcases h with ⟨s, hnum, htorus, hcontainer⟩
  refine ⟨s, hnum, htorus, hcontainer, hS s hnum htorus, ?_⟩
  exact hC (spatialToNCRI s) hnum hcontainer
end SFLean.Full.Challenge.V2.CorrespondenceSCStatements
