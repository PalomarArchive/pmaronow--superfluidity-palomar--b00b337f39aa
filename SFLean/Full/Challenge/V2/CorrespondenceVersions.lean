module

public import SFLean.Full.Challenge.V2.WindingDefinitions
public import SFLean.Full.Challenge.V2.NormalDefinitions
public import SFLean.Full.Challenge.V2.StiffnessDefinitions
public import SFLean.Full.Challenge.V2.NCRIDefinitions
public import SFLean.Full.Challenge.WindingChallenge
public import SFLean.Full.Challenge.NormalChallenge
public import SFLean.Full.Challenge.StiffnessChallenge
public import SFLean.Full.Challenge.NCRIChallenge
public import SFLean.Full.Challenge.V2.CorrespondenceSCNCRIOperators
public import SFLean.Full.Challenge.CorrespondenceSCNCRIOperators

@[expose] public section

/-! The primary targets retain the campaign statements and their fixed threshold. -/
namespace SFLean.Full.Challenge.V2.CorrespondenceVersions

theorem winding_target_eq : Winding.WindingChallengeStatement =
    SFLean.Full.Challenge.Winding.WindingChallengeStatement := rfl

theorem normal_target_eq : Normal.NormalChallengeStatement =
    SFLean.Full.Challenge.Normal.NormalChallengeStatement := rfl

theorem stiffness_package_eq (alpha0 : ℝ) : Stiffness.StiffnessPackageStatement alpha0 =
    SFLean.Full.Challenge.Stiffness.StiffnessPackageStatement alpha0 := rfl

theorem ncri_package_eq (alpha0 : ℝ) : NCRI.NCRIPackageStatement alpha0 =
    SFLean.Full.Challenge.NCRI.NCRIPackageStatement alpha0 := by
  simp only [NCRI.NCRIPackageStatement, SFLean.Full.Challenge.NCRI.NCRIPackageStatement,
    NCRI.NCRIAsymptoticStatement, SFLean.Full.Challenge.NCRI.NCRIAsymptoticStatement,
    NCRI.NCRIUniformStatement, SFLean.Full.Challenge.NCRI.NCRIUniformStatement,
    CorrespondenceSCNCRIOperators.ncriFraction_eq,
    SFLean.Full.Challenge.CorrespondenceSCNCRIOperators.ncriFraction_eq]
  rfl

def stiffnessToOld (s : Stiffness.SpatialData) : SFLean.Full.Challenge.Stiffness.SpatialData :=
  ⟨s.alpha0, s.ell, s.theta, s.b, s.Creg⟩

def stiffnessFromOld (s : SFLean.Full.Challenge.Stiffness.SpatialData) : Stiffness.SpatialData :=
  ⟨s.alpha0, s.ell, s.theta, s.b, s.Creg⟩

def ncriToOld (s : NCRI.SpatialData) : SFLean.Full.Challenge.NCRI.SpatialData :=
  ⟨s.alpha0, s.ell, s.theta, s.b, s.Creg⟩

def ncriFromOld (s : SFLean.Full.Challenge.NCRI.SpatialData) : NCRI.SpatialData :=
  ⟨s.alpha0, s.ell, s.theta, s.b, s.Creg⟩

theorem stiffness_target_iff : Stiffness.StiffnessChallengeStatement ↔
    SFLean.Full.Challenge.Stiffness.StiffnessChallengeStatement := by
  constructor
  · intro h s hnum hsupply
    exact h (stiffnessFromOld s) hnum hsupply
  · intro h s hnum hsupply
    exact h (stiffnessToOld s) hnum hsupply

theorem ncri_target_iff : NCRI.NCRIChallengeStatement ↔
    SFLean.Full.Challenge.NCRI.NCRIChallengeStatement := by
  constructor
  · intro h s hnum hsupply
    exact (ncri_package_eq s.alpha0).mp (h (ncriFromOld s) hnum hsupply)
  · intro h s hnum hsupply
    exact (ncri_package_eq s.alpha0).mpr (h (ncriToOld s) hnum hsupply)

theorem stiffness_checkpoint_preserves_witness (h : Stiffness.StiffnessChallengeStatement)
    (s : Stiffness.SpatialData) (hnum : Stiffness.NumericalLocalConditions s)
    (hsupply : Stiffness.TorusJointSupply s) :
    ∃ t : Stiffness.SpatialData, t = s ∧ Stiffness.NumericalLocalConditions t ∧
      Stiffness.TorusJointSupply t ∧ Stiffness.StiffnessPackageStatement t.alpha0 :=
  ⟨s, rfl, hnum, hsupply, h s hnum hsupply⟩

end SFLean.Full.Challenge.V2.CorrespondenceVersions
