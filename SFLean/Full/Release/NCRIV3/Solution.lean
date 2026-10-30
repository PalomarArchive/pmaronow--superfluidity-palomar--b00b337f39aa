module

public import SFLean.Full.Contrib.SPECF.FoundationCorrespondence
public import SFLean.Full.Contrib.CC01.NCRISolution

@[expose] public section

namespace SFLean.Full.Release.NCRIV3.Solution

theorem theorem_1_2 : SFLean.Full.Challenge.V3.Foundation.NCRIGivenFKStatement := by
  intro h
  exact SFLean.Full.Contrib.CC01.NCRISolution.theorem_1_2_of_S01
    (SFLean.Full.Contrib.SPECF.S01_of_container h)

theorem theorem_1_2_of_S01 : SFLean.Full.Challenge.V3.Foundation.NCRIGivenS01Statement :=
  SFLean.Full.Contrib.CC01.NCRISolution.theorem_1_2_of_S01

theorem theorem_1_2_of_HFK (h : SFLean.Full.Contrib.BHYP.FeynmanKacStatement) :
    SFLean.Full.Challenge.V2.NCRI.NCRIChallengeStatement :=
  theorem_1_2 (SFLean.Full.Contrib.SPECF.container_of_HFK h)

end SFLean.Full.Release.NCRIV3.Solution
