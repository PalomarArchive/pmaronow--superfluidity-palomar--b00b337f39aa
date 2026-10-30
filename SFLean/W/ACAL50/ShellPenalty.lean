module

public import SFLean.W.ACAL50.ColorSum

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.ACAL50
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Fix2.THM1 SFLean.Full.Contrib.ACAL50

theorem shellPenalty_at_of_retention
    (hretcell : ColorCellRetentionStatement) (hretclose : ColorCloseRetentionStatement)
    (p : Parameters) (b a Cinc C Cmask : ℝ)
    (hp : spatialRegime p b) (ha : 0 < a) (hC : 0 < C) (hmask : 0 < Cmask)
    (hc : 3*a ≤ cubeConstant) (hn : 3*a ≤ nearConstant)
    (hmasks : SFLean.Full.Thermal.Spatial.ShellMasksStatement Cmask)
    (hent : KineticEntropyStatement (1/3) C) (hvar : GibbsVariationStatement p)
    (he : EnergyTargetStatement p (lowerConstant p.geometry) Cinc)
    (htwo : TwoColorStatement p) (hcount : ColorCountStatement p)
    (hcell : CellEnergyStatement) (hnear : NearEnergyStatement) :
    ShellPenaltyAtStatementV2 p b a (Cinc+3)
      (C+C*Cmask+|Real.log (1-Real.exp (-1))|+1) Cmask := by
  intro A hA hsites J hJ W hW σ hσ hk h hh
  obtain ⟨O, m, hm⟩ := hmasks p.geometry hp.1.1 A hA hsites h hh
  have hbounds : ShellMaskBoundsStatementV2 p.geometry A h Cmask O m := hm
  have hS := (hent (by norm_num) p.geometry hp.1.1 (radius p) J univ σ isOpen_univ
    (region_measure_finite hp.1.1 univ) hσ hk p.T hp.1.2.2.2.1).1
  obtain ⟨l, hl, hv, hcompare⟩ := htwo J O m σ hm.1 hm.2.1 hσ hk hS
  have hsum := color_sum_lower p b a Cinc C hp hc hn hent hvar he hcell hnear hJ
    hm.1 hm.2.1 hW hσ hl hv hcount (hcompare W (smallField_bounded hW))
  have hkeepcell := hretcell p hp.1 J A h Cmask O m σ l hA hsites hh hbounds hσ hk hl hv
  have hkeepclose :
      (if 8 ≤ h then expect σ (localizedClose p.geometry A (scale p b)) else 0) ≤
        ∑ j, l.weight j * expect (l.inside j)
          (fun X => (nearCount p.geometry Finset.univ (scale p b) X : ℝ)) := by
    split_ifs with h8
    · exact hretclose p b hp J A h Cmask O m σ l hA hsites h8 hbounds hσ hk hl hv
    · exact Finset.sum_nonneg fun j _ => mul_nonneg (hv.1 j)
        (integral_nonneg fun _ => by positivity)
  have hr : 0 < radius p := div_pos hp.1.2.2.1 hp.1.2.2.2.2
  have hpc := mul_le_mul_of_nonneg_left hkeepcell (mul_nonneg ha.le hr.le)
  have hpn := mul_le_mul_of_nonneg_left hkeepclose
    (mul_nonneg (mul_nonneg ha.le hp.1.2.2.1.le)
      (pow_nonneg (inv_nonneg.mpr hp.2.2.2.2.1.le) 3))
  have hmean := (hcount J O m σ l hm.2.1 hσ hl hv).1
  rw [hmean] at hsum
  have hmean0 : 0 ≤ expect σ (particleSum (fun x => m.inside x^2)) :=
    integral_nonneg fun X => Finset.sum_nonneg fun i _ => sq_nonneg (m.inside (X i))
  have hlinear :
      (Cinc*p.alpha+2*p.T+1)*expect σ (particleSum (fun x => m.inside x^2)) ≤
        (Cinc+3)*p.alpha*expect σ (particleSum (fun x => m.inside x^2)) := by
    apply mul_le_mul_of_nonneg_right _ hmean0
    nlinarith only [hp.2.1, hp.2.2.2.1]
  have hbudget := entropy_shell_budget p C Cmask h A hp.1 hp.2.1 hp.2.2.2.1
    hC hmask hh hA hm.2.2.1
  refine ⟨O, m, hbounds, ?_⟩
  change a*radius p*expect σ (shellPairs p.geometry A h) +
    a*p.alpha*b⁻¹^3*(if 8 ≤ h then expect σ (localizedClose p.geometry A (scale p b)) else 0) -
    (Cinc+3)*p.alpha*expect σ (particleSum (fun x => m.inside x^2)) -
    expect σ (particleSum (maskCost m)) -
    (C+C*Cmask+|Real.log (1-Real.exp (-1))|+1)*p.alpha*(h+4)^3*(A.card : ℝ) ≤
      functional p W σ - freeEnergy p J W
  nlinarith only [hsum, hpc, hpn, hlinear, hbudget]

theorem ShellPenaltyStatement_of_retention
    (hretcell : ColorCellRetentionStatement) (hretclose : ColorCloseRetentionStatement) :
    SFLean.Full.Contrib.ACAL.ShellPenaltyStatement := by
  intro hweak hshell hke Cinc hinc
  obtain ⟨Cmask, hmask, hmasks⟩ := hshell
  obtain ⟨C, hC, hent⟩ := hke (1/3) (by norm_num)
  let a := min cubeConstant nearConstant / 3
  have hcube : 0 < cubeConstant := by unfold cubeConstant; positivity
  have hnear : 0 < nearConstant := by unfold nearConstant; positivity
  have ha : 0 < a := div_pos (lt_min hcube hnear) (by norm_num)
  have hc : 3*a ≤ cubeConstant := by dsimp only [a]; nlinarith [min_le_left cubeConstant nearConstant]
  have hn : 3*a ≤ nearConstant := by dsimp only [a]; nlinarith [min_le_right cubeConstant nearConstant]
  refine ⟨a, Cinc+3, C+C*Cmask+|Real.log (1-Real.exp (-1))|+1, Cmask, C,
    ha, by positivity, by positivity, hmask, hC, hent, ?_⟩
  intro p b hp he htwo hcount hcell hnear
  obtain ⟨d, hd, _⟩ := SFLean.Full.W.ACAL.basis_of_leaves hweak
    SFLean.Full.W.ACAL.MinmaxIdentificationStatement_holds p hp.1.1
  exact shellPenalty_at_of_retention hretcell hretclose p b a Cinc C Cmask hp ha hC hmask hc hn
    hmasks hent (SFLean.Full.W.THX005.gibbsVariation_of_minmax p d hd)
    he htwo hcount hcell hnear

end SFLean.Full.W.ACAL50
