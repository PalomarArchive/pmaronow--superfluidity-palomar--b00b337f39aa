module

public import SFLean.Full.Contrib.AFD.Dict
public import SFLean.W.THX005.FormEnergy
public import SFLean.W.THW051.TorusOrbital

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD13

open SFLean.Full.Thermal.Energy

theorem gibbs_weight_hasSum {p : Parameters} (d : ThermalData p.geometry)
    {j : ℕ} {W : Point → ℝ} (hj : j ≠ 0) (hZ : partitionValid p j W) :
    HasSum (gibbs p d j W).weight 1 := by
  have hZpos : 0 < (partition p j W).toReal := ENNReal.toReal_pos hZ.1 hZ.2
  have htop : (∑' k, heatWeight p.T
      (spectralLevel p.geometry (radius p) j W k)) ≠ ⊤ := by
    simpa only [partition, ite_eq_right hj] using hZ.2
  have hs : HasSum (fun k => (heatWeight p.T
      (spectralLevel p.geometry (radius p) j W k)).toReal)
      (partition p j W).toReal := by
    rw [partition, ite_eq_right hj,
      ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top htop)]
    exact ENNReal.hasSum_toReal htop
  simpa only [gibbs, ite_eq_right hj, div_self hZpos.ne'] using
    hs.div_const (partition p j W).toReal

theorem gibbs_stateValid {p : Parameters} {d : ThermalData p.geometry}
    {j : ℕ} {W : Point → ℝ} (hj : 0 < j)
    (hn : nonzeroSector p.geometry (radius p) j) (hW : boundedField W)
    (hd : MinmaxBasisStatement p d) (hZ : partitionValid p j W) :
    stateValid (radius p) univ (gibbs p d j W) := by
  obtain ⟨_, he, ho, _⟩ := hd j hj hn W hW
  refine ⟨fun k => ?_, gibbs_weight_hasSum d (Nat.ne_of_gt hj) hZ,
    fun k _ => ⟨(he k).1, ho.norm_eq_one k⟩, fun k l _ _ hkl => ?_⟩
  · simp only [gibbs, ite_eq_right (Nat.ne_of_gt hj)]
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  · exact ho.inner_eq_zero hkl

theorem gibbs_finiteKinetic {p : Parameters} {d : ThermalData p.geometry}
    {j : ℕ} {W : Point → ℝ} (hj : 0 < j)
    (hn : nonzeroSector p.geometry (radius p) j) (hW : boundedField W)
    (hd : MinmaxBasisStatement p d) (hZ : partitionValid p j W)
    (hm : SFLean.Full.Fix2.THM1.WeightedMinmaxHeatStatementV2 p) :
    finiteKinetic (gibbs p d j W) := by
  obtain ⟨_, he, ho, _⟩ := hd j hj hn W hW
  obtain ⟨M, hM, hWM⟩ := hW.2
  have hs := (gibbs_weight_hasSum d (Nat.ne_of_gt hj) hZ).summable
  have hmoment : Summable (fun k => (gibbs p d j W).weight k *
      |(spectralLevel p.geometry (radius p) j W k).toReal|) := by
    simpa only [gibbs, ite_eq_right (Nat.ne_of_gt hj), div_mul_eq_mul_div] using
      (hm j hj hn W hW).div_const (partition p j W).toReal
  have hbound (k : ℕ) : kinetic (d.eigenjet j W k) ≤
      |(spectralLevel p.geometry (radius p) j W k).toReal| + (j : ℝ) * M := by
    have hp := THX005.potential_le hW hWM (d.eigenjet j W k)
    rw [ho.norm_eq_one k, one_pow, mul_one] at hp
    have hE := THX005.eigenvalue_eq_fieldEnergy (he k) (ho.norm_eq_one k)
    dsimp only [fieldEnergy] at hE
    linarith [le_abs_self (spectralLevel p.geometry (radius p) j W k).toReal]
  have hnonneg (k : ℕ) : 0 ≤ (gibbs p d j W).weight k := by
    simp only [gibbs, ite_eq_right (Nat.ne_of_gt hj)]
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  apply Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hnonneg k) (kinetic_nonneg _))
    (fun k => ?_) (hmoment.add (hs.mul_right ((j : ℝ) * M)))
  simpa only [gibbs, mul_add] using
    mul_le_mul_of_nonneg_left (hbound k) (hnonneg k)

theorem gibbs_vacuum_valid {p : Parameters} {d : ThermalData p.geometry}
    {W : Point → ℝ} (hW : boundedField W)
    (hv : SFLean.Full.Fix2.THM1.VacuumNormalizationStatementV2 p d) :
    gibbsValid p d 0 W := by
  obtain ⟨hu, hn, _⟩ := hv W hW
  have hw (k : ℕ) : (gibbs p d 0 W).weight k = if k = 0 then 1 else 0 := by
    simp [gibbs]
  refine ⟨by simp [partitionValid, partition], ?_, ?_, ?_⟩
  · refine ⟨fun k => by rw [hw]; split <;> norm_num, ?_, ?_, ?_⟩
    · simpa only [gibbs, ite_true] using (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
    · intro k hk
      have hk0 : k = 0 := by
        by_contra h
        simp [hw, h] at hk
      subst k
      exact ⟨hu, hn⟩
    · intro k l hk hl hkl
      have hk0 : k = 0 := by
        by_contra h
        simp [hw, h] at hk
      have hl0 : l = 0 := by
        by_contra h
        simp [hw, h] at hl
      exact (hkl (hk0.trans hl0.symm)).elim
  · have hz (u : Jet p.geometry 0) : kinetic u = 0 := by
      simp [kinetic]
    simp [finiteKinetic, hz]
  · have hterm (k : ℕ) : -(gibbs p d 0 W).weight k *
        Real.log ((gibbs p d 0 W).weight k) = 0 := by
      rw [hw]
      split <;> norm_num
    simp [finiteEntropy, entropyMass, hterm]

theorem gibbsStateV2_of_kineticEntropy (C : ℝ)
    (hent : SFLean.Full.Thermal.Energy.KineticEntropyStatement (1/3) C)
    (p : Parameters) (d : ThermalData p.geometry) :
    SFLean.Full.Fix2.THM1.GibbsStateStatementV2 p d := by
  intro hp hd hv hs hm j hn W hW
  by_cases hj : j = 0
  · subst j
    exact gibbs_vacuum_valid hW hv
  · have hZ := hs j hn W hW
    have hstate := gibbs_stateValid (Nat.pos_of_ne_zero hj) hn hW hd hZ
    have hkin := gibbs_finiteKinetic (Nat.pos_of_ne_zero hj) hn hW hd hZ hm
    have hmeasure : pointLaw p.geometry (physicalRegion p.geometry ∩ univ) ≠ ⊤ := by
      simpa only [inter_univ] using (THW051.geometry_measure_of_valid p.geometry hp.1).1
    exact ⟨hZ, hstate, hkin,
      (hent (by norm_num) p.geometry hp.1 (radius p) j univ (gibbs p d j W)
        isOpen_univ hmeasure hstate hkin p.T hp.2.2.2.1).1⟩

theorem GibbsStateStatement_holds : SFLean.Full.Contrib.AFD.GibbsStateStatement := by
  rintro ⟨C, _, hent⟩ q d
  exact gibbsStateV2_of_kineticEntropy C hent (SFLean.Full.Contrib.AFD.energy q) d

end SFLean.Full.W.AFD13
