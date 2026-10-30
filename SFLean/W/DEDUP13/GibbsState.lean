module

public import SFLean.Full.Contrib.ACAL.Energy
public import SFLean.W.AFD13.State

@[expose] public section

noncomputable section

open scoped ENNReal

namespace SFLean.Full.W.DEDUP13

open SFLean.Full.Thermal.Energy

/-- The absolute heat-energy moment controls the entropy of the normalized weights. -/
theorem gibbs_finiteEntropy {p : Parameters} {d : ThermalData p.geometry}
    {j : ℕ} {W : Point → ℝ} (hT : 0 < p.T) (hj : 0 < j)
    (hn : nonzeroSector p.geometry (radius p) j) (hW : boundedField W)
    (hd : MinmaxBasisStatement p d) (hZ : partitionValid p j W)
    (hm : SFLean.Full.Fix2.THM1.WeightedMinmaxHeatStatementV2 p) :
    finiteEntropy (gibbs p d j W) := by
  let σ := gibbs p d j W
  let E : ℕ → ℝ := fun k => (spectralLevel p.geometry (radius p) j W k).toReal
  let Z : ℝ := (partition p j W).toReal
  have hZpos : 0 < Z := ENNReal.toReal_pos hZ.1 hZ.2
  have hf := (hd j hj hn W hW).1
  have hw (k : ℕ) : σ.weight k = Real.exp (-E k / p.T) / Z := by
    simp only [σ, gibbs, ite_eq_right (Nat.ne_of_gt hj), E, Z, heatWeight,
      ite_eq_right (hf k).2, ite_eq_right (hf k).1,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hnonneg (k : ℕ) : 0 ≤ σ.weight k := by
    rw [hw]
    exact div_nonneg (Real.exp_nonneg _) hZpos.le
  have hsum : Summable σ.weight :=
    (AFD13.gibbs_weight_hasSum d (Nat.ne_of_gt hj) hZ).summable
  have hmoment : Summable (fun k => σ.weight k * |E k|) := by
    simpa only [σ, gibbs, ite_eq_right (Nat.ne_of_gt hj), E, Z,
      div_mul_eq_mul_div] using (hm j hj hn W hW).div_const Z
  have henergy : Summable (fun k => σ.weight k * E k) := by
    apply Summable.of_norm
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnonneg _)] using hmoment
  have hlog (k : ℕ) : Real.log (σ.weight k) = -E k / p.T - Real.log Z := by
    rw [hw, Real.log_div (Real.exp_ne_zero _) hZpos.ne', Real.log_exp]
  have hterm (k : ℕ) : -σ.weight k * Real.log (σ.weight k) =
      (σ.weight k * E k) / p.T + σ.weight k * Real.log Z := by
    rw [hlog]
    field_simp [hT.ne']
    ring
  have hentropy : Summable (fun k => -σ.weight k * Real.log (σ.weight k)) := by
    simpa only [hterm] using
      (henergy.div_const p.T).add (hsum.mul_right (Real.log Z))
  exact hentropy.tsum_ofReal_ne_top

theorem GibbsStateStatement_holds : SFLean.Full.Contrib.ACAL.GibbsStateStatement := by
  intro p d hp hd hv hs hm j hn W hW
  by_cases hj : j = 0
  · subst j
    exact AFD13.gibbs_vacuum_valid hW hv
  · have hjpos := Nat.pos_of_ne_zero hj
    have hZ := hs j hn W hW
    exact ⟨hZ, AFD13.gibbs_stateValid hjpos hn hW hd hZ,
      AFD13.gibbs_finiteKinetic hjpos hn hW hd hZ hm,
      gibbs_finiteEntropy hp.2.2.2.1 hjpos hn hW hd hZ hm⟩

end SFLean.Full.W.DEDUP13
