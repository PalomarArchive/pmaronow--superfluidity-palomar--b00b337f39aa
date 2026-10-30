module

public import SFLean.W.F2LTO011.RawEstimate
public import SFLean.W.F2LTO011.Numerics

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO011

open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem large_density_obstacle (p : SlabParams) (hp : standing p) (H : ℝ) (hH : 0 < H)
    (s : SlabSample p) (hs : validSample p s) (v : Cell p) (hc : certificate p H v s)
    (hden : 8*p.α^2 ≤ D p) :
    failureSumV2 p s v (fun i ω => cutoffSuccess p v ω → obstacleSuccess p s i ω) ≤
      ENNReal.ofReal (7*obstacleCoefficient p.sc.ℓ p.sc.b0 p.sc.Creg*H*p.α*
        (p.t.val+D p^(-(1/4) : ℝ))*((sourceRows p s v).card : ℝ)) := by
  let B := OAI.HardSphere.Bridge.hitConstant*(8*p.sc.Creg*p.t.val*r p*
    ((s0 p)⁻¹^3+((sourceRows p s v).card : ℝ))+
      8*r p*(1+D p^(1/12 : ℝ))^3/Real.sqrt ((D p)⁻¹/2))
  have hDp : 0 < D p := by linarith [hp.2.2.2.1]
  have hα := standing_alpha_pos p hp
  have hr := standing_r_pos p hp
  have hC := hp.1.2.2.2.2.2
  have hk := OAI.HardSphere.Bridge.hitConstant_pos
  have ht := p.t.property
  have hb := hp.1.2.2.2.2.1.1
  have hs0 : 0 < s0 p := by unfold s0; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound : ((visitors p s v).card : ℝ)*(2*B) ≤
      obstacleCoefficient p.sc.ℓ p.sc.b0 p.sc.Creg*H*p.α*
        (p.t.val+D p^(-(1/4) : ℝ))*((sourceRows p s v).card : ℝ) := by
    simpa only [B,r,s0] using scalar_obstacle_bound hp.1.2.1 hp.1.2.2.2.2.1.1 hC.le
      (by linarith [hp.2.2.2.1] : 1 ≤ D p) hα.le ht.le hH.le
      (sourceRows_bounds p hp H s hs v hc).1 hc.2.2.2.1
  apply (raw_obstacle_estimate p hp H s hs v hc hden).trans
  calc
    _ = ENNReal.ofReal (((targets p v).card : ℝ)*((visitors p s v).card : ℝ)*(2*B)) := by
      rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤
          ((targets p v).card : ℝ)*((visitors p s v).card : ℝ)),
        ENNReal.ofReal_mul (Nat.cast_nonneg (targets p v).card),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
      rfl
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hcard : ((targets p v).card : ℝ) ≤ 7 := by exact_mod_cast targets_card_le p v
      calc
        _ = ((targets p v).card : ℝ)*(((visitors p s v).card : ℝ)*(2*B)) := by ring
        _ ≤ 7*(((visitors p s v).card : ℝ)*(2*B)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ 7*(obstacleCoefficient p.sc.ℓ p.sc.b0 p.sc.Creg*H*p.α*
          (p.t.val+D p^(-(1/4) : ℝ))*((sourceRows p s v).card : ℝ)) :=
            mul_le_mul_of_nonneg_left hbound (by norm_num)
        _ = _ := by ring

theorem failureSum_le_seven (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (success : Row p → RowPath p → Prop) :
    failureSumV2 p s v success ≤ ENNReal.ofReal (7*((sourceRows p s v).card : ℝ)) := by
  have hprob (i : Row p) (u : R3) :
      (trialLawV2 p s v i u) {ω | ¬success i ω} ≤ 1 := by
    let : IsProbabilityMeasure (trialLawV2 p s v i u) := by
      rw [trialLaw_eq_donor]
      infer_instance
    exact prob_le_one
  unfold failureSumV2
  calc
    _ ≤ ∑ i ∈ sourceRows p s v, ∑ w ∈ targets p v,
        ∫⁻ _u in targetBoxV2 p v w, (1 : ℝ≥0∞) ∂euclideanLebesgue := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro w _
      exact lintegral_mono (hprob i)
    _ = ((sourceRows p s v).card : ℝ≥0∞)*(targets p v).card := by
      simp only [lintegral_const,Measure.restrict_apply_univ,targetBox_volume,mul_one,
        Finset.sum_const,nsmul_eq_mul]
    _ ≤ ((sourceRows p s v).card : ℝ≥0∞)*7 := by
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (targets_card_le p v)) (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 7)]
      simp only [ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
      exact mul_comm _ _

theorem AveragedObstacleStatementV2_holds (sc : SFLean.Skeleton.Spatial) :
    SFLean.Full.Fix2.LTOR.AveragedObstacleStatementV2 sc := by
  by_cases hsc : sc.Basic
  · have hell := hsc.2.1
    let Q := max 3 (32*sc.α0^2)
    have hQ : 0 < Q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_left _ _)
    have hq : 0 < Q^(-(1/4) : ℝ) := Real.rpow_pos_of_pos hQ _
    let Csmall := 14/(sc.ℓ*Q^(-(1/4) : ℝ))
    let C := max (7*obstacleCoefficient sc.ℓ sc.b0 sc.Creg) Csmall
    have hC : 0 < C := (mul_pos (by norm_num)
      (obstacleCoefficient_pos hsc.2.1 hsc.2.2.2.2.1.1 hsc.2.2.2.2.2.le)).trans_le (le_max_left _ _)
    refine ⟨C,hC,?_⟩
    intro p hp hpsc H hH s hs v hc
    rw [neg_div]
    have hDp : 0 < D p := by linarith [hp.2.2.2.1]
    have hα := standing_alpha_pos p hp
    have ht := p.t.property
    have hm : 0 ≤ ((sourceRows p s v).card : ℝ) := Nat.cast_nonneg _
    by_cases hden : 8*p.α^2 ≤ D p
    · apply (large_density_obstacle p hp H hH s hs v hc hden).trans
      apply ENNReal.ofReal_le_ofReal
      have hcoef : 7*obstacleCoefficient p.sc.ℓ p.sc.b0 p.sc.Creg ≤ C := by
        rw [hpsc]
        exact le_max_left _ _
      have hh := mul_le_mul_of_nonneg_right hcoef
        (show 0 ≤ H*p.α*(p.t.val+D p^(-(1/4) : ℝ))*((sourceRows p s v).card : ℝ) by positivity)
      simpa only [mul_assoc] using hh
    · have hαrange := hp.2.2.2.2.1
      rw [hpsc] at hαrange
      have hαone : (1 : ℝ) ≤ p.α := by linarith [hsc.1,hαrange.1]
      have hαsq : p.α^2 ≤ (2*sc.α0)^2 := pow_le_pow_left₀ hα.le hαrange.2 2
      have hDle : D p ≤ Q := by
        have hlt := lt_of_not_ge hden
        have hmax : 32*sc.α0^2 ≤ Q := le_max_right _ _
        nlinarith
      have hd : Q^(-(1/4) : ℝ) ≤ D p^(-(1/4) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos hDp hDle (by norm_num)
      have htime : Q^(-(1/4) : ℝ) ≤ p.t.val+D p^(-(1/4) : ℝ) := by linarith
      have hHlow := certificate_H_lower p hp H s hs v hc
      rw [hpsc] at hHlow
      have hsmall : 0 ≤ Csmall := by dsimp [Csmall]; positivity
      have hfactor : 7 ≤ C*H*p.α*(p.t.val+D p^(-(1/4) : ℝ)) := by
        calc
          _ = Csmall*(sc.ℓ/2)*1*Q^(-(1/4) : ℝ) := by
            dsimp [Csmall]
            field_simp [hell.ne',hq.ne']; norm_num
          _ ≤ C*H*p.α*(p.t.val+D p^(-(1/4) : ℝ)) := by
            gcongr
            exact le_max_right _ _
      apply (failureSum_le_seven p s v _).trans
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right hfactor hm
  · refine ⟨1,by norm_num,?_⟩
    intro p hp hpsc
    exact (hsc (hpsc ▸ hp.1)).elim

end SFLean.Full.W.F2LTO011
