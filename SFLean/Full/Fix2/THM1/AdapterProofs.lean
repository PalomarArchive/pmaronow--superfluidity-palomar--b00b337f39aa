module

public import SFLean.Full.Fix2.THM1.Assembly

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.THM1
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem frameRatio_v2 (p : Parameters) (Cins Cf : ℝ) : FrameRatioStatementV2 p Cins Cf := by
  intro hp hframe ht hm j hj hmax W hW
  obtain ⟨hf, w, _, _, _, hh⟩ := hframe
  obtain ⟨f, Cframe, hCframe, hcount, _, _, hbound, henergy⟩ := hh j hj hmax
  have hcountreal := (div_le_iff₀ hf).1 hcount
  have hcountENN : ENNReal.ofReal (size p.geometry)*ENNReal.ofReal Cframe ≤
      ENNReal.ofReal Cf*ENNReal.ofReal (f.frequencies.card : ℝ) := by
    rw [← ENNReal.ofReal_mul hp.1.2.le, ← ENNReal.ofReal_mul hf.le]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hcountreal]
  have htrace := ht hp j W f Cins Cframe hj hW hCframe hbound henergy
  have hperm := hm hp j W f hj hW
  apply (ENNReal.mul_le_mul_iff_right
    (show ENNReal.ofReal Cframe ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr hCframe))
    ENNReal.ofReal_ne_top).1
  calc
    _ = (ENNReal.ofReal (size p.geometry)*ENNReal.ofReal Cframe)*
        (ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T))*partition p (j-1) W) := by ring
    _ ≤ (ENNReal.ofReal Cf*ENNReal.ofReal (f.frequencies.card : ℝ))*
        (ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T))*partition p (j-1) W) :=
      mul_le_mul_left hcountENN _
    _ = ENNReal.ofReal Cf*(ENNReal.ofReal (f.frequencies.card : ℝ)*
        ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T))*partition p (j-1) W) := by ring
    _ ≤ ENNReal.ofReal Cf*(ENNReal.ofReal Cframe*distinguishedPartition p j W) :=
      mul_le_mul_right htrace _
    _ ≤ ENNReal.ofReal Cf*(ENNReal.ofReal Cframe*((j : ℝ≥0∞)*partition p j W)) :=
      mul_le_mul_right (mul_le_mul_right hperm _) _
    _ = _ := by rw [ENNReal.ofReal_mul hf.le]; simp only [ENNReal.ofReal_natCast]; ring

theorem lowMoment_v2 (p : Parameters) (d : ThermalData p.geometry)
    (A : Finset Site) (phi : Point → ℝ) (a Cphi : ℝ) :
    LowMomentStatementV2 p d A phi a Cphi := by
  intro hp hprob _ hprofile ha hd hb hi
  have : IsProbabilityMeasure (equilibriumLaw p d) := hprob
  by_cases hA : A = ∅
  · subst A
    obtain ⟨_, chi, _, hphi, _⟩ := hprofile
    rw [hphi, centralProfile_empty_v2]
    simp [LowMomentStatement, exponentialMoment, particleSum]
  · have hcard : 0 < (A.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
    have hlevel : 0 < a*density p*(A.card : ℝ) := mul_pos (mul_pos ha hp.2.2.2.2) hcard
    have hbar := hb (negativeLogMoment p d phi) (a*density p*(A.card : ℝ))
      hlevel hd.1 hd.2.1 (by simpa only [mul_assoc] using hd.2.2)
    have hI : Integrable (fun X => Real.exp (-2*particleSum phi X)) (equilibriumLaw p d) ∧
        0 < (∫ X, Real.exp (-2*particleSum phi X) ∂equilibriumLaw p d) := by
      simpa only [mul_one] using hi 1 (by norm_num)
    have hlog : Real.log (∫ X, Real.exp (-2*particleSum phi X) ∂equilibriumLaw p d) ≤
        -a*density p*(A.card : ℝ) := by
      unfold negativeLogMoment at hbar
      simp only [mul_one] at hbar
      linarith
    have hbound := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hI.2] at hbound
    unfold LowMomentStatement exponentialMoment
    rw [← ofReal_integral_eq_lintegral_ofReal hI.1
      (Filter.Eventually.of_forall (fun X => (Real.exp_pos _).le))]
    exact ENNReal.ofReal_le_ofReal hbound

theorem insertionPartition_v2 (p : Parameters) (Cins Cf : ℝ) :
    InsertionPartitionStatementV2 p Cins Cf := by
  intro hp hf hn hs hr j hj hmax W hW
  have hz := hs j (hn j hmax) W hW
  have hold := hs (j-1) (hn (j-1) (by omega)) W hW
  refine ⟨hz, hold, ?_⟩
  have h := hr j hj hmax W hW
  have htop : ENNReal.ofReal (Cf*(j : ℝ)) * partition p j W ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.2
  have hreal := ENNReal.toReal_mono htop h
  have hjR : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hV := hp.1.2
  have hT := hp.2.2.2.1
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hV.le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (mul_pos hf hjR).le] at hreal
  let q := Cf*(j : ℝ)/size p.geometry
  have hq : 0 < q := div_pos (mul_pos hf hjR) hV
  have hqeq : size p.geometry*q = Cf*(j : ℝ) := by
    dsimp [q]
    field_simp
  have hquot : Real.exp (-(Cins*p.alpha+1)/p.T)*(partition p (j-1) W).toReal ≤
      q*(partition p j W).toReal := by
    apply (mul_le_mul_iff_of_pos_left hV).mp
    calc
      _ = size p.geometry*Real.exp (-(Cins*p.alpha+1)/p.T)*
          (partition p (j-1) W).toReal := by ring
      _ ≤ _ := hreal
      _ = _ := by rw [← hqeq]; ring
  have hexp : Real.exp (-max (Real.log q) 0) ≤ 1/q := by
    have hh := Real.exp_le_exp.mpr (neg_le_neg (le_max_left (Real.log q) 0))
    simpa [Real.exp_neg, Real.exp_log hq, one_div] using hh
  have heq : -(Cins*p.alpha+1+p.T*max (Real.log q) 0)/p.T =
      -(Cins*p.alpha+1)/p.T + -max (Real.log q) 0 := by
    field_simp
    ring
  change Real.exp (-(Cins*p.alpha+1+p.T*max (Real.log q) 0)/p.T)*
    (partition p (j-1) W).toReal ≤ _
  rw [heq, Real.exp_add]
  calc
    _ ≤ (Real.exp (-(Cins*p.alpha+1)/p.T)*(1/q))*(partition p (j-1) W).toReal := by
      gcongr
    _ = (Real.exp (-(Cins*p.alpha+1)/p.T)*(partition p (j-1) W).toReal)/q := by ring
    _ ≤ _ := (div_le_iff₀ hq).2 (by simpa [mul_comm] using hquot)

theorem lowTail_from_moment_v2 (p : Parameters) (d : ThermalData p.geometry)
    (A : Finset Site) (phi : Point → ℝ) (ell a Cphi : ℝ)
    (hp : parametersValid p) (hprob : IsProbabilityMeasure (equilibriumLaw p d))
    (hA : interiorSites p.geometry A) (hprofile : ShortageProfileStatementV2 p A phi Cphi)
    (ha : 0 < a) (hd : ShortageDifferentialStatement p d A phi a) (hb : DifferentialBarrierStatement)
    (hi : ∀ lambda ∈ Icc (0 : ℝ) 1,
      Integrable (fun X => Real.exp (-2*lambda*particleSum phi X)) (equilibriumLaw p d) ∧
      0 < (∫ X, Real.exp (-2*lambda*particleSum phi X) ∂equilibriumLaw p d))
    (hm : LowMomentStatementV2 p d A phi a Cphi)
    (hQ : Measurable (particleSum (j:=p.N) phi)) : lowTail p d ell (a-2*ell) A :=
  lowTail_from_certified_bound_v2 p d A phi ell a Cphi hprofile
    (hm hp hprob hA hprofile ha hd hb hi) hQ

end SFLean.Full.Fix2.THM1
