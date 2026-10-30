module

public import SFLean.Full.Contrib.ARM.Glue

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.ARM
open SFLean.Full.Thermal.Energy

/-- The zero-field specialization of the repaired frame-ratio algebra. -/
theorem zero_frame_ratio (p : Parameters) (Cins Cf : ℝ) (hp : parametersValid p)
    (hframe : SFLean.Full.Fix2.THM1.FourierFrameAtStatementV2 p Cins Cf)
    (ht : ∀ j, 1 ≤ j → j ≤ 2*p.N → ∀ (f : FrameData p.geometry j) Cframe,
      0 < Cframe → FrameBoundStatement p j f Cframe →
      SFLean.Full.Thermal.Energy.FrameEnergyStatement p j f Cins →
      InsertionFrameTraceStatement p j (fun _ => 0) f Cins Cframe)
    (hm : ∀ j, 1 ≤ j → j ≤ 2*p.N → ∀ f : FrameData p.geometry j,
      PositivePermutationStatement p j (fun _ => 0) f) :
    ∀ j, 1 ≤ j → j ≤ 2*p.N →
      ENNReal.ofReal (size p.geometry) * ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) *
        partition p (j-1) (fun _ => 0) ≤
          ENNReal.ofReal (Cf*(j : ℝ)) * partition p j (fun _ => 0) := by
  intro j hj hmax
  obtain ⟨hf, _, _, _, _, hh⟩ := hframe
  obtain ⟨f, Cframe, hCframe, hcount, _, _, hbound, henergy⟩ := hh j hj hmax
  have hcountreal := (div_le_iff₀ hf).1 hcount
  have hcountENN : ENNReal.ofReal (size p.geometry)*ENNReal.ofReal Cframe ≤
      ENNReal.ofReal Cf*ENNReal.ofReal (f.frequencies.card : ℝ) := by
    rw [← ENNReal.ofReal_mul hp.1.2.le, ← ENNReal.ofReal_mul hf.le]
    exact ENNReal.ofReal_le_ofReal (by nlinarith only [hcountreal])
  have htrace := ht j hj hmax f Cframe hCframe hbound henergy
  have hperm := hm j hj hmax f
  apply (ENNReal.mul_le_mul_iff_right
    (show ENNReal.ofReal Cframe ≠ 0 from ne_of_gt (ENNReal.ofReal_pos.mpr hCframe))
    ENNReal.ofReal_ne_top).1
  calc
    _ = (ENNReal.ofReal (size p.geometry)*ENNReal.ofReal Cframe)*
        (ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T))*partition p (j-1) (fun _ => 0)) := by ring
    _ ≤ (ENNReal.ofReal Cf*ENNReal.ofReal (f.frequencies.card : ℝ))*
        (ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T))*partition p (j-1) (fun _ => 0)) :=
      mul_le_mul_left hcountENN _
    _ = ENNReal.ofReal Cf*(ENNReal.ofReal (f.frequencies.card : ℝ)*
        ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T))*partition p (j-1) (fun _ => 0)) := by ring
    _ ≤ ENNReal.ofReal Cf*(ENNReal.ofReal Cframe*distinguishedPartition p j (fun _ => 0)) :=
      mul_le_mul_right htrace _
    _ ≤ ENNReal.ofReal Cf*(ENNReal.ofReal Cframe*((j : ℝ≥0∞)*partition p j (fun _ => 0))) :=
      mul_le_mul_right (mul_le_mul_right hperm _) _
    _ = _ := by rw [ENNReal.ofReal_mul hf.le]; simp only [ENNReal.ofReal_natCast]; ring

theorem zero_increment_of_ratio (p : Parameters) (Cins Cf : ℝ)
    (hp : parametersValid p) (hf : 0 < Cf)
    (hz : ∀ j, j ≤ 2*p.N → partitionValid p j (fun _ => 0))
    (hr : ∀ j, 1 ≤ j → j ≤ 2*p.N →
      ENNReal.ofReal (size p.geometry) * ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) *
        partition p (j-1) (fun _ => 0) ≤
          ENNReal.ofReal (Cf*(j : ℝ)) * partition p j (fun _ => 0)) :
    ∀ j, 1 ≤ j → j ≤ 2*p.N →
      freeEnergy p j (fun _ => 0) - freeEnergy p (j-1) (fun _ => 0) ≤
        Cins*p.alpha+1+p.T*max (Real.log (Cf*(j : ℝ)/size p.geometry)) 0 := by
  intro j hj hmax
  have hZ := hz j hmax
  have hOld := hz (j-1) (by omega)
  have hjpos : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have hnew : 0 < (partition p j (fun _ => 0)).toReal := ENNReal.toReal_pos hZ.1 hZ.2
  have hold : 0 < (partition p (j-1) (fun _ => 0)).toReal :=
    ENNReal.toReal_pos hOld.1 hOld.2
  have hV := hp.1.2
  have hT := hp.2.2.2.1
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZ.2) (hr j hj hmax)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hV.le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (mul_pos hf hjpos).le] at hreal
  have hlog := Real.log_le_log (mul_pos (mul_pos hV (Real.exp_pos _)) hold) hreal
  rw [Real.log_mul (mul_pos hV (Real.exp_pos _)).ne' hold.ne',
    Real.log_mul hV.ne' (Real.exp_ne_zero _), Real.log_exp,
    Real.log_mul (mul_pos hf hjpos).ne' hnew.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hT.le
  have hcancel : p.T * (-(Cins*p.alpha+1)/p.T) = -(Cins*p.alpha+1) := by field_simp
  have hmaxlog := le_max_left (Real.log (Cf*(j : ℝ)/size p.geometry)) 0
  rw [Real.log_div (mul_pos hf hjpos).ne' hV.ne'] at hmaxlog
  have hpaid := mul_le_mul_of_nonneg_left hmaxlog hT.le
  rw [freeEnergy, ite_eq_left hZ, freeEnergy, ite_eq_left hOld,
    Real.log_div (mul_pos hf hjpos).ne' hV.ne']
  nlinarith

theorem increment_telescope (p : Parameters) (C : ℝ) (n : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ n →
      freeEnergy p j (fun _ => 0) - freeEnergy p (j-1) (fun _ => 0) ≤ C*p.alpha) :
    ∀ J, J ≤ n → freeEnergy p n (fun _ => 0) - freeEnergy p J (fun _ => 0) ≤
      C*p.alpha*((n-J : ℕ) : ℝ) := by
  induction n with
  | zero =>
    intro J hJ
    have hJ0 : J = 0 := by omega
    subst J
    simp
  | succ n ih =>
    intro J hJ
    by_cases he : J = n+1
    · subst J; simp
    · have hJn : J ≤ n := by omega
      have hi := ih (fun j hj hjn => h j hj (by omega)) J hJn
      have hn := h (n+1) (by omega) le_rfl
      have hd : n+1-J = (n-J)+1 := by omega
      rw [hd, Nat.cast_add, Nat.cast_one]
      simp only [Nat.add_sub_cancel] at hn
      nlinarith

theorem partition_ratio_of_increments (p : Parameters) (C : ℝ) (hT : 0 < p.T)
    (hz : ∀ j, j ≤ p.N → partitionValid p j (fun _ => 0))
    (h : ∀ j, 1 ≤ j → j ≤ p.N →
      freeEnergy p j (fun _ => 0) - freeEnergy p (j-1) (fun _ => 0) ≤ C*p.alpha) :
    ∀ J, J ≤ p.N → partition p J (fun _ => 0) / partition p p.N (fun _ => 0) ≤
      ENNReal.ofReal (Real.exp (p.T⁻¹*C*p.alpha*((p.N-J : ℕ) : ℝ))) := by
  intro J hJ
  have hZJ := hz J hJ
  have hZN := hz p.N le_rfl
  have hpJ := ENNReal.toReal_pos hZJ.1 hZJ.2
  have hpN := ENNReal.toReal_pos hZN.1 hZN.2
  have htel := increment_telescope p C p.N h J hJ
  rw [freeEnergy, ite_eq_left hZN, freeEnergy, ite_eq_left hZJ] at htel
  have hlog : Real.log (partition p J (fun _ => 0)).toReal -
      Real.log (partition p p.N (fun _ => 0)).toReal ≤
        p.T⁻¹*C*p.alpha*((p.N-J : ℕ) : ℝ) := by
    have hscale : p.T⁻¹*C*p.alpha*((p.N-J : ℕ) : ℝ) =
        (C*p.alpha*((p.N-J : ℕ) : ℝ))/p.T := by ring
    rw [hscale]
    apply (le_div_iff₀ hT).2
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_sub, Real.exp_log hpJ, Real.exp_log hpN] at hexp
  rw [← ENNReal.ofReal_toReal hZJ.2, ← ENNReal.ofReal_toReal hZN.2,
    ← ENNReal.ofReal_div_of_pos hpN]
  exact ENNReal.ofReal_le_ofReal hexp

end SFLean.Full.Contrib.ARM
