module

public import SFLean.W.F2LTO010.Tails

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2LTO010
open OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.Wiener
  OAI.HardSphere.PathCutoff OAI.HardSphere.GaussianPacking

theorem donor_cutoff_estimate {M c Cconf cconf D b t r Creg a Cn : ℝ}
    (hM : 0 ≤ M) (hc : 0 ≤ c) (hCconf : 0 ≤ Cconf) (ha : 0 ≤ a)
    (hD : 1 ≤ D) (hb : 0 < b) (ht : 0 < t) (hr : 0 < r)
    (htail : ∀ R : ℝ, 0 ≤ R → wiener {β | R ≤ ‖β‖} ≤
      ENNReal.ofReal M*ENNReal.ofReal (Real.exp (-c*R^2)))
    (hconf : ∀ t : ℝ, 0 < t → Bridge.law
      {β | (1/3 : ℝ) ≤ incrementFluctuation t 1 0 1 β} ≤
        ENNReal.ofReal (Cconf*Real.exp (-cconf/t)))
    (L : Length) (n : ℕ) (hn : 0 < n)
    (hnlo : a*D^2 ≤ (n : ℝ)) (hnhi : (n : ℝ) ≤ Cn*D^2)
    (hτ : t/(n : ℝ) ≤ r^2)
    (hCreg : 64*(meanCost+1) ≤ Creg)
    (hrelax : 3*(1+D^(1/12:ℝ)/6) ≤ D^(1/12:ℝ))
    (hsmall : (D^(1/12:ℝ)/6)*r < L.val/2)
    (hdrift : (13+Real.sqrt (2*t)*D^(1/12:ℝ))/(n : ℝ) ≤ r)
    (hmesh : meshError Cn M c a D ≤ D^(-12:ℝ))
    (y z u v : Point) (w : Time) (hw : t*w.val = D⁻¹)
    (hy : ‖y-v‖ ≤ 3) (hz : ‖z-v‖ ≤ 3) (hu : ‖u-v‖ ≤ 3)
    (hdu : ‖u-y‖ ≤ 13) (hdz : ‖u-z‖ ≤ 13)
    (hwindow : w.val*13 ≤ (b*D^(-(1/3):ℝ)/8)/12) :
    trialKernel t y z u {f | ¬TrialCutoff L n r (D^(1/12:ℝ)) Creg w
      (b*D^(-(1/3):ℝ)/8) v f} ≤
      ENNReal.ofReal (2*(Cconf*Real.exp (-cconf/t)+(1+windowConstant b)*D^(-12:ℝ))) := by
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hsub : {f | ¬TrialCutoff L n r (D^(1/12:ℝ)) Creg w
      (b*D^(-(1/3):ℝ)/8) v f} ⊆
      {f | ¬TrialCutoff L n r (3*(1+D^(1/12:ℝ)/6)) (64*(meanCost+1)) w
        (b*D^(-(1/3):ℝ)/8) v f} := by
    intro f hf hh
    exact hf (trialCutoff_mono_constants hrelax hCreg hh)
  apply (measure_mono hsub).trans
  have hcut := trial_cutoff_detailed_bound htail hconf L n hn ht hr hτ
    (by positivity : 0 ≤ D^(1/12:ℝ)/6) (by positivity : 0 ≤ D^(1/12:ℝ))
    (by norm_num : (0 : ℝ) ≤ 13) (by positivity : 0 < b*D^(-(1/3):ℝ)/8)
    y z u v w hy hz hu hdu hdz hdrift hsmall hwindow
  rw [window_moment72 hDp hb ht w hw] at hcut
  apply hcut.trans
  have hme : (n : ℝ≥0∞)*(3*ENNReal.ofReal M*
      ENNReal.ofReal (Real.exp (-c*((D^(1/12:ℝ)/6)/36)^2)))+
      ENNReal.ofReal (Real.exp (-(n : ℝ)/((1+D^(1/12:ℝ)/6)^3)))+
      3*(ENNReal.ofReal M*ENNReal.ofReal (Real.exp (-c*(D^(1/12:ℝ))^2))) ≤
      ENNReal.ofReal (D^(-12:ℝ)) := by
    calc
      _ = ENNReal.ofReal ((n : ℝ)*(3*M*Real.exp (-c*((D^(1/12:ℝ)/6)/36)^2))+
          Real.exp (-(n : ℝ)/((1+D^(1/12:ℝ)/6)^3))+
          3*(M*Real.exp (-c*(D^(1/12:ℝ))^2))) := by
        simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
          ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (meshError Cn M c a D) :=
        ENNReal.ofReal_le_ofReal (meshError_scalar_bound hD hM hc ha hnlo hnhi)
      _ ≤ _ := ENNReal.ofReal_le_ofReal hmesh
  have hk := windowConstant_nonneg b
  have hpow : 0 ≤ D^(-12:ℝ) := by positivity
  calc
    _ ≤ 2*(ENNReal.ofReal (D^(-12:ℝ))+
        ENNReal.ofReal (windowConstant b*D^(-12:ℝ))+
        ENNReal.ofReal (Cconf*Real.exp (-cconf/t))) :=
      mul_le_mul' le_rfl (add_le_add (add_le_add hme le_rfl) le_rfl)
    _ = _ := by
      have he : 2*(Cconf*Real.exp (-cconf/t)+(1+windowConstant b)*D^(-12:ℝ)) =
          2*((D^(-12:ℝ)+windowConstant b*D^(-12:ℝ))+Cconf*Real.exp (-cconf/t)) := by ring
      rw [he]
      simp (disch := positivity) only [ENNReal.ofReal_mul, ENNReal.ofReal_add,
        ENNReal.ofReal_ofNat]

end SFLean.Full.W.F2LTO010
