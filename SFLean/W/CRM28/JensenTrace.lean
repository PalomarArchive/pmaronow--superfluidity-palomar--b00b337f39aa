module

public import SFLean.Full.Contrib.CRM.Spectral
public import SFLean.W.ARM24.Basic
public import SFLean.W.ARM24.FrameSum
public import SFLean.W.THW033.FormJensen

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CRM28
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.ARM24

theorem frame_trace_family {p : Parameters} (hp : parametersValid p)
    {n : ℕ} {E : ℕ → ℝ} {v : ℕ → Jet p.geometry (n+1)}
    (hbasis : SFLean.Full.Contrib.CRM.DistinguishedBasis p n E v)
    (hexp : ∀ z ∈ distinguishedDomain p.geometry (radius p) n, ‖z.1‖ = 1 →
      HasSum (fun r => ‖inner ℂ (v r).1 z.1‖^2) 1 ∧
      Summable (fun r => E r * ‖inner ℂ (v r).1 z.1‖^2) ∧
      (∑' r, E r * ‖inner ℂ (v r).1 z.1‖^2) = fieldEnergy (fun _ => 0) z)
    (f : FrameData p.geometry (n+1)) (Cins Cframe : ℝ)
    (hbound : FrameBoundStatement p (n+1) f Cframe)
    (henergy : FrameEnergyStatement p (n+1) f Cins)
    {ι : Type*} (u : ι → Jet p.geometry n)
    (hmem : ∀ i, u i ∈ formDomain p.geometry (radius p) n univ true)
    (hon : Orthonormal ℂ (fun i => (u i).1)) :
    ENNReal.ofReal (f.frequencies.card : ℝ) *
      ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) *
      (∑' i, ENNReal.ofReal (Real.exp (-fieldEnergy (fun _ => 0) (u i)/p.T))) ≤
      ENNReal.ofReal Cframe * (∑' r, ENNReal.ofReal (Real.exp (-E r/p.T))) := by
  have hvnorm (r : ℕ) : ‖(v r).1‖ = 1 := hbasis.2.2.1.norm_eq_one r
  have heig (r : ℕ) : v r ∈ distinguishedDomain p.geometry (radius p) n ∧
      fieldEnergy (fun _ => 0) (v r) = E r := by
    have hr := hbasis.2.2.2.2 r
    exact ⟨hr.1, energy_of_weak (hvnorm r) (hr.2 _ hr.1)⟩
  have hjensen := SFLean.Full.W.THW033.FormJensenStatement_holds
    p.geometry (n+1) (distinguishedDomain p.geometry (radius p) n)
    (fieldEnergy (fun _ => 0)) E v hbasis.2.2.1 heig hexp p.T hp.2.2.2.1
  have hpoint (k : f.frequencies) (i : ι) :
      ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) *
        ENNReal.ofReal (Real.exp (-fieldEnergy (fun _ => 0) (u i)/p.T)) ≤
      ∑' r, ENNReal.ofReal (Real.exp (-E r/p.T)) *
        ENNReal.ofReal (‖inner ℂ (v r).1 (f.insertion k (u i).1)‖^2) := by
    obtain ⟨z, hz, hscalar, hsym, hnorm, hcost⟩ :=
      henergy (fun _ => 0) boundedField_zero (u i) (hmem i) k k.property
    have hunit : ‖z.1‖ = 1 := hnorm.trans (hon.norm_eq_one i)
    have hcost' : fieldEnergy (fun _ => 0) z ≤ fieldEnergy (fun _ => 0) (u i) +
        (Cins*p.alpha+1) := by
      simpa only [hon.norm_eq_one i, one_pow, mul_one] using hcost
    calc
      _ = ENNReal.ofReal (Real.exp
          (-(fieldEnergy (fun _ => 0) (u i) + (Cins*p.alpha+1))/p.T)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        ring
      _ ≤ ENNReal.ofReal (Real.exp (-fieldEnergy (fun _ => 0) z/p.T)) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (neg_le_neg hcost') hp.2.2.2.1.le
      _ ≤ _ := by
        have hj := hjensen z (distinguished_mem hz hsym) hunit
        simpa only [hscalar, ENNReal.ofReal_mul (Real.exp_nonneg _)] using hj
  have hcoeff (r : ℕ) :
      (∑' k : f.frequencies, ∑' i,
        ENNReal.ofReal (‖inner ℂ (v r).1 (f.insertion k (u i).1)‖^2)) ≤
        ENNReal.ofReal Cframe := by
    apply coefficients_frame_le (fun i => (u i).1) (fun k : f.frequencies => f.insertion k)
      hon Cframe _ (v r).1 (hvnorm r)
    intro x
    exact le_of_eq_of_le (Finset.sum_coe_sort f.frequencies
      (fun k : Point => ‖(f.insertion k).adjoint x‖^2)) (hbound x)
  calc
    _ = ∑' k : f.frequencies, ∑' i,
        ENNReal.ofReal (Real.exp (-(Cins*p.alpha+1)/p.T)) *
          ENNReal.ofReal (Real.exp (-fieldEnergy (fun _ => 0) (u i)/p.T)) := by
      simp only [ENNReal.tsum_mul_left, tsum_fintype, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      rw [← mul_assoc]
      congr 1
      simp
    _ ≤ ∑' k : f.frequencies, ∑' i, ∑' r,
        ENNReal.ofReal (Real.exp (-E r/p.T)) *
          ENNReal.ofReal (‖inner ℂ (v r).1 (f.insertion k (u i).1)‖^2) :=
      ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum (hpoint k)
    _ ≤ _ := weighted_frame_le _ _ _ hcoeff

end SFLean.Full.W.CRM28
