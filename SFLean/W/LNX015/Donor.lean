module

public import OAI.Analysis.HardSphere.Bridges.PhysicalTrialTail

@[expose] public section

/- Adapted from the vendored PhysicalTrialTail useful-list proof,
openai/math@1581d4cb, Apache-2.0. The cutoff constant may increase. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators Classical
namespace SFLean.Full.W.LNX015
open OAI.HardSphere OAI.HardSphere.Bridge OAI.HardSphere.Wiener
open OAI.HardSphere.GaussianPacking OAI.HardSphere.PathCutoff

def pointLebesgue : Measure Point := Measure.pi (fun _ => (MeasureTheory.volume : Measure ℝ))

theorem physical_useful_list_general {ell b A H C : ℝ}
    (hell : 0 < ell) (hb : 0 < b) (hA : 0 < A) (hH : 0 < H)
    (hC : 64*(meanCost+1) ≤ C) :
    ∃t₀ : ℝ,0 < t₀  ∧  ∀t : ℝ,0 < t  →  t ≤ t₀  →
    ∀Cn M c a : ℝ,0 ≤ M  →  0 < c  →  0 < a  →
    (∀R : ℝ,0 ≤ R  →  wiener {β | R ≤ ‖β‖} ≤ ENNReal.ofReal M*ENNReal.ofReal (Real.exp (-c*R^2)))  →
    ∃D₀ : ℝ,1 ≤ D₀  ∧  ∀D α : ℝ,D₀ ≤ D  →  0 < α  →  α ≤ A  →
    ∀(L : Length) (N m n : ℕ), 0 < n  →  50 < L.val  →  ell*D/2 ≤ (m:ℝ)  →  (m:ℝ) ≤ H*D  →
    ∀(y z : Fin m → Point) (v : Point) (ω : Fin N → ConfigurationPath 1 L)
      (label : Fin m → Fin N) (J : Finset (Fin N)) (w : Time) (B : Fin 7 → Set Point),
    (J.card:ℝ) ≤ H*D  →  a*D^2 ≤ (n:ℝ)  →  (n:ℝ) ≤ Cn*D^2  →
    (α/D) ≤ 1  →  (α/D)*D^(1/12:ℝ) ≤ 1  →  t/(n:ℝ) ≤ (α/D)^2  →  (n:ℝ)*(α/D)^2 ≤ 2*t  →
    t*(w:ℝ)=D⁻¹  →  2*(t/(n:ℝ)) ≤ D⁻¹  →  8*t ≤ (n:ℝ)*D⁻¹  →  2*13/(n:ℝ) ≤ α/D  →
    (13+Real.sqrt (2*t)*D^(1/12:ℝ))/(n:ℝ) ≤ α/D  →
    (w:ℝ)*13 ≤ (b*D^(-(1/3):ℝ)/8)/12  →  3*(1+D^(1/12:ℝ)/6) ≤ D^(1/12:ℝ)  →
    (∀i,‖y i-v‖ ≤ 3)  →  (∀i,‖z i-v‖ ≤ 3)  →
    (∀i j,i≠j  →  (b*D^(-(1/3):ℝ))^2 ≤ square (y i-y j))  →
    (∀i j,i≠j  →  (b*D^(-(1/3):ℝ))^2 ≤ square (z i-z j))  →
    (∀j∈J,Regular (n+n) (α/D) (D^(1/12:ℝ)) C
      (prefixTime midpointTime w) (b*D^(-(1/3):ℝ)/8) (ω j))  →
    (∀j∈J,∀i,j≠label i  →  α/D+2*(b*D^(-(1/3):ℝ)/8) < torusDistance L (projectPoint L (y i)) (ω j 0 0))  →
    (∀j∈J,∀i,j≠label i  →  α/D+2*(b*D^(-(1/3):ℝ)/8) < torusDistance L (projectPoint L (z i)) (ω j 1 0))  →
    (∀j,j∉J  →  ∀s,12 < torusDistance L (ω j s 0) (projectPoint L v))  →
    (∀j,MeasurableSet (B j))  →  (∀j,pointLebesgue (B j)=1)  →  (∀j u,u∈B j  →  ‖u-v‖ ≤ 3)  →
    ((Finset.univ.filter (fun i ↦ ¬StrongExcept n t (α/D) (D^(1/12:ℝ)) C
      (b*D^(-(1/3):ℝ)/8) w (y i) (z i) v ω (label i) B)).card:ℝ) ≤ (m:ℝ)/10 := by
  have hCp : 0 < C := (show 0 < 64*(meanCost+1) by
    have := meanCost_nonneg
    positivity).trans_le hC
  obtain ⟨t₀,ht₀,hs⟩ := source_supply_error_small hell hb hA hH hCp
  refine ⟨t₀,ht₀,?_⟩
  intro t ht htt Cn M c a hM hc ha htail
  obtain ⟨D₀,hD₀,hd⟩ := hs t ht htt Cn M c a hc ha
  refine ⟨D₀,hD₀,?_⟩
  intro D α hDD hα hαA L N m n hn hL hm hmH y z v ω label J w B hj hnlo hnhi
    hr1 hsmall hτ hnscale hw hwindow hlarge hdrift hdrift' hwin hrelax hy hz hsepY hsepZ
    hreg hisoY hisoZ hfar hB hBvol hBv
  have hD : 1 ≤ D := hD₀.trans hDD
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hr : 0 < α/D := by positivity
  have hwd : (w:ℝ)=D⁻¹/t := (eq_div_iff ht.ne').mpr (by nlinarith [hw])
  have hdistance (p : Point) (hp : ‖p-v‖ ≤ 3) (j : Fin 7) (u : Point) (hu : u∈B j) : ‖u-p‖ ≤ 13 := by
    have hh := norm_sub_le (u-v) (p-v)
    have he : (u-v)-(p-v)=u-p := by abel
    rw [he] at hh
    linarith [hBv j u hu]
  apply full_success_count n t (α/D) (D^(1/12:ℝ)) C
    (b*D^(-(1/3):ℝ)/8) w y z v ω label B hB hBvol
  intro j
  apply (physical_failure_sum hn y z v ω label J w hL ht hr hr1
    (by positivity) (by positivity) hCp.le (by positivity : 0 < D⁻¹) hwd hsepY hsepZ hreg
    hsmall hτ hnscale hwindow hlarge hdrift (hB j) (hBvol j).le (hBv j)
    (fun i u hu ↦ hdistance (y i) (hy i) j u hu)
    (fun i u hu ↦ hdistance (z i) (hz i) j u hu) hisoY hisoZ hfar _ ?_).trans
  · exact hd D α m J.card hDD hα.le hαA hm hmH hj
  · intro i u hu
    have hsub : {f | ¬TrialCutoff L n (α/D) (D^(1/12:ℝ)) C w
        (b*D^(-(1/3):ℝ)/8) v f} ⊆
        {f | ¬TrialCutoff L n (α/D) (D^(1/12:ℝ)) (64*(meanCost+1)) w
        (b*D^(-(1/3):ℝ)/8) v f} :=
      fun _ hf hh ↦ hf (trialCutoff_mono_constants le_rfl hC hh)
    apply (measure_mono hsub).trans
    apply physical_trial_scalar_tail hM hc.le htail L n hn ht hr hD hb (by norm_num : (0:ℝ) ≤ 13)
      ha.le hnlo hnhi hτ (y i) (z i) u v w hw (hy i) (hz i) (hBv j u hu)
      (hdistance (y i) (hy i) j u hu) (hdistance (z i) (hz i) j u hu) hdrift' _ hwin hrelax
    have hrr : 0 ≤ D^(1/12:ℝ) := by positivity
    nlinarith


end SFLean.Full.W.LNX015
