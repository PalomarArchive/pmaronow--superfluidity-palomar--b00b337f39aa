module

public import OAI.Analysis.HardSphere.Allocation.CertificateUseful

@[expose] public section

/-! Generalization of openai/math@1581d4cb (Apache-2.0) to every larger fixed cutoff.
The small-time threshold depends on the chosen cutoff through the collision estimate.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators
namespace SFLean.Full.ThermalLocal
namespace Donor
open OAI.HardSphere OAI.HardSphere.Wiener OAI.HardSphere.Bridge
open OAI.HardSphere.GaussianPacking OAI.HardSphere.PathCutoff OAI.HardSphere.CellOrbital
open OAI.HardSphere.Groups

def DonorPhysicalUsefulStatement : Prop := by
  classical
  exact ∀ ell b A H Creg : ℝ, 0 < ell → 0 < b → 0 < A → 0 < H →
    64*(meanCost+1) ≤ Creg →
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
    (∀j∈J,Regular (n+n) (α/D) (D^(1/12:ℝ)) Creg
      (prefixTime midpointTime w) (b*D^(-(1/3):ℝ)/8) (ω j))  →
    (∀j∈J,∀i,j≠label i  →  α/D+2*(b*D^(-(1/3):ℝ)/8) < torusDistance L (projectPoint L (y i)) (ω j 0 0))  →
    (∀j∈J,∀i,j≠label i  →  α/D+2*(b*D^(-(1/3):ℝ)/8) < torusDistance L (projectPoint L (z i)) (ω j 1 0))  →
    (∀j,j∉J  →  ∀s,12 < torusDistance L (ω j s 0) (projectPoint L v))  →
    (∀j,MeasurableSet (B j))  →  (∀j,(volume : Measure Point) (B j)=1)  →  (∀j u,u∈B j  →  ‖u-v‖ ≤ 3)  →
    ((Finset.univ.filter (fun i ↦ ¬StrongExcept n t (α/D) (D^(1/12:ℝ)) Creg
      (b*D^(-(1/3):ℝ)/8) w (y i) (z i) v ω (label i) B)).card:ℝ) ≤ (m:ℝ)/10

theorem donor_physical_useful : DonorPhysicalUsefulStatement := by
  classical
  intro ell b A H Creg hell hb hA hH hCreg
  have hC : 0 < Creg := (show 0 < 64*(meanCost+1) by
    have := OAI.HardSphere.PathCutoff.meanCost_nonneg
    positivity).trans_le hCreg
  obtain ⟨t₀,ht₀,hs⟩ := source_supply_error_small hell hb hA hH hC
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
  apply full_success_count n t (α/D) (D^(1/12:ℝ)) Creg
    (b*D^(-(1/3):ℝ)/8) w y z v ω label B hB hBvol
  intro j
  apply (physical_failure_sum hn y z v ω label J w hL ht hr hr1
    (by positivity) (by positivity) hC.le (by positivity : 0 < D⁻¹) hwd hsepY hsepZ hreg
    hsmall hτ hnscale hwindow hlarge hdrift (hB j) (hBvol j).le (hBv j)
    (fun i u hu ↦ hdistance (y i) (hy i) j u hu)
    (fun i u hu ↦ hdistance (z i) (hz i) j u hu) hisoY hisoZ hfar _ ?_).trans
  · exact hd D α m J.card hDD hα.le hαA hm hmH hj
  · intro i u hu
    have hmono : trialKernel t (y i) (z i) u
        {f | ¬TrialCutoff L n (α/D) (D^(1/12:ℝ)) Creg w (b*D^(-(1/3):ℝ)/8) v f} ≤
        trialKernel t (y i) (z i) u
        {f | ¬TrialCutoff L n (α/D) (D^(1/12:ℝ)) (64*(meanCost+1)) w (b*D^(-(1/3):ℝ)/8) v f} := by
      apply measure_mono
      intro f hf hh
      exact hf (trialCutoff_mono_constants le_rfl hCreg hh)
    apply hmono.trans
    apply physical_trial_scalar_tail hM hc.le htail L n hn ht hr hD hb (by norm_num : (0:ℝ) ≤ 13)
      ha.le hnlo hnhi hτ (y i) (z i) u v w hw (hy i) (hz i) (hBv j u hu)
      (hdistance (y i) (hy i) j u hu) (hdistance (z i) (hz i) j u hu) hdrift' _ hwin hrelax
    have hrr : 0 ≤ D^(1/12:ℝ) := by positivity
    nlinarith


def DonorCertificateUsefulStatement : Prop := by
  classical
  exact ∀ ell b Alo A H Creg : ℝ, 0 < ell → 0 < b → 0 < Alo → 0 < A → 0 < H →
    64*(meanCost+1) ≤ Creg →
    ∃t₀ : ℝ,0 < t₀ ∧ ∀t : ℝ,0 < t → t ≤ t₀ →
    ∃D₀ : ℝ,1 ≤ D₀ ∧ ∀D α : ℝ,D₀ ≤ D → Alo ≤ α → α ≤ A →
    ∀(N K m n : ℕ) [Nontrivial (Fin N)] (L : Length),50 < L.val →
    n=⌈t/(α/D)^2⌉₊ → ∀(w : Time),t*(w:ℝ)=D⁻¹ →
    ∀(θ : ℝ),θ ≤ ell/6 →
    ∀(v : Fin 3→Fin K) (c : Point),projectPoint L c=gridCenter L v →
    ∀(ω : ConfigurationPath N L),
    Certificate (n+n) (α/D) (D^(1/12:ℝ)) Creg
      (b*D^(-(1/3):ℝ)/8) (b*D^(-(1/3):ℝ)) ell θ H D (prefixTime midpointTime w) v ω →
    ∀(label : Fin m→Fin N),Function.Injective label →
    Finset.univ.image label=eligibleList (n+n) (α/D) (D^(1/12:ℝ)) Creg
      (b*D^(-(1/3):ℝ)/8) (b*D^(-(1/3):ℝ)) (prefixTime midpointTime w) v ω →
    ∀(B : Fin 7→Set Point),(∀j,MeasurableSet (B j)) → (∀j,(volume : Measure Point) (B j)=1) →
      (∀j u,u∈B j → ‖u-c‖ ≤ 3) →
    ∃y z : Fin m→Point,
      (∀i,projectPoint L (y i)=ω 0 (label i)) ∧
      (∀i,projectPoint L (z i)=ω 1 (label i)) ∧
      (∀i,‖y i-c‖ ≤ 3) ∧ (∀i,‖z i-c‖ ≤ 3) ∧
      ((Finset.univ.filter (fun i ↦ ¬StrongExcept n t (α/D) (D^(1/12:ℝ)) Creg
        (b*D^(-(1/3):ℝ)/8) w (y i) (z i) c (fun j ↦ onePathAt j ω) (label i) B)).card:ℝ) ≤ (m:ℝ)/10

theorem donor_certificate_useful : DonorCertificateUsefulStatement := by
  classical
  intro ell b Alo A H Creg hell hb hAlo hA hH hCreg
  obtain ⟨cG,MG,hcG,hMG,htail⟩ := wiener_norm_gaussian_tail
  have htail' (R : ℝ) (hR : 0 ≤ R) :
      wiener {β | R ≤ ‖β‖} ≤ ENNReal.ofReal MG.toReal*ENNReal.ofReal (Real.exp (-cG*R^2)) := by
    rw [ENNReal.ofReal_toReal hMG.ne]
    exact htail R hR
  obtain ⟨t₀,ht₀,hs⟩ := donor_physical_useful ell b A H Creg hell hb hA hH hCreg
  refine ⟨t₀,ht₀,?_⟩
  intro t ht htt
  obtain ⟨D₁,hD₁,hs⟩ := hs t ht htt (t/Alo^2+1) MG.toReal cG (t/A^2)
    ENNReal.toReal_nonneg hcG (by positivity) htail'
  obtain ⟨D₂,hgeom⟩ := eventually_atTop.1 (source_trial_geometry hA hb ht)
  refine ⟨max D₁ D₂,hD₁.trans (le_max_left _ _),?_⟩
  intro D α hDD hαlo hαA N K m n _ L hL hn w hw θ hθ v c hc ω cert label hinj himage B hB hBvol hBv
  subst n
  have h1 : D₁ ≤ D := (le_max_left _ _).trans hDD
  have h2 : D₂ ≤ D := (le_max_right _ _).trans hDD
  have hα := hAlo.trans_le hαlo
  rcases hgeom D h2 α hα hαA with
    ⟨hD,hn,hr1,hsmall,hτ,hnscale,hw0,hw1,hwindow,hlarge,hdrift,hdrift',hwin,hrelax,hiso⟩
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hr : 0 < α/D := by positivity
  have hDa : D*(α/D)=α := by field_simp
  have hbnd := sourceHalf_bounds ht hr hD hAlo
    (show Alo ≤ D*(α/D) by rw [hDa]; exact hαlo)
    (show D*(α/D) ≤ A by rw [hDa]; exact hαA)
  obtain ⟨hm,hmH,hel⟩ := eligible_list_size _ _ _ _ _ _ ell θ H D hDp.le hθ _ v ω cert label hinj himage
  obtain ⟨y,z,hyp,hzp,hy,hz,hsepY,hsepZ,hj,hreg,hisoY,hisoZ,hfar⟩ :=
    certificate_trial_geometry hL _ _ _ _ _ _ ell θ H D (by positivity) _ v c hc ω cert label hinj hel hiso
  have hwd : (w:ℝ)=D⁻¹/t := (eq_div_iff ht.ne').mpr (by nlinarith [hw])
  refine ⟨y,z,hyp,hzp,hy,hz,?_⟩
  exact hs D α h1 hα hαA L N m _ hn hL hm hmH y z c (fun j ↦ onePathAt j ω) label
    (visitors (gridCenter L v) ω) w B hj hbnd.1 hbnd.2 hr1 hsmall hτ hnscale hw
    hwindow hlarge hdrift hdrift' (by rw [hwd]; exact hwin) hrelax hy hz hsepY hsepZ
    hreg hisoY hisoZ hfar hB hBvol hBv


end Donor
end SFLean.Full.ThermalLocal
