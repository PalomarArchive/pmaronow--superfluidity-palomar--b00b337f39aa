module

public import SFLean.W.F2LTO010.DonorEstimate
public import SFLean.W.F2LTO010.Geometry
public import SFLean.W.F2LTO010.Regularity
public import SFLean.W.F2LTO010.Transfer
public import SFLean.Full.ThermalLocal.TrialFacts
public import OAI.Analysis.HardSphere.Bridges.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2LTO010
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem large_density_trial (sc : SFLean.Skeleton.Spatial) (hsc : SpatialLocalConditionsV2 sc) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ t : ℝ, 0 < t → ∃ B ≥ (1 : ℝ),
      ∀ p, standing p → p.sc = sc → p.t.val = t → B ≤ D p →
      ∀ s v i, sourceEligible p s v i → ∀ w ∈ targets p v, ∀ u ∈ targetBoxV2 p v w,
        (trialLawV2 p s v i u) {ω | ¬cutoffSuccess p v ω} ≤
          ENNReal.ofReal (2*(C*Real.exp (-c/t)+(1+windowConstant sc.b0)*D p^(-12:ℝ))) := by
  obtain ⟨C,c,hC,hc,hconf⟩ := confinement_fluctuation_tail
  obtain ⟨cw,M,hcw,hM,hW⟩ := OAI.HardSphere.Wiener.wiener_norm_gaussian_tail
  have hW' (R : ℝ) (hR : 0 ≤ R) :
      OAI.HardSphere.Wiener.wiener {β | R ≤ ‖β‖} ≤
        ENNReal.ofReal M.toReal*ENNReal.ofReal (Real.exp (-cw*R^2)) := by
    simpa only [ENNReal.ofReal_toReal hM.ne] using hW R hR
  have hA : 0 < 2*sc.α0 := by linarith [hsc.1.1]
  have hAlo : 0 < sc.α0/2 := by linarith [hsc.1.1]
  have hb : 0 < sc.b0 := hsc.1.2.2.2.2.1.1
  refine ⟨C,c,hC,hc,?_⟩
  intro t ht
  let a := t/(2*sc.α0)^2
  let Cn := t/(sc.α0/2)^2+1
  have ha : 0 < a := div_pos ht (sq_pos_of_pos hA)
  have he := (meshError_decay Cn M.toReal hcw ha).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨B0,hB0⟩ := eventually_atTop.mp
    ((OAI.HardSphere.Bridge.source_trial_geometry hA hb ht).and he)
  refine ⟨max 1 B0,le_max_left _ _,?_⟩
  intro p hp hpsc hpt hBD s v i hi w hw u hu
  obtain ⟨hg,hme⟩ := hB0 (D p) ((le_max_right _ _).trans hBD)
  have hD : 1 ≤ D p := (le_max_left _ _).trans hBD
  have hDp : 0 < D p := zero_lt_one.trans_le hD
  have hα : p.α ∈ Icc (sc.α0/2) (2*sc.α0) := by
    simpa only [hpsc] using hp.2.2.2.2.1
  have hαp : 0 < p.α := hAlo.trans_le hα.1
  have hr : 0 < r p := div_pos hαp hDp
  rw [←hpt] at hg
  obtain ⟨_,hn,hr1,hrR,hτ,hnscale,hw0,hw1,hwindow,hlarge,hdrift,hdrift',hwin,hrelax,hiso⟩ :=
    hg p.α hαp hα.2
  change 0 < mt p at hn
  change r p*D p^(1/12:ℝ) ≤ 1 at hrR
  change p.t.val/(mt p : ℝ) ≤ r p^2 at hτ
  change (13+Real.sqrt (2*p.t.val)*D p^(1/12:ℝ))/(mt p : ℝ) ≤ r p at hdrift'
  have hDr : D p*r p = p.α := by
    unfold r
    field_simp
  have hbounds := OAI.HardSphere.Bridge.sourceHalf_bounds ht hr hD hAlo
    (show sc.α0/2 ≤ D p*r p by rw [hDr]; exact hα.1)
    (show D p*r p ≤ 2*sc.α0 by rw [hDr]; exact hα.2)
  have hnlo : a*D p^2 ≤ (mt p : ℝ) := by
    simpa only [a, SFLean.Full.Torus.mt, hpt] using hbounds.1
  have hnhi : (mt p : ℝ) ≤ Cn*D p^2 := by
    simpa only [Cn, SFLean.Full.Torus.mt, hpt] using hbounds.2
  have hmesh : meshError Cn M.toReal cw a (D p) ≤ D p^(-12:ℝ) := by
    have hpow : 0 < D p^(12:ℝ) := Real.rpow_pos_of_pos hDp _
    calc
      _ ≤ 1/(D p^(12:ℝ)) := (le_div_iff₀ hpow).mpr (by nlinarith)
      _ = _ := by rw [Real.rpow_neg hDp.le, one_div]
  have hCreg : 64*(OAI.HardSphere.PathCutoff.meanCost+1) ≤ p.sc.Creg := by
    rw [hpsc]
    simpa only [←SFLean.Full.ThermalLocal.regularityThreshold_eq] using hsc.2.2
  have hK : (2000 : ℝ) ≤ p.K.val := by exact_mod_cast hp.2.2.1
  have hsmall : (D p^(1/12:ℝ)/6)*r p < (side p).val/2 := by
    have hh : (D p^(1/12:ℝ)/6)*r p ≤ 1/6 := by nlinarith [hrR]
    change (D p^(1/12:ℝ)/6)*r p < (p.K.val : ℝ)/2
    linarith
  let q := thermalParameters p
  let e := SFLean.Full.ThermalLocal.legEndpointTime q
  have hgp := thermal_geometry p hp
  have heval : e.val = (D p)⁻¹/p.t.val :=
    SFLean.Full.ThermalLocal.legEndpointTime_val hgp
  have hephys : t*e.val = (D p)⁻¹ := by
    have hh := SFLean.Full.ThermalLocal.legEndpointTime_physical hgp
    change p.t.val*e.val = (D p)⁻¹ at hh
    simpa only [hpt] using hh
  have hwin' : e.val*13 ≤ (sc.b0*D p^(-(1/3):ℝ)/8)/12 := by
    rw [heval]
    simpa only [hpsc] using hwin
  let y := nearestLift p (cellCenter p v) (s.1.1 i)
  let z := nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))
  let yc : Fin 3 → ℝ := fun j => y j
  let zc : Fin 3 → ℝ := fun j => z j
  let uc : Fin 3 → ℝ := fun j => u j
  let vc : Fin 3 → ℝ := fun j => cellCenter p v j
  have hpi (x z : R3) : ‖(fun j => x j)-(fun j => z j)‖ ≤ ‖x-z‖ :=
    SFLean.Full.ThermalLocal.pi_norm_le_euclidean (fun j => x j-z j)
  have hy : ‖yc-vc‖ ≤ 3 := (hpi y (cellCenter p v)).trans (source_start_bound p s v i hi)
  have hz : ‖zc-vc‖ ≤ 3 := (hpi z (cellCenter p v)).trans (source_end_bound p s v i hi)
  have hu' : ‖uc-vc‖ ≤ 3 := (hpi u (cellCenter p v)).trans
    (targetBox_bound p (by have hh := hp.2.2.1; omega) v w hw u hu)
  have hd (x : Fin 3 → ℝ) (hx : ‖x-vc‖ ≤ 3) : ‖uc-x‖ ≤ 13 := by
    have hh := norm_sub_le (uc-vc) (x-vc)
    rw [show (uc-vc)-(x-vc) = uc-x by abel] at hh
    linarith
  have hest := donor_cutoff_estimate ENNReal.toReal_nonneg hcw.le hC.le ha.le hD hb ht hr
    hW' hconf (side p) (mt p) hn hnlo hnhi
    (show t/(mt p : ℝ) ≤ r p^2 by simpa only [hpt] using hτ)
    hCreg hrelax hsmall
    (show (13+Real.sqrt (2*t)*D p^(1/12:ℝ))/(mt p : ℝ) ≤ r p by
      simpa only [hpt] using hdrift')
    hmesh yc zc uc vc e hephys hy hz hu' (hd yc hy) (hd zc hz) hwin'
  have htr := trialLaw_failure_le p s v i u
    {f | OAI.HardSphere.Bridge.TrialCutoff (side p) (mt p) (r p) (D p^(1/12:ℝ))
      p.sc.Creg e (s0 p/8) vc f}
    (OAI.HardSphere.Bridge.trialCutoff_measurable _ _ _ _ _ _ _ _)
    (cutoffSuccess p v) (fun f hf => cutoff_of_donor p hp v f hf)
  apply htr.trans
  simpa only [hpt, s0, hpsc, yc, zc, uc, y, z, Set.compl_setOf] using hest

end SFLean.Full.W.F2LTO010
