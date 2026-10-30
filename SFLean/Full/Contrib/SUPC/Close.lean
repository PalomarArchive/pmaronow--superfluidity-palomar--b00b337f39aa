module

public import SFLean.Full.Contrib.SUPC.MomentTests
public import SFLean.Full.Contrib.SUPC.Endpoints
public import SFLean.Full.Contrib.SUPC.Measurability

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Contrib.SUPC
open SFLean.Full.Challenge.V2.Stiffness
open Paths SUPT

theorem containerJointSupply_of_residuals
    (hfk : BHYP.FeynmanKacStatement)
    (hremove : RemovalStatement) (hdensity : FieldDensityStatement)
    (hcal : SpatialCalibrationStatement) (hlaw : SlabLawStatement)
    (hfree : SUPT.FreeCutoffStatement)
    (heta : SUPT.GaussianEtaStatement) (hgap : SUPT.GaussianGapStatement)
    (hmoment : MarkedMomentStatement) :
    ∀ s, GoodSpatialC s → ContainerJointSupply s := by
  intro s hs
  have hmeas := observableMeasurability
  have hrates := goodSpatialC_rates hs (hcal hfk hremove hdensity)
  obtain ⟨Dl, hDl, hl⟩ := hlaw hfk s hs
  obtain ⟨k, C, C0, hk, hC, hC0, hm⟩ :=
    hmoment hfk hremove hdensity hfree hlaw s hs
  intro p hp hp1
  let p' := (p/6)^6
  have hp' : 0 < p' := by dsimp [p']; positivity
  have hp'1 : p' < 1 := pow_lt_one₀ (by positivity) (by linarith) (by norm_num)
  obtain ⟨De, hDe, he⟩ := endpoint_tests hmeas s hs hrates p' hp'
  obtain ⟨c, H, hc, hc1, hH, hv⟩ := visitor_payments heta hgap s hs.1 k hk C C0 hC hC0 p' hp'
  obtain ⟨tb, htb, htb1, Dd, hDd, hd⟩ := diameter_payments heta hgap s hs.1 k hk C C0 hC hC0 p' hp'
  refine ⟨H, hH, tb, htb, htb1, ?_⟩
  intro t ht
  have ht1 := ht.trans htb1
  obtain ⟨Ds, hDs, hsc⟩ := scale_floor s hs.1 t ht1
  obtain ⟨Dv, hDv, hvp⟩ := hv t ht1
  obtain ⟨Di, hDi, hip⟩ := irregular_payments heta hgap s hs.1 k hk C C0 hC hC0 p' hp' hp'1 t ht1
  let D0 := max 3 (max Dl (max De (max Dd (max Ds (max Dv (max Di (k.floor t.val)))))))
  have h30 : 3 ≤ D0 := by simp [D0]
  have hl0 : Dl ≤ D0 := by simp [D0, le_max_iff]
  have he0 : De ≤ D0 := by simp [D0, le_max_iff]
  have hd0 : Dd ≤ D0 := by simp [D0, le_max_iff]
  have hs0 : Ds ≤ D0 := by simp [D0, le_max_iff]
  have hv0 : Dv ≤ D0 := by simp [D0, le_max_iff]
  have hi0 : Di ≤ D0 := by simp [D0, le_max_iff]
  have hf0 : k.floor t.val ≤ D0 := by simp [D0, le_max_iff]
  refine ⟨D0, lt_of_lt_of_le (by norm_num) h30, ?_⟩
  intro Ω hopen hne hbounded K hK hscale N hN
  dsimp only
  intro α hαlo hαhi T hT hD h A hA
  let q : Job := ⟨Ω, ⟨K, hK⟩, N, α, T, t⟩
  have hden : density q = (N : ℝ)/((K : ℝ)^3*shapeVolume Ω) := density_eq q
  have hq : InRange s D0 q := by
    refine ⟨⟨hopen, hne, hbounded, hscale⟩, hN, hαlo, hαhi, ?_, ?_, h, ht1⟩
    · change T.val ≤ (s.alpha0/16)/Real.log (density q)
      rw [hden]
      exact hT
    · rw [hden]
      exact hD
  have hq3 := inRange_mono s h30 q hq
  have hLaw := hl q (inRange_mono s hl0 q hq)
  have hM : MomentBound s k C C0 q := hm q hq3
    (hsc q rfl (inRange_mono s hs0 q hq)) (hf0.trans hq.2.2.2.2.2.1)
  have hEnd := he q (inRange_mono s he0 q hq) hLaw.2.2.2.1 hLaw.2.2.2.2 H
  have htests : ∀ j : Fin 6, testBound s q H p' j := by
    intro j
    fin_cases j
    · exact hEnd 0 (by norm_num)
    · exact hEnd 1 (by norm_num)
    · exact hEnd 2 (by norm_num)
    · exact moment_test hmeas s hs k C C0 q hq3 hM H p' (c*t.val) .visitors hp'
        (hvp q rfl (inRange_mono s hv0 q hq))
    · exact moment_test hmeas s hs k C C0 q hq3 hM H p' (1-Real.log p') .irregular hp'
        (hip q rfl (inRange_mono s hi0 q hq) H)
    · exact moment_test hmeas s hs k C C0 q hq3 hM H p' 1 .diameter hp'
        (hd q (inRange_mono s hd0 q hq) ht H)
  have hout := six_tests s q H p hp hp1 htests A hA
  have hsq : slab q = containerSlab q.N (length q) (q.alpha/density q) q.shape
      (betaOf q.T) q.t h := by
    unfold slab
    exact dite_eq_left h
  rw [hsq] at hout
  simpa [params, hden, q, length, integerLength] using hout

theorem commonThermalSupply_of_residuals
    (hfk : BHYP.FeynmanKacStatement) (htfk : TorusFKStatement)
    (hrt : SUPT.RemovalStatement) (hdt : SUPT.FieldDensityStatement)
    (hct : SUPT.SpatialCalibrationStatement) (hlt : SUPT.SlabLawStatement)
    (hfree : SUPT.FreeCutoffStatement) (hmt : SUPT.ObservableMeasurabilityStatement)
    (heta : SUPT.GaussianEtaStatement) (hgap : SUPT.GaussianGapStatement)
    (hmomt : SUPT.MarkedMomentStatement)
    (hrc : RemovalStatement) (hdc : FieldDensityStatement)
    (hcc : SpatialCalibrationStatement) (hlc : SlabLawStatement)
    (hmomc : MarkedMomentStatement) :
    CommonThermalSupplyStatement := by
  obtain ⟨s, hs⟩ := goodSpatialC_exists
  exact ⟨s, goodSpatial_numerical hs.1,
    SUPT.torusJointSupply_of_residuals (htfk hfk) productTrace entropySSA mixtureDPI
      hrt hdt hct hlt hfree hmt heta hgap hmomt s hs.1,
    containerJointSupply_of_residuals hfk hrc hdc hcc hlc hfree heta hgap hmomc s hs⟩

end SFLean.Full.Contrib.SUPC
