module

public import SFLean.Full.Contrib.SUPT.MomentTests
public import SFLean.Full.Contrib.SUPT.Endpoints

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace SFLean.Full.Contrib.SUPT
open SFLean.Full.Challenge.V2.Stiffness

/-- Torus closing diagnostic, at the exact frozen supply type. -/
theorem torusJointSupply_of_residuals
    (hfk : ScalarFKStatement) (htr : ProductTraceStatement)
    (hssa : EntropySSAStatement) (hdpi : MixtureDPIStatement)
    (hremove : RemovalStatement) (hdensity : FieldDensityStatement)
    (hcal : SpatialCalibrationStatement) (hlaw : SlabLawStatement)
    (hfree : FreeCutoffStatement) (hmeas : ObservableMeasurabilityStatement)
    (heta : GaussianEtaStatement) (hgap : GaussianGapStatement)
    (hmoment : MarkedMomentStatement) :
    ∀ s, GoodSpatial s → TorusJointSupply s := by
  intro s hs
  have hrates := goodSpatial_rates hs (hcal hfk htr hssa hdpi hremove hdensity)
  obtain ⟨Dl, hDl, hl⟩ := hlaw hfk htr s hs
  obtain ⟨k, C, C0, hk, hC, hC0, hm⟩ :=
    hmoment hfk htr hssa hremove hdensity hfree hlaw s hs
  intro p hp hp1
  let p' := (p/6)^6
  have hp' : 0 < p' := by dsimp [p']; positivity
  have hp'1 : p' < 1 := pow_lt_one₀ (by positivity) (by linarith) (by norm_num)
  obtain ⟨De, hDe, he⟩ := endpoint_tests hmeas s hs hrates p' hp'
  obtain ⟨c, H, hc, hc1, hH, hv⟩ := visitor_payments heta hgap s hs k hk C C0 hC hC0 p' hp'
  obtain ⟨tb, htb, htb1, Dd, hDd, hd⟩ := diameter_payments heta hgap s hs k hk C C0 hC hC0 p' hp'
  refine ⟨H, hH, tb, htb, htb1, ?_⟩
  intro t ht
  have ht1 := ht.trans htb1
  obtain ⟨Ds, hDs, hsc⟩ := scale_floor s hs t ht1
  obtain ⟨Dv, hDv, hvp⟩ := hv t ht1
  obtain ⟨Di, hDi, hip⟩ := irregular_payments heta hgap s hs k hk C C0 hC hC0 p' hp' hp'1 t ht1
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
  intro K hK hK100 N hN
  dsimp only
  intro α hαlo hαhi T hT hD h A
  let q : Job := ⟨⟨K, hK⟩, N, α, T, t⟩
  have hq : InRange s D0 q := ⟨hK100, hN, hαlo, hαhi, hT, hD, h, ht1⟩
  have hq3 := inRange_mono s h30 q hq
  have hLaw := hl q (inRange_mono s hl0 q hq)
  have hM : MomentBound s k C C0 q := hm q hq3
    (hsc q rfl (inRange_mono s hs0 q hq)) (hf0.trans hD)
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
  have hout := six_tests s q H p hp hp1 htests A
  change torusSlab q.N (length q) (q.alpha/density q) (betaOf q.T) q.t h
    {x | ∀ v ∈ A, ¬Thermal.certificate (length q) (params s q H) v x} ≤ _
  have hsq : slab q = torusSlab q.N (length q) (q.alpha/density q) (betaOf q.T) q.t h := by
    unfold slab
    exact dite_eq_left h
  rw [←hsq]
  exact hout

theorem torusThermalSupply_of_joint
    (h : ∀ s, GoodSpatial s → TorusJointSupply s) : TorusThermalSupplyStatement := by
  obtain ⟨s, hs⟩ := goodSpatial_exists
  exact ⟨s, goodSpatial_numerical hs, h s hs⟩

end SFLean.Full.Contrib.SUPT
