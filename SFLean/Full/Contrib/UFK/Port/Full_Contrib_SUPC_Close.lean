module

public import SFLean.Full.Contrib.SUPC.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.SUPC


open MeasureTheory Set
open scoped ENNReal
open SFLean.Full.Challenge.V2.Stiffness
open Paths SUPT

theorem P_Contrib_SUPC_containerJointSupply_of_residuals
    (hfk : SFLean.Full.Contrib.UFK.BasisStatement)
    (hremove : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_RemovalStatement) (hdensity : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_FieldDensityStatement)
    (hcal : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SpatialCalibrationStatement) (hlaw : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_SlabLawStatement)
    (hfree : _root_.SFLean.Full.Contrib.SUPT.FreeCutoffStatement)
    (heta : _root_.SFLean.Full.Contrib.SUPT.GaussianEtaStatement) (hgap : _root_.SFLean.Full.Contrib.SUPT.GaussianGapStatement)
    (hmoment : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_MarkedMomentStatement) :
    ∀ s, _root_.SFLean.Full.Contrib.SUPC.GoodSpatialC s → _root_.SFLean.Full.Challenge.V2.Stiffness.ContainerJointSupply s := by
  intro s hs
  have hmeas := _root_.SFLean.Full.Contrib.SUPC.observableMeasurability
  have hrates := _root_.SFLean.Full.Contrib.SUPC.goodSpatialC_rates hs (hcal hfk hremove hdensity)
  obtain ⟨Dl, hDl, hl⟩ := hlaw hfk s hs
  obtain ⟨k, C, C0, hk, hC, hC0, hm⟩ :=
    hmoment hfk hremove hdensity hfree hlaw s hs
  intro p hp hp1
  let p' := (p/6)^6
  have hp' : 0 < p' := by dsimp [p']; positivity
  have hp'1 : p' < 1 := _root_.pow_lt_one₀ (by positivity) (by linarith) (by norm_num)
  obtain ⟨De, hDe, he⟩ := _root_.SFLean.Full.Contrib.SUPC.endpoint_tests hmeas s hs hrates p' hp'
  obtain ⟨c, H, hc, hc1, hH, hv⟩ := _root_.SFLean.Full.Contrib.SUPC.visitor_payments heta hgap s hs.1 k hk C C0 hC hC0 p' hp'
  obtain ⟨tb, htb, htb1, Dd, hDd, hd⟩ := _root_.SFLean.Full.Contrib.SUPC.diameter_payments heta hgap s hs.1 k hk C C0 hC hC0 p' hp'
  refine ⟨H, hH, tb, htb, htb1, ?_⟩
  intro t ht
  have ht1 := ht.trans htb1
  obtain ⟨Ds, hDs, hsc⟩ := _root_.SFLean.Full.Contrib.SUPC.scale_floor s hs.1 t ht1
  obtain ⟨Dv, hDv, hvp⟩ := hv t ht1
  obtain ⟨Di, hDi, hip⟩ := _root_.SFLean.Full.Contrib.SUPC.irregular_payments heta hgap s hs.1 k hk C C0 hC hC0 p' hp' hp'1 t ht1
  let D0 := _root_.Max.max 3 (_root_.Max.max Dl (_root_.Max.max De (_root_.Max.max Dd (_root_.Max.max Ds (_root_.Max.max Dv (_root_.Max.max Di (k.floor t.val)))))))
  have h30 : 3 ≤ D0 := by simp [D0]
  have hl0 : Dl ≤ D0 := by simp [D0, _root_.le_max_iff]
  have he0 : De ≤ D0 := by simp [D0, _root_.le_max_iff]
  have hd0 : Dd ≤ D0 := by simp [D0, _root_.le_max_iff]
  have hs0 : Ds ≤ D0 := by simp [D0, _root_.le_max_iff]
  have hv0 : Dv ≤ D0 := by simp [D0, _root_.le_max_iff]
  have hi0 : Di ≤ D0 := by simp [D0, _root_.le_max_iff]
  have hf0 : k.floor t.val ≤ D0 := by simp [D0, _root_.le_max_iff]
  refine ⟨D0, _root_.lt_of_lt_of_le (by norm_num) h30, ?_⟩
  intro Ω hopen hne hbounded K hK hscale N hN
  dsimp only
  intro α hαlo hαhi T hT hD h A hA
  let q : _root_.SFLean.Full.Contrib.SUPC.Job := ⟨Ω, ⟨K, hK⟩, N, α, T, t⟩
  have hden : _root_.SFLean.Full.Contrib.SUPC.density q = (N : ℝ)/((K : ℝ)^3*_root_.SFLean.Full.Challenge.V2.Stiffness.shapeVolume Ω) := _root_.SFLean.Full.Contrib.SUPC.density_eq q
  have hq : _root_.SFLean.Full.Contrib.SUPC.InRange s D0 q := by
    refine ⟨⟨hopen, hne, hbounded, hscale⟩, hN, hαlo, hαhi, ?_, ?_, h, ht1⟩
    · change T.val ≤ (s.alpha0/16)/_root_.Real.log (_root_.SFLean.Full.Contrib.SUPC.density q)
      rw [hden]
      exact hT
    · rw [hden]
      exact hD
  have hq3 := _root_.SFLean.Full.Contrib.SUPC.inRange_mono s h30 q hq
  have hLaw := hl q (_root_.SFLean.Full.Contrib.SUPC.inRange_mono s hl0 q hq)
  have hM : _root_.SFLean.Full.Contrib.SUPC.MomentBound s k C C0 q := hm q hq3
    (hsc q _root_.rfl (_root_.SFLean.Full.Contrib.SUPC.inRange_mono s hs0 q hq)) (hf0.trans hq.2.2.2.2.2.1)
  have hEnd := he q (_root_.SFLean.Full.Contrib.SUPC.inRange_mono s he0 q hq) hLaw.2.2.2.1 hLaw.2.2.2.2 H
  have htests : ∀ j : _root_.Fin 6, _root_.SFLean.Full.Contrib.SUPC.testBound s q H p' j := by
    intro j
    fin_cases j
    · exact hEnd 0 (by norm_num)
    · exact hEnd 1 (by norm_num)
    · exact hEnd 2 (by norm_num)
    · exact _root_.SFLean.Full.Contrib.SUPC.moment_test hmeas s hs k C C0 q hq3 hM H p' (c*t.val) .visitors hp'
        (hvp q _root_.rfl (_root_.SFLean.Full.Contrib.SUPC.inRange_mono s hv0 q hq))
    · exact _root_.SFLean.Full.Contrib.SUPC.moment_test hmeas s hs k C C0 q hq3 hM H p' (1-_root_.Real.log p') .irregular hp'
        (hip q _root_.rfl (_root_.SFLean.Full.Contrib.SUPC.inRange_mono s hi0 q hq) H)
    · exact _root_.SFLean.Full.Contrib.SUPC.moment_test hmeas s hs k C C0 q hq3 hM H p' 1 .diameter hp'
        (hd q (_root_.SFLean.Full.Contrib.SUPC.inRange_mono s hd0 q hq) ht H)
  have hout := _root_.SFLean.Full.Contrib.SUPC.six_tests s q H p hp hp1 htests A hA
  have hsq : _root_.SFLean.Full.Contrib.SUPC.slab q = _root_.SFLean.Full.Challenge.V2.Stiffness.containerSlab q.N (_root_.SFLean.Full.Contrib.SUPC.length q) (q.alpha/_root_.SFLean.Full.Contrib.SUPC.density q) q.shape
      (_root_.SFLean.Full.Challenge.V2.Stiffness.betaOf q.T) q.t h := by
    unfold _root_.SFLean.Full.Contrib.SUPC.slab
    exact _root_.dite_eq_left h
  rw [hsq] at hout
  simpa [_root_.SFLean.Full.Contrib.SUPC.params, hden, q, _root_.SFLean.Full.Contrib.SUPC.length, _root_.SFLean.Full.Challenge.V2.Stiffness.integerLength] using hout

end SFLean.Full.Contrib.UFK
