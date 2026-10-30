module

public import SFLean.W.CC01.Vuln.Regular
public import SFLean.W.LNX010.Laws
public import SFLean.W.LNX011.FreeTrial
public import SFLean.W.LNX030.Reversal
public import SFLean.W.LNX044.MidpointEvents
public import SFLean.W.LNX035.Tables
public import SFLean.W.LNX045.Borel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.CC01.Vuln
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem leg_continuous (t : ℝ) (y z : R3) : Continuous (leg t y z) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : Noise3 × Time => (1-q.2.val) • y + q.2.val • z +
    Real.sqrt (2*t) • WithLp.toLp 2 (fun c => pin (q.1 c) q.2))
  unfold pin
  fun_prop

theorem leg_law (t : Duration) (y z : R3) :
    noise3.map (leg t.val y z) = bridgeLaw t y z := by
  rw [SFLean.Full.W.LNX010.bridge_eq, ← OAI.HardSphere.Bridge.pinned_law,
    Measure.map_map (OAI.HardSphere.Bridge.leg_continuous t.val y z).measurable
      OAI.HardSphere.Bridge.pinned_continuous.measurable,
    Measure.map_map SFLean.Full.W.LNX010.liftCurve_continuous.measurable
      ((OAI.HardSphere.Bridge.leg_continuous t.val y z).measurable.comp
        OAI.HardSphere.Bridge.pinned_continuous.measurable),
    ← SFLean.Full.W.LNX010.noise3_eq]
  congr 1

theorem reverse_leg_law (t : Duration) (y z : R3) :
    noise3.map (fun w => reversePath (leg t.val y z w)) = bridgeLaw t z y := by
  change noise3.map (reversePath ∘ leg t.val y z) = _
  rw [← Measure.map_map SFLean.Full.W.LNX030.reversePath_continuous.measurable
    (leg_continuous t.val y z).measurable, leg_law,
    SFLean.Full.W.LNX030.bridgeLaw_reverse]

theorem trial_halves (t : ℝ) (y z u : R3) (w : Noise3 × Noise3) :
    (∀ s : Time, s.val ≤ 1/2 → trialPath t y z u w s = minusExtension (leg t y u w.1) s) ∧
    (∀ s : Time, 1/2 ≤ s.val → trialPath t y z u w s =
      plusExtension (reversePath (leg t z u w.2)) s) := by
  constructor
  · intro s hs
    have hr : reverseTime (rightTime s) = 1 := by
      apply Subtype.ext
      simp [reverseTime, rightTime, max_eq_right (by linarith : 2*s.val-1 ≤ 0)]
    simp only [trialPath, ContinuousMap.coe_mk, hr, SFLean.Full.W.LNX011.leg_one,
      add_sub_cancel_right, minusExtension]
  · intro s hs
    have hl : leftTime s = 1 := by
      apply Subtype.ext
      simp [leftTime, min_eq_right (by linarith : 1 ≤ 2*s.val)]
    simp only [trialPath, ContinuousMap.coe_mk, hl, SFLean.Full.W.LNX011.leg_one,
      add_sub_cancel_left, plusExtension, reversePath]

theorem successful_halves (p : Parameters) (hp : standing p) (v : Cell)
    (z : Marked p) (i : Row p) (hi : i ∈ retained p z.2)
    (w : Path) (hw : w ∈ successful p.spatial (D p) p.alpha p.t.val v z.1.2.2 i) :
    halfMinus p (w 0) w ∧ halfPlus p (w 1) w ∧ avoidsFrozen p (expose p z) w := by
  refine ⟨(confined_regular_halves p hp v w hw.1).1,
    (confined_regular_halves p hp v w hw.1).2, ?_⟩
  intro k j f hf s
  have hk : k ∉ retained p z.2 := by
    by_contra hk
    simp [expose, hk] at hf
  have hki : k ≠ i := fun h => hk (h ▸ hi)
  have he : f = pathOf p z.1 k := by
    have he : (z.1.2.1.val k, pathOf p z.1 k) = (j,f) := by
      simpa only [expose, if_neg hk, Sum.inr.injEq] using hf
    exact (congrArg Prod.snd he).symm
  rw [he]
  exact lt_of_not_ge (fun h => hw.2 k hki ⟨s, h⟩)

theorem successful_measurable (p : Parameters) (v : Cell) (s : SlabSample p) (i : Row p) :
    MeasurableSet (successful p.spatial (D p) p.alpha p.t.val v s.2.2 i) := by
  have hc : IsClosed {w : Path | ∀ u : Time, dist (w u) (center v) ≤ 10} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun u => isClosed_le (by fun_prop) continuous_const
  have ha : MeasurableSet {w : Path | ∀ j : Row p, j ≠ i →
      ∀ u : Time, r p < dist (w u) (particle s.2.2 j u)} := by
    simp only [setOf_forall]
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    simpa only [setOf_forall, id_eq] using
      (SFLean.Full.W.LNX045.measurableSet_all_avoid measurable_id
        (measurable_const (a := particle s.2.2 j)) (r p))
  convert ((SFLean.Full.W.LNX010.regular_measurable p.spatial (D p) p.alpha p.t.val).inter
    hc.measurableSet).inter ha using 1
  ext w
  simp only [successful, confinedRegular, collision, mem_inter_iff, mem_setOf_eq,
    not_exists, not_le, r, and_assoc]

theorem trial_success_le_product (p : Parameters) (hp : standing p)
    (z : Marked p) (v : Cell) (i : Row p) (hi : i ∈ retained p z.2)
    (hs : ∀ i, pathOf p z.1 i 0 = z.1.1.1 i ∧
      pathOf p z.1 i 1 = z.1.1.2 (z.1.2.1.val i)) (u : R3) :
    trial p.t.val (z.1.2.2 0 i) (z.1.2.2 1 i) u
      (successful p.spatial (D p) p.alpha p.t.val v z.1.2.2 i) ≤
      pMinus p (expose p z) i u*pPlus p (expose p z) (z.1.2.1.val i) u := by
  let A := SFLean.Full.W.LNX044.minusSet p (expose p z) i
  let B := SFLean.Full.W.LNX044.plusSet p (expose p z) (z.1.2.1.val i)
  have hA : MeasurableSet A := SFLean.Full.W.LNX044.minusSet_measurable p _ i
  have hB : MeasurableSet B := SFLean.Full.W.LNX044.plusSet_measurable p _ _
  let f := leg p.t.val (z.1.2.2 0 i) u
  let g := fun w => reversePath (leg p.t.val (z.1.2.2 1 i) u w)
  have hf : Measurable f := (leg_continuous _ _ _).measurable
  have hg : Measurable g := SFLean.Full.W.LNX030.reversePath_continuous.measurable.comp
    (leg_continuous _ _ _).measurable
  letI := SFLean.Full.W.LNX011.noise3_probability
  have hsub : (trialPath p.t.val (z.1.2.2 0 i) (z.1.2.2 1 i) u) ⁻¹'
      successful p.spatial (D p) p.alpha p.t.val v z.1.2.2 i ⊆
      (f ⁻¹' A) ×ˢ (g ⁻¹' B) := by
    intro w hw
    let q := trialPath p.t.val (z.1.2.2 0 i) (z.1.2.2 1 i) u w
    have he := SFLean.Full.W.LNX011.trialPath_endpoints p.t.val (z.1.2.2 0 i) (z.1.2.2 1 i) u w
    have hh := successful_halves p hp v z i hi q hw
    have hc := trial_halves p.t.val (z.1.2.2 0 i) (z.1.2.2 1 i) u w
    have h0 : q 0 = (expose p z).1.1 i := he.1.trans (hs i).1
    have h1 : q 1 = (expose p z).1.2 (z.1.2.1.val i) := he.2.2.trans (hs i).2
    constructor
    · refine ⟨(SFLean.Full.W.LNX044.halfMinus_congr p hp _ q (minusExtension (f w.1))
        hc.1).mp (h0 ▸ hh.1), ?_⟩
      intro k j a ha s hs'
      rw [← hc.1 s hs']
      exact hh.2.2 k j a ha s
    · refine ⟨(SFLean.Full.W.LNX044.halfPlus_congr p hp _ q (plusExtension (g w.2))
        hc.2).mp (h1 ▸ hh.2.1), ?_⟩
      intro k j a ha s hs'
      rw [← hc.2 s hs']
      exact hh.2.2 k j a ha s
  calc
    _ ≤ (noise3.prod noise3) ((f ⁻¹' A) ×ˢ (g ⁻¹' B)) := by
      have hm : Measurable (trialPath p.t.val (z.1.2.2 0 i) (z.1.2.2 1 i) u) := by
        simpa only [Function.comp_def, id_eq] using
          (((SFLean.Full.W.LNX011.continuous_trialPath _ _ _).comp
            (continuous_const.prodMk continuous_id)).measurable)
      rw [trial, Measure.map_apply hm
        (successful_measurable p v z.1 i)]
      exact measure_mono hsub
    _ = (noise3.map f) A*(noise3.map g) B := by
      rw [Measure.prod_prod, Measure.map_apply hf hA, Measure.map_apply hg hB]
    _ = _ := by
      rw [show noise3.map f = bridgeLaw p.t (z.1.2.2 0 i) u from leg_law _ _ _,
        show noise3.map g = bridgeLaw p.t u (z.1.2.2 1 i) from reverse_leg_law _ _ _,
        SFLean.Full.W.LNX044.pPlus_eq_measure]
      congr 2
      · exact congrArg (fun y => bridgeLaw p.t y u) (hs i).1
      · exact congrArg (fun y => bridgeLaw p.t u y) (hs i).2

end SFLean.Full.W.CC01.Vuln
