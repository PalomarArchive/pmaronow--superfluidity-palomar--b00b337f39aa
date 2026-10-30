module

public import SFLean.Full.Fix2.LTOR.SamplingNodes
public import SFLean.Full.Defs.Paths.OAIBridge
public import OAI.Analysis.HardSphere.Bridges.BridgeWiener
public import OAI.Analysis.HardSphere.Bridges.ReferenceHit

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2LTO010
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def vectorCurve (f : C(Time, Fin 3 → ℝ)) : C(Time, R3) :=
  ⟨fun s => WithLp.toLp 2 (f s), by fun_prop⟩

theorem vectorCurve_continuous : Continuous vectorCurve := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, Fin 3 → ℝ) × Time => WithLp.toLp 2 (z.1 z.2))
  fun_prop

theorem halfBridge_law (p : SlabParams) (x y : R3) :
    normalizedHalfBridge p x y = OAI.HardSphere.Bridge.law.map
      (fun b => vectorCurve
        (OAI.HardSphere.Bridge.leg p.t.val (fun j => x j) (fun j => y j) b)) := by
  have hcoord : Measurable (OAIBridge.coordinatePaths 1) := by
    apply Measurable.of_eval
    intro d
    exact measurable_wienerPath.comp (measurable_pi_apply d)
  have hnoise := OAI.HardSphere.Bridge.centeredNoise_preserving.comp
    (show MeasurePreserving (OAIBridge.coordinatePaths 1) (independentNoise 1)
      (OAI.HardSphere.coordinateWiener 1) from
      ⟨hcoord, OAIBridge.coordinate_wiener_correspondence 1⟩)
  have hleg : Measurable (fun b => vectorCurve
      (OAI.HardSphere.Bridge.leg p.t.val (fun j => x j) (fun j => y j) b)) :=
    vectorCurve_continuous.measurable.comp
      (OAI.HardSphere.Bridge.leg_continuous _ _ _).measurable
  have hp : Measurable (fun w : ContainerPath 1 => containerParticlePath 1 w 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ContainerPath 1 × Time => z.1 z.2 0)
    fun_prop
  rw [normalizedHalfBridge, normalizedEuclideanBridge, Measure.map_map hp
    (measurable_euclideanPaths 1 p.t (fun _ => x) (fun _ => y)),
    ←hnoise.map_eq, Measure.map_map hleg hnoise.measurable]
  congr 1
  funext w
  ext s j
  change x j + s.val*(y j-x j)+Real.sqrt (2*p.t.val)*bridge (w (0,j)) s = _
  rw [OAIBridge.bridge_correspondence.1, OAI.HardSphere.Wiener.bridge_apply]
  simp only [Function.comp_apply, vectorCurve, ContinuousMap.coe_mk,
    OAI.HardSphere.Bridge.leg, OAI.HardSphere.Bridge.mean,
    OAI.HardSphere.Bridge.centeredNoise_eval, OAIBridge.coordinatePaths]
  change x j + s.val*(y j-x j)+Real.sqrt (2*p.t.val)*
    (wienerPath (w (0,j)) s-s.val*wienerPath (w (0,j)) 1) =
    (1-s.val)*x j+s.val*y j+Real.sqrt (2*p.t.val)*
    (wienerPath (w (0,j)) s-s.val*wienerPath (w (0,j)) 1)
  ring

def joinedLift (b : C(Time,R3) × C(Time,R3)) : C(Time,R3) :=
  ⟨fun s => b.1 (minusTime s)+b.2 (plusTime s)-b.2 zeroTime, by
    unfold minusTime plusTime
    fun_prop⟩

def joinedProjection (p : SlabParams) (b : C(Time,R3) × C(Time,R3)) : RowPath p :=
  ⟨fun s => project (side p) (joinedLift b s), by unfold project; fun_prop⟩

theorem joinedProjection_continuous (p : SlabParams) : Continuous (joinedProjection p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (C(Time,R3) × C(Time,R3)) × Time =>
    project (side p) (z.1.1 (minusTime z.2)+z.1.2 (plusTime z.2)-z.1.2 zeroTime))
  unfold project minusTime plusTime
  fun_prop

theorem glueTrial_eq (p : SlabParams) (b c : C(Time,R3))
    (h : b oneTime = c zeroTime) : glueTrial p b c = joinedProjection p (b,c) := by
  have he (s : Time) : joinedProjection p (b,c) s =
      if s.val ≤ 1/2 then project (side p) (b (minusTime s))
      else project (side p) (c (plusTime s)) := by
    by_cases hs : s.val ≤ 1/2
    · have hp : plusTime s = zeroTime := by
        apply Subtype.ext
        exact max_eq_left (by linarith)
      rw [ite_eq_left hs]
      simp [joinedProjection, joinedLift, hp]
    · have hm : minusTime s = oneTime := by
        apply Subtype.ext
        exact min_eq_left (by linarith)
      rw [ite_eq_right hs]
      simp [joinedProjection, joinedLift, hm, h]
  have hg : ∀ s : Time, glueTrial p b c s =
      if s.val ≤ 1/2 then project (side p) (b (minusTime s))
      else project (side p) (c (plusTime s)) := by
    unfold glueTrial
    exact Classical.epsilon_spec (p := fun ω : RowPath p => ∀ s : Time,
      ω s = if s.val ≤ 1/2 then project (side p) (b (minusTime s))
      else project (side p) (c (plusTime s))) ⟨joinedProjection p (b,c), he⟩
  exact ContinuousMap.ext (fun s => (hg s).trans (he s).symm)

theorem halfBridge_endpoints (p : SlabParams) (x y : R3) :
    ∀ᵐ b ∂normalizedHalfBridge p x y, b zeroTime = x ∧ b oneTime = y := by
  rw [halfBridge_law]
  have hm : Measurable (fun b => vectorCurve
      (OAI.HardSphere.Bridge.leg p.t.val (fun j => x j) (fun j => y j) b)) :=
    vectorCurve_continuous.measurable.comp
      (OAI.HardSphere.Bridge.leg_continuous _ _ _).measurable
  have he : MeasurableSet {b : C(Time,R3) | b zeroTime = x ∧ b oneTime = y} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)
  apply (ae_map_iff hm.aemeasurable he).2
  filter_upwards [OAI.HardSphere.Bridge.leg_endpoints_ae p.t.val
    (fun j => x j) (fun j => y j)] with b hb
  constructor
  · change WithLp.toLp 2 (OAI.HardSphere.Bridge.leg p.t.val _ _ b 0) = x
    rw [hb.1]
  · change WithLp.toLp 2 (OAI.HardSphere.Bridge.leg p.t.val _ _ b 1) = y
    rw [hb.2]

theorem halfBridge_probability (p : SlabParams) (x y : R3) :
    IsProbabilityMeasure (normalizedHalfBridge p x y) := by
  rw [halfBridge_law]
  infer_instance

theorem trialLaw_joined (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (i : Row p) (u : R3) : trialLawV2 p s v i u = Measure.map (joinedProjection p)
    ((normalizedHalfBridge p (nearestLift p (cellCenter p v) (s.1.1 i)) u).prod
      (normalizedHalfBridge p u (nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))))) := by
  let x := nearestLift p (cellCenter p v) (s.1.1 i)
  let z := nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))
  letI := halfBridge_probability p x u
  letI := halfBridge_probability p u z
  apply Measure.map_congr
  have hleft := (measurePreserving_fst (μ := normalizedHalfBridge p x u)
    (ν := normalizedHalfBridge p u z)).quasiMeasurePreserving.ae (halfBridge_endpoints p x u)
  have hright := (measurePreserving_snd (μ := normalizedHalfBridge p x u)
    (ν := normalizedHalfBridge p u z)).quasiMeasurePreserving.ae (halfBridge_endpoints p u z)
  filter_upwards [hleft, hright] with b hb hc
  exact glueTrial_eq p b.1 b.2 (hb.2.trans hc.1.symm)

def trialProjection (p : SlabParams) (f : C(Time, Fin 3 → ℝ)) : RowPath p :=
  ⟨fun s => project (side p) (WithLp.toLp 2 (f s)), by unfold project; fun_prop⟩

theorem trialProjection_continuous (p : SlabParams) : Continuous (trialProjection p) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : C(Time, Fin 3 → ℝ) × Time =>
    project (side p) (WithLp.toLp 2 (z.1 z.2)))
  unfold project
  fun_prop

theorem trialLaw_donor (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (i : Row p) (u : R3) : trialLawV2 p s v i u =
    (OAI.HardSphere.Bridge.trialKernel p.t.val
      (fun j => nearestLift p (cellCenter p v) (s.1.1 i) j)
      (fun j => nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i)) j)
      (fun j => u j)).map (trialProjection p) := by
  let x := nearestLift p (cellCenter p v) (s.1.1 i)
  let z := nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))
  let F := fun b => vectorCurve
    (OAI.HardSphere.Bridge.leg p.t.val (fun j => x j) (fun j => u j) b)
  let G := fun b => vectorCurve
    (OAI.HardSphere.Bridge.leg p.t.val (fun j => u j) (fun j => z j) b)
  have hF : Measurable F := vectorCurve_continuous.measurable.comp
    (OAI.HardSphere.Bridge.leg_continuous _ _ _).measurable
  have hG : Measurable G := vectorCurve_continuous.measurable.comp
    (OAI.HardSphere.Bridge.leg_continuous _ _ _).measurable
  let T := Prod.map OAI.HardSphere.Bridge.pinned
    (OAI.HardSphere.Bridge.reverseNoise ∘ OAI.HardSphere.Bridge.pinned)
  have hpin : MeasurePreserving OAI.HardSphere.Bridge.pinned
      OAI.HardSphere.Bridge.law OAI.HardSphere.Bridge.law :=
    ⟨OAI.HardSphere.Bridge.pinned_continuous.measurable, OAI.HardSphere.Bridge.pinned_law⟩
  have hT : MeasurePreserving T
      (OAI.HardSphere.Bridge.law.prod OAI.HardSphere.Bridge.law)
      (OAI.HardSphere.Bridge.law.prod OAI.HardSphere.Bridge.law) :=
    hpin.prod (OAI.HardSphere.Bridge.reverseNoise_preserving.comp hpin)
  have htrial : Measurable (OAI.HardSphere.Bridge.trialPath p.t.val
      (fun j => x j) (fun j => z j) (fun j => u j)) :=
    ((OAI.HardSphere.Bridge.trialPath_continuous p.t.val
      (fun j => x j) (fun j => z j)).comp (continuous_const.prodMk continuous_id)).measurable
  rw [trialLaw_joined, halfBridge_law, halfBridge_law,
    Measure.map_prod_map _ _ hF hG,
    Measure.map_map (joinedProjection_continuous p).measurable (hF.prodMap hG),
    OAI.HardSphere.Bridge.trialKernel_apply,
    Measure.map_map (trialProjection_continuous p).measurable htrial]
  change (OAI.HardSphere.Bridge.law.prod OAI.HardSphere.Bridge.law).map
      (joinedProjection p ∘ Prod.map F G) = _
  conv_lhs => rw [←hT.map_eq, Measure.map_map
    ((joinedProjection_continuous p).measurable.comp (hF.prodMap hG)) hT.measurable]
  congr 1
  funext b
  apply ContinuousMap.ext
  intro a
  have hm : minusTime a = OAI.HardSphere.Bridge.leftTime a := by
    apply Subtype.ext
    exact min_comm _ _
  have hp : plusTime a = OAI.HardSphere.Bridge.rightTime a := by
    apply Subtype.ext
    exact max_comm _ _
  have hzero : OAI.HardSphere.Wiener.reverseTime zeroTime = (1 : Time) := by
    apply Subtype.ext
    norm_num [OAI.HardSphere.Wiener.reverseTime, zeroTime]
  change project (side p)
    (WithLp.toLp 2 (OAI.HardSphere.Bridge.leg p.t.val (fun j => x j) (fun j => u j)
        (OAI.HardSphere.Bridge.pinned b.1) (minusTime a)) +
      WithLp.toLp 2 (OAI.HardSphere.Bridge.leg p.t.val (fun j => u j) (fun j => z j)
        (OAI.HardSphere.Bridge.reverseNoise (OAI.HardSphere.Bridge.pinned b.2)) (plusTime a)) -
      WithLp.toLp 2 (OAI.HardSphere.Bridge.leg p.t.val (fun j => u j) (fun j => z j)
        (OAI.HardSphere.Bridge.reverseNoise (OAI.HardSphere.Bridge.pinned b.2)) zeroTime)) =
    project (side p) (WithLp.toLp 2
      (OAI.HardSphere.Bridge.leg p.t.val (fun j => x j) (fun j => u j)
          (OAI.HardSphere.Bridge.pinned b.1) (OAI.HardSphere.Bridge.leftTime a) +
        OAI.HardSphere.Bridge.leg p.t.val (fun j => z j) (fun j => u j)
          (OAI.HardSphere.Bridge.pinned b.2)
          (OAI.HardSphere.Wiener.reverseTime (OAI.HardSphere.Bridge.rightTime a)) -
        (fun j => u j)))
  rw [hm, hp, OAI.HardSphere.Bridge.leg_reverse, OAI.HardSphere.Bridge.leg_reverse,
    hzero, OAI.HardSphere.Bridge.pinned_leg_one]
  rfl

theorem trialLaw_probability (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (i : Row p) (u : R3) : IsProbabilityMeasure (trialLawV2 p s v i u) := by
  rw [trialLaw_donor]
  infer_instance

end SFLean.Full.W.F2LTO010
