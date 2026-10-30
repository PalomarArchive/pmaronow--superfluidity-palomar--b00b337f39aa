module

public import SFLean.W.F2LTO005.HalfFactorization
public import SFLean.W.F2LTO005.LiftedGeometry
public import SFLean.W.PATH012.Splitting
public import SFLean.Full.Defs.Paths.OAIBridge

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO005
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem continuous_singleParticle :
    Continuous (fun x : ContainerPath 1 => containerParticlePath 1 x 0) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ContainerPath 1 × Time => z.1 z.2 0)
  fun_prop

def minusLegEvent (p : SlabParams) (E : Exposed p) (i : Row p) : Set (ContainerPath 1) :=
  {x | minusSuccess p E i (minusExtension p (containerParticlePath 1 x 0))}

def plusLegEvent (p : SlabParams) (E : Exposed p) (j : Row p) : Set (ContainerPath 1) :=
  {x | plusSuccess p E j (plusExtension p (containerParticlePath 1 x 0))}

theorem measurable_minusLegEvent (p : SlabParams) (E : Exposed p) (i : Row p) :
    MeasurableSet (minusLegEvent p E i) :=
  (measurable_minusSuccess p E i).preimage continuous_singleParticle.measurable

theorem measurable_plusLegEvent (p : SlabParams) (E : Exposed p) (j : Row p) :
    MeasurableSet (plusLegEvent p E j) :=
  (measurable_plusSuccess p E j).preimage continuous_singleParticle.measurable

theorem euclidean_permitted_split (hm : EuclideanKernelMeasurableStatement)
    (hsplit : EuclideanBridgeSplitStatement) (hd : HalfDependenceStatement)
    (p : SlabParams) (hs : standing p) (E : Exposed p) (i j : Row p) (X Z : Start 1) :
    euclideanBridge 1 (slabDuration p) X Z
      {x | particlePath 1 (side p) (projectedPath 1 (side p) x) 0 ∈ permitted p E i j} =
      ∫⁻ Y, euclideanBridge 1 p.t X Y (minusLegEvent p E i) *
        euclideanBridge 1 p.t Y Z (plusLegEvent p E j) ∂configurationLebesgue 1 := by
  let A := minusLegEvent p E i
  let B := plusLegEvent p E j
  let S : Set (Start 1 × (ContainerPath 1 × ContainerPath 1)) := univ ×ˢ (A ×ˢ B)
  have hS : MeasurableSet S := MeasurableSet.univ.prod
    ((measurable_minusLegEvent p E i).prod (measurable_plusLegEvent p E j))
  have hpre : splitEuclidean 1 p.t p.t ⁻¹' S =
      {x | particlePath 1 (side p) (projectedPath 1 (side p) x) 0 ∈ permitted p E i j} := by
    ext x
    simpa only [S, A, B, minusLegEvent, plusLegEvent, mem_preimage, mem_prod,
      mem_univ, true_and, mem_ofPred_eq] using (permitted_split_iff hd p hs E i j x).symm
  have hleft : Measurable (fun Y => euclideanBridge 1 p.t X Y) :=
    (hm 1 p.t).of_uncurry_left
  have hright : Measurable (fun Y => euclideanBridge 1 p.t Y Z) :=
    (hm 1 p.t).of_uncurry_right
  let : ∀ Y, IsFiniteMeasure (euclideanBridge 1 p.t X Y) :=
    fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite 1 p.t X Y
  let : ∀ Y, IsFiniteMeasure (euclideanBridge 1 p.t Y Z) :=
    fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite 1 p.t Y Z
  have hprod := SFLean.Full.W.PATH012.measurable_family_prod hleft hright
    (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite 1 p.t X Y)
    (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite 1 p.t Y Z)
  have hatt := SFLean.Full.W.PATH012.measurable_family_attach hprod (fun _ => inferInstance)
  have he := congrArg (fun μ : Measure (Start 1 × (ContainerPath 1 × ContainerPath 1)) => μ S)
    (hsplit 1 p.t p.t X Z)
  have ht : addDuration p.t p.t = slabDuration p := by
    apply Subtype.ext
    change p.t.val + p.t.val = 2*p.t.val
    ring
  rw [ht, Measure.map_apply (SFLean.Full.W.PATH012.continuous_splitEuclidean 1 p.t p.t).measurable hS,
    hpre, Measure.bind_apply hS hatt.aemeasurable] at he
  rw [he]
  apply lintegral_congr
  intro Y
  rw [Measure.map_apply measurable_prodMk_left hS]
  simp only [S, mk_preimage_prod_right_eq_if, mem_univ, ite_true, Measure.prod_prod, A, B]

theorem minusLeg_mass (p : SlabParams) (E : Exposed p) (i : Row p) (x y : R3) :
    euclideanBridge 1 p.t (fun _ => x) (fun _ => y) (minusLegEvent p E i) =
      ENNReal.ofReal (heatDensity p.t (y-x)) *
        normalizedHalfBridge p x y {b | minusSuccess p E i (minusExtension p b)} := by
  rw [normalizedHalfBridge, Measure.map_apply continuous_singleParticle.measurable
    (measurable_minusSuccess p E i)]
  simp only [euclideanBridge, endpointWeight, Fin.prod_univ_succ, Fin.prod_univ_zero,
    mul_one, Measure.smul_apply, smul_eq_mul]
  rfl

theorem plusLeg_mass (p : SlabParams) (E : Exposed p) (j : Row p) (x y : R3) :
    euclideanBridge 1 p.t (fun _ => x) (fun _ => y) (plusLegEvent p E j) =
      ENNReal.ofReal (heatDensity p.t (y-x)) *
        normalizedHalfBridge p x y {b | plusSuccess p E j (plusExtension p b)} := by
  rw [normalizedHalfBridge, Measure.map_apply continuous_singleParticle.measurable
    (measurable_plusSuccess p E j)]
  simp only [euclideanBridge, endpointWeight, Fin.prod_univ_succ, Fin.prod_univ_zero,
    mul_one, Measure.smul_apply, smul_eq_mul]
  rfl

theorem normalizedHalfBridge_endpoints (p : SlabParams) (x y : R3) :
    ∀ᵐ b ∂normalizedHalfBridge p x y, b zeroTime = x ∧ b oneTime = y := by
  have he := OAIBridge.euclidean_endpoint 1 p.t (fun _ => x) (fun _ => y)
  have hset : MeasurableSet {b : C(Time, R3) | b zeroTime = x ∧ b oneTime = y} :=
    (measurableSet_eq_fun (ContinuousMap.measurable_eval zeroTime) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval oneTime) measurable_const)
  apply (ae_map_iff continuous_singleParticle.measurable.aemeasurable hset).2
  filter_upwards [he.2] with b hb
  exact ⟨congrFun hb.1 0, congrFun hb.2 0⟩

theorem minusSuccess_endpoint_distance (p : SlabParams) (E : Exposed p) (i : Row p)
    (b : C(Time, R3)) (h : minusSuccess p E i (minusExtension p b)) :
    ‖b oneTime-b zeroTime‖ ≤ 20 := by
  let s : Time := ⟨1/2, by norm_num, by norm_num⟩
  have ht := h.1.2.1 s (by norm_num [s])
  change ‖lift p (projectCurve p (b.comp ⟨minusTime, by unfold minusTime; fun_prop⟩)) s -
    lift p (projectCurve p (b.comp ⟨minusTime, by unfold minusTime; fun_prop⟩)) zeroTime‖ ≤ 20 at ht
  rw [lift_projectCurve_sub] at ht
  have hm : minusTime s = oneTime := by ext; norm_num [minusTime, s, oneTime]
  have hz : minusTime zeroTime = zeroTime := by ext; norm_num [minusTime, zeroTime]
  change ‖b (minusTime s)-b (minusTime zeroTime)‖ ≤ 20 at ht
  rwa [hm, hz] at ht

theorem plusSuccess_endpoint_distance (p : SlabParams) (E : Exposed p) (j : Row p)
    (b : C(Time, R3)) (h : plusSuccess p E j (plusExtension p b)) :
    ‖b oneTime-b zeroTime‖ ≤ 20 := by
  let s : Time := ⟨1/2, by norm_num, by norm_num⟩
  have ht := h.1.2.1 s (by norm_num [s])
  change ‖lift p (projectCurve p (b.comp ⟨plusTime, by unfold plusTime; fun_prop⟩)) s -
    lift p (projectCurve p (b.comp ⟨plusTime, by unfold plusTime; fun_prop⟩)) oneTime‖ ≤ 20 at ht
  rw [lift_projectCurve_sub] at ht
  have hm : plusTime s = zeroTime := by ext; norm_num [plusTime, s, zeroTime]
  have ho : plusTime oneTime = oneTime := by ext; norm_num [plusTime, oneTime]
  change ‖b (plusTime s)-b (plusTime oneTime)‖ ≤ 20 at ht
  rwa [hm, ho, norm_sub_rev] at ht

theorem halfSuccess_mass_eq_zero_of_far (p : SlabParams) (E : Exposed p)
    (i j : Row p) (x y : R3) (hfar : ¬ ‖y-x‖ ≤ 20) :
    normalizedHalfBridge p x y {b | minusSuccess p E i (minusExtension p b)} = 0 ∧
    normalizedHalfBridge p x y {b | plusSuccess p E j (plusExtension p b)} = 0 := by
  constructor
  · have h : ∀ᵐ b ∂normalizedHalfBridge p x y, ¬ minusSuccess p E i (minusExtension p b) := by
      filter_upwards [normalizedHalfBridge_endpoints p x y] with b hb hs
      apply hfar
      simpa only [hb.1, hb.2] using minusSuccess_endpoint_distance p E i b hs
    simpa only [not_not] using ae_iff.mp h
  · have h : ∀ᵐ b ∂normalizedHalfBridge p x y, ¬ plusSuccess p E j (plusExtension p b) := by
      filter_upwards [normalizedHalfBridge_endpoints p x y] with b hb hs
      apply hfar
      simpa only [hb.1, hb.2] using plusSuccess_endpoint_distance p E j b hs
    simpa only [not_not] using ae_iff.mp h

theorem minusLeg_mass_v2 (p : SlabParams) (E : Exposed p) (i : Row p) (u : R3) :
    euclideanBridge 1 p.t
        (fun _ => nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i))
        (fun _ => u) (minusLegEvent p E i) =
      ENNReal.ofReal (heatDensity p.t
        (u-nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i))) * pMinusV2 p E i u :=
  minusLeg_mass p E i _ u

theorem plusLeg_mass_v2 (p : SlabParams) (E : Exposed p) (j : Row p) (u : R3) :
    euclideanBridge 1 p.t (fun _ => u) (fun _ => nearestLift p u (E.1.2 j))
        (plusLegEvent p E j) =
      ENNReal.ofReal (heatDensity p.t (nearestLift p u (E.1.2 j)-u)) * pPlusV2 p E j u := by
  rw [plusLeg_mass]
  unfold pPlusV2
  split_ifs with h
  · rfl
  · rw [(halfSuccess_mass_eq_zero_of_far p E j j u _ h).2, mul_zero]

end SFLean.Full.W.F2LTO005
