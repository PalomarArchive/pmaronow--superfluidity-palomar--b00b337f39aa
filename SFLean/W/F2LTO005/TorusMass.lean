module

public import SFLean.W.F2LTO005.EuclideanMass
public import SFLean.W.F2LTO005.LocalLifts
public import SFLean.W.PATH008.KernelMeasurable

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.F2LTO005
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem continuous_projectedParticle (p : SlabParams) :
    Continuous (fun x : ContainerPath 1 =>
      particlePath 1 (side p) (projectedPath 1 (side p) x) 0) :=
  (continuous_projectCurve p).comp continuous_singleParticle

theorem continuous_torusParticle (p : SlabParams) :
    Continuous (fun x : ConfigurationPath 1 (side p) => particlePath 1 (side p) x 0) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ConfigurationPath 1 (side p) × Time => z.1 z.2 0)
  fun_prop

theorem measurable_permitted (hd : HalfDependenceStatement) (p : SlabParams)
    (hs : standing p) (E : Exposed p) (i j : Row p) : MeasurableSet (permitted p E i j) := by
  let : Fact (0 < (side p).val) := ⟨(side p).property⟩
  let q (x : ContainerPath 1) := particlePath 1 (side p) (projectedPath 1 (side p) x) 0
  have hq : Measurable q := (continuous_projectedParticle p).measurable
  have hsurj : Function.Surjective q := by
    intro ω
    obtain ⟨b,hb⟩ := lift_exists (side p) ω
    refine ⟨⟨fun s _ => b s, by fun_prop⟩, ?_⟩
    ext s c
    exact hb s c
  apply measurableSet_setOfPred.mpr
  apply (hq.measurable_comp_iff_of_surjective hsurj).mp
  apply measurableSet_setOfPred.mp
  have hsplit := (SFLean.Full.W.PATH012.continuous_splitEuclidean 1 p.t p.t).measurable
  have hm := (measurable_minusLegEvent p E i).preimage
    (measurable_fst.comp (measurable_snd.comp hsplit))
  have hp := (measurable_plusLegEvent p E j).preimage
    (measurable_snd.comp (measurable_snd.comp hsplit))
  convert hm.inter hp using 1
  ext x
  exact permitted_split_iff hd p hs E i j x

theorem rowKernel_lift_sum (hd : HalfDependenceStatement) (p : SlabParams)
    (hs : standing p) (E : Exposed p) (i j : Row p) :
    rowKernel p E i j univ =
      ∑' k : Sector 1, euclideanBridge 1 (slabDuration p)
        (fun _ => nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i))
        (liftedEndpoint 1 (side p) (fun _ => representative p.N (side p) E.1.2 j) k)
        {x | particlePath 1 (side p) (projectedPath 1 (side p) x) 0 ∈ permitted p E i j} := by
  have hP := measurable_permitted hd p hs E i j
  have hpart := (continuous_torusParticle p).measurable
  have hproj := (SFLean.Full.W.PATH012.continuous_projectedPath 1 (side p)).measurable
  have hstart : projectConfiguration 1 (side p)
      (fun _ => representative p.N (side p) E.1.1 i) = projectConfiguration 1 (side p)
      (fun _ => nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i)) := by
    let : Fact (0 < (side p).val) := ⟨(side p).property⟩
    funext n c
    exact AddCircle.coe_equivIco.trans (congrFun (project_nearestLift p _ _) c).symm
  have hr := SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds 1 (side p)
    (slabDuration p) _ _ _ (fun _ => representative p.N (side p) E.1.2 j) hstart rfl
  rw [rowKernel, Measure.restrict_apply MeasurableSet.univ, univ_inter, singleBridge,
    Measure.map_apply hpart hP, hr]
  unfold torusBridge
  rw [Measure.sum_apply _ (hP.preimage hpart)]
  apply tsum_congr
  intro k
  rw [Measure.map_apply hproj (hP.preimage hpart)]
  rfl

theorem rowKernel_midpoint_unrestricted (hsplit : EuclideanBridgeSplitStatement)
    (hd : HalfDependenceStatement) (p : SlabParams) (hs : standing p)
    (E : Exposed p) (i j : Row p) :
    rowKernel p E i j univ = ∫⁻ u,
      euclideanBridge 1 p.t
        (fun _ => nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i))
        (fun _ => u) (minusLegEvent p E i) *
      euclideanBridge 1 p.t (fun _ => u) (fun _ => nearestLift p u (E.1.2 j))
        (plusLegEvent p E j) ∂euclideanLebesgue := by
  let X : Start 1 := fun _ => nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i)
  let Z : Start 1 := fun _ => representative p.N (side p) E.1.2 j
  have hk := SFLean.Full.W.PATH008.EuclideanKernelMeasurableStatement_holds
  have hm : Measurable (fun Y : Start 1 => euclideanBridge 1 p.t X Y (minusLegEvent p E i)) :=
    (Measure.measurable_coe (measurable_minusLegEvent p E i)).comp (hk 1 p.t).of_uncurry_left
  have hp (k : Sector 1) : Measurable (fun Y : Start 1 =>
      euclideanBridge 1 p.t Y (liftedEndpoint 1 (side p) Z k) (plusLegEvent p E j)) :=
    (Measure.measurable_coe (measurable_plusLegEvent p E j)).comp (hk 1 p.t).of_uncurry_right
  rw [rowKernel_lift_sum hd p hs E i j]
  simp_rw [euclidean_permitted_split hk hsplit hd p hs E i j]
  have hswap := lintegral_tsum (μ := configurationLebesgue 1)
    (fun k => (hm.mul (hp k)).aemeasurable)
  dsimp only [Pi.mul_apply, X, Z] at hswap
  rw [← hswap]
  have hcollapse (Y : Start 1) :
      (∑' k : Sector 1, euclideanBridge 1 p.t X Y (minusLegEvent p E i) *
        euclideanBridge 1 p.t Y (liftedEndpoint 1 (side p) Z k) (plusLegEvent p E j)) =
      euclideanBridge 1 p.t X (fun _ => Y 0) (minusLegEvent p E i) *
        euclideanBridge 1 p.t (fun _ => Y 0) (fun _ => nearestLift p (Y 0) (E.1.2 j))
          (plusLegEvent p E j) := by
    have hY : Y = fun _ => Y 0 := by
      funext n
      exact congrArg Y (Subsingleton.elim n 0)
    have hZ (k : Sector 1) : liftedEndpoint 1 (side p) Z k =
        fun _ => liftedEndpoint 1 (side p) Z k 0 := by
      funext n
      exact congrArg (liftedEndpoint 1 (side p) Z k) (Subsingleton.elim n 0)
    have hlegs (k : Sector 1) :
        euclideanBridge 1 p.t Y (liftedEndpoint 1 (side p) Z k) (plusLegEvent p E j) =
        euclideanBridge 1 p.t (fun _ => Y 0)
          (fun _ => liftedEndpoint 1 (side p) Z k 0) (plusLegEvent p E j) :=
      congrArg₂ (fun U V => euclideanBridge 1 p.t U V (plusLegEvent p E j)) hY (hZ k)
    have hfirst : euclideanBridge 1 p.t X Y (minusLegEvent p E i) =
        euclideanBridge 1 p.t X (fun _ => Y 0) (minusLegEvent p E i) :=
      congrArg (fun U => euclideanBridge 1 p.t X U (minusLegEvent p E i)) hY
    simp_rw [hlegs]
    rw [ENNReal.tsum_mul_left, hfirst]
    congr 1
    have hproj : project (side p) (Z 0) = E.1.2 j := by
      let : Fact (0 < (side p).val) := ⟨(side p).property⟩
      funext c
      exact AddCircle.coe_equivIco
    rw [← hproj]
    apply tsum_nearest_lift p hs Z (Y 0)
      (fun z => euclideanBridge 1 p.t (fun _ => Y 0) (fun _ => z) (plusLegEvent p E j))
    intro z hz
    rw [plusLeg_mass, (halfSuccess_mass_eq_zero_of_far p E i j (Y 0) z hz).2, mul_zero]
  dsimp only [X, Z] at hcollapse
  simp_rw [hcollapse]
  have hmp := measurePreserving_funUnique euclideanLebesgue (Fin 1)
  exact hmp.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) R3).measurableEmbedding
    (fun u => euclideanBridge 1 p.t X (fun _ => u) (minusLegEvent p E i) *
      euclideanBridge 1 p.t (fun _ => u) (fun _ => nearestLift p u (E.1.2 j))
        (plusLegEvent p E j))

theorem MidpointFactorizationStatementV2_holds :
    SFLean.Full.Fix2.LTOR.MidpointFactorizationStatementV2 := by
  intro hsplit hd _hc p hs E he i hi l _hl
  let c := cellCenter p (anchor p E i)
  let x := nearestLift p c (E.1.1 i)
  let f (u : R3) :=
    euclideanBridge 1 p.t (fun _ => x) (fun _ => u) (minusLegEvent p E i) *
      euclideanBridge 1 p.t (fun _ => u) (fun _ => nearestLift p u (E.1.2 l))
        (plusLegEvent p E l)
  have hx : ‖x-c‖ ≤ 1 := nearestLift_cell_bound p hs _ _ (he.2.2 i hi)
  have hsupport : Function.support f ⊆ Metric.closedBall c 400 := by
    intro u hu
    by_contra hnot
    have hfar : ¬ ‖u-x‖ ≤ 20 := by
      intro hnear
      apply hnot
      apply Metric.mem_closedBall.mpr
      rw [dist_eq_norm]
      have ht := norm_add_le (u-x) (x-c)
      rw [sub_add_sub_cancel] at ht
      linarith
    have hzero : euclideanBridge 1 p.t (fun _ => x) (fun _ => u)
        (minusLegEvent p E i) = 0 := by
      rw [minusLeg_mass, (halfSuccess_mass_eq_zero_of_far p E i l x u hfar).1, mul_zero]
    exact hu (by dsimp [f]; rw [hzero, zero_mul])
  calc
    rowKernel p E i l univ = ∫⁻ u, f u ∂euclideanLebesgue :=
      rowKernel_midpoint_unrestricted hsplit hd p hs E i l
    _ = ∫⁻ u in Metric.closedBall c 400, f u ∂euclideanLebesgue :=
      (setLIntegral_eq_of_support_subset hsupport).symm
    _ = midpointMassV2 p E i l := by
      unfold midpointMassV2
      apply lintegral_congr
      intro u
      dsimp only [f, x, c]
      rw [minusLeg_mass_v2, plusLeg_mass_v2]
      ring

end SFLean.Full.W.F2LTO005
