module

public import SFLean.Full.NCRI.ScaledNodes
public import SFLean.Proofs.Skeleton.AreaScale
public import SFLean.Proofs.Skeleton.AreaMargin

@[expose] public section

/-! Proved exact-row to completed-slab gain assembly, P:4260–4320. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

theorem lowerRowMass_pos {t : ℝ} (ht : 0 < t) : 0 < lowerRowMass t := by
  unfold lowerRowMass
  positivity

theorem conditionalAreaConstant_nonneg (δ : Duration) {z : ℝ} (hz : 0 < z) :
    0 ≤ conditionalAreaConstant δ.val z := by
  have hδ : 0 < δ.val := δ.property
  unfold conditionalAreaConstant bridgeMoment
  positivity

theorem marked_chi (hSurgery : GenericSurgeryStatement) {N : ℕ} (W : MarkedSlab N)
    (H : ℕ) (D Csharp : ℝ) (hInput : markedInput W H D Csharp) :
    SFLean.SkeletonB.SurgeryPart1Holds W.model W.routes H W.epsilon W.reconstruction ∧
    SFLean.SkeletonB.SurgeryPart2Holds W.model W.routes W.p ∧
    SFLean.SkeletonB.SurgeryPart3Holds W.model :=
  hSurgery W.model W.routes H W.p W.px W.lambda W.epsilon W.reconstruction hInput.1 hInput.2.1

theorem completed_slab_gain (hSurgery : GenericSurgeryStatement)
    (hIdentity : MarkedGainIdentityStatement) (hPoint : MovePointwiseStatement)
    (hConditional : ConditionalAreaStatement) (hMixture : ConditionalMixtureStatement)
    {N : ℕ} (W : MarkedSlab N) (Ω : Set R3) (L : Length) (r : ℝ)
    (T : Temperature) (δ : Duration) (H : ℕ) (D Csharp : ℝ)
    (hPhysical : markedPhysical W Ω L r T δ) (hInput : markedInput W H D Csharp)
    (hRoutes : markedRouteBounds W H)
    (hSource : rowRegular W.sourceRows false δ (lowerRowMass (δ.val/2)))
    (hTarget : rowRegular W.targetRows true δ (lowerRowMass (δ.val/2)))
    (hSourceId : rowIdentity W.moves W.sourceRows false)
    (hTargetId : rowIdentity W.moves W.targetRows true)
    (hH : 128 ≤ H)
    (hmargin : 62000*areaError δ.val (lowerRowMass (δ.val/2)) ≤ ((H/64 : ℕ) : ℝ)) :
    gainConstant*(H : ℝ)^2 ≤ markedGain W := by
  have hz := lowerRowMass_pos (div_pos δ.property (by norm_num : (0 : ℝ) < 2))
  have hCB := conditionalAreaConstant_nonneg δ hz
  have hS := row_budget hConditional hMixture W.moves W.sourceRows false δ _ hz hSource hSourceId hCB
  have hT := row_budget hConditional hMixture W.moves W.targetRows true δ _ hz hTarget hTargetId hCB
  change Integrable sourceAreaCost W.moves ∧
    (∫ r, sourceAreaCost r ∂W.moves) ≤ _ at hS
  change Integrable targetAreaCost W.moves ∧
    (∫ r, targetAreaCost r ∂W.moves) ≤ _ at hT
  obtain ⟨hChi, hAcc, hPreserve⟩ := marked_chi hSurgery W H D Csharp hInput
  obtain ⟨hInc, hGain⟩ := hIdentity N W Ω L r T δ H D Csharp hPhysical hInput hChi
  have hMeasureEq := hPhysical.2.2.2.2.2.2.2.1
  have hMassLe := hPhysical.2.2.2.2.2.2.2.2.1
  have hValid := hPhysical.2.2.2.2.2.2.2.2.2.1
  have hAr := hPhysical.2.2.2.2.2.2.2.2.2.2.1
  have hLen := hPhysical.2.2.2.2.2.2.2.2.2.2.2
  haveI : IsFiniteMeasure W.moves := ⟨lt_of_le_of_lt hMassLe (by simp)⟩
  have hAcc' := hAcc.2
  rw [← hMeasureEq] at hAcc'
  have hMtop : W.moves univ ≠ ⊤ := (lt_of_le_of_lt hMassLe (by simp)).ne
  have hreal := ENNReal.toReal_mono hMtop hAcc'
  have hnonneg : 0 ≤ 1-W.routes.Cacc*W.p := by linarith [hInput.2.2.1]
  rw [ENNReal.toReal_ofReal hnonneg] at hreal
  have hhalf : (1/2 : ℝ) ≤ (W.moves univ).toReal := by linarith [hInput.2.2.1]
  have hg := move_gain hPoint N W.moves (conditionalAreaConstant δ.val (lowerRowMass (δ.val/2)))
    hValid hInc hAr hLen hS.1 hT.1 hS.2 hT.2
  have hCerr : 0 ≤ areaError δ.val (lowerRowMass (δ.val/2)) := by
    unfold areaError
    linarith
  have hm := SFLean.Skeleton.area_margin hCerr hmargin
  have hpoint : ∀ᵐ m ∂W.moves,
      ((H/64 : ℕ) : ℝ)^2/500 ≤ routeArea m-
        areaError δ.val (lowerRowMass (δ.val/2))*lengthReal m := by
    filter_upwards [hRoutes] with m hr
    have hh := mul_le_mul_of_nonneg_left hr.2 hCerr
    linarith
  have hInt : Integrable (fun m : Move N => routeArea m-
      areaError δ.val (lowerRowMass (δ.val/2))*lengthReal m) W.moves :=
    hAr.sub (hLen.const_mul _)
  have hmIntegral := integral_mono_ae (integrable_const (((H/64 : ℕ) : ℝ)^2/500)) hInt hpoint
  simp only [integral_const, smul_eq_mul] at hmIntegral
  change (W.moves univ).toReal * (((H/64 : ℕ) : ℝ)^2/500) ≤ _ at hmIntegral
  have hsmall : ((H/64 : ℕ) : ℝ)^2/1000 ≤ markedGain W := by
    rw [hGain]
    have hh := mul_le_mul_of_nonneg_right hhalf (by positivity : 0 ≤ ((H/64 : ℕ) : ℝ)^2/500)
    change (∫ m, routeArea m-areaError δ.val (lowerRowMass (δ.val/2))*lengthReal m ∂W.moves) ≤ _ at hg
    nlinarith
  have hn := (SFLean.Skeleton.nH_bound hH).1
  have hns : ((H : ℝ)/128)^2 ≤ ((H/64 : ℕ) : ℝ)^2 := by
    exact pow_le_pow_left₀ (by positivity) hn 2
  have hcg : gainConstant*(H : ℝ)^2 = ((H : ℝ)/128)^2/1000 := by
    norm_num [gainConstant]
    <;> ring
  rw [hcg]
  nlinarith

end SFLean.Full.NCRI
