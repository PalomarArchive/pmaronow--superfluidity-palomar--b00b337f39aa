module

public import SFLean.Full.Cycles.Easy

@[expose] public section

/-! Proved assembly from closed leaves. No leaf is hidden in a data record. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Cycles
open SFLean.Full.Defs.Paths

theorem assemble_deletion
    (hreg : PartitionRegularityStatement) (hc : JoinContinuityStatement)
    (hd : DomainMeasurableStatement) (hj : EuclideanKernelMeasurableStatement)
    (he : RawCycleExpansionStatement) (ho : OrbitEnumerationStatement)
    (hr : RootPartitionStatement) (hlabels : CycleSplitLabelsStatement)
    (hstart : StartProductSplitStatement) (hbridge : EuclideanProductSplitStatement)
    (hprod : TorusPermutationProductStatement) (hsplit : EuclideanBridgeSplitStatement)
    (hrep : BridgeRepresentativeStatement) (hcat : CyclicBridgeConcatenationStatement)
    (hcycleprod : CycleProductLawStatement) (hdelete : MarkedDeletionStatement)
    (hcode : SupportedCycleCodeStatement) (hsupport : MarkedSupportEquivalenceStatement)
    (hmarkedcode : MarkedCycleCodingStatement) (hweight : MarkedWeightSumStatement)
    (hcomplement : ComplementPartitionStatement) (hbound : RawDeletionBoundStatement) :
    CycleDeletionStatement := by
  intro N L a β hstd
  refine ⟨(hreg N L a β hstd).1, (hreg N L a β hstd).2, ?_⟩
  intro F hF
  have hm := hdelete ho hlabels hstart hbridge hprod hj hsplit hrep hc hcat hcycleprod
    hd delete_survival N L a β
  have hb := hbound hcode hsupport ho hr hmarkedcode hweight factorial_coefficient
    hcomplement hd hj N L a β F (fun π i _ => hm π i (F _) (hF _))
  rw [normalized_cycle_integral, he hc hd hj N L a β F hF]
  calc
    _ ≤ (partition N L a β)⁻¹ *
        ∑ m ∈ Finset.Icc 1 N, ((m : ℝ≥0∞)⁻¹ * partition (N - m) L a β) *
          ∫⁻ γ, F m γ ∂(if hm : 0 < m then loopBridge L (multipleDuration m hm β) else 0) :=
      mul_le_mul' le_rfl hb
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hm0 : (m : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : m ≠ 0)
      simp only [div_eq_mul_inv]
      rw [ENNReal.mul_inv (Or.inl hm0) (Or.inl (by simp))]
      ac_rfl

theorem assemble_sectors (hj : EuclideanKernelMeasurableStatement)
    (he : EuclideanEndpointStatement) (hl : LiftExistsStatement)
    (hu : LiftDisplacementUniqueStatement) (hd : LiftDisplacementMeasurableStatement)
    (hsum : LoopSectorSumStatement) (hsupport : LoopSectorSupportStatement)
    (hstart : StartMassStatement) (hfiber : LoopSectorFiberMassStatement)
    (hmass : LoopSectorMassStatement) : LoopSectorsStatement := by
  classical
  intro L t
  have hw := integer_loop_measurable hd L
  refine ⟨hw, ?_⟩
  intro k
  have hevent := measurableSet_eq_fun hw (measurable_const (a := k))
  have hterm (j : Z3) : loopSector L t j {γ | integerLoopWinding L γ = k} =
      if j = k then ENNReal.ofReal (L.val ^ 3 * heatDensity t (L.val • integerVector k)) else 0 := by
    have ha : ∀ᵐ γ ∂loopSector L t j, integerLoopWinding L γ = j := by
      filter_upwards [hsupport he hl hu L t j] with γ hγ
      exact (congrArg integerPart hγ).trans (integerPart_integerVector j)
    by_cases hjk : j = k
    · subst j
      have hs : {γ | integerLoopWinding L γ = k} =ᵐ[loopSector L t k] univ := by
        filter_upwards [ha] with γ hγ
        simp [hγ]
      rw [measure_congr hs, hmass hstart hfiber he hj L t k, if_pos rfl]
    · have hs : {γ | integerLoopWinding L γ = k} =ᵐ[loopSector L t j] ∅ := by
        filter_upwards [ha] with γ hγ
        simp [hγ, hjk]
      rw [measure_congr hs, measure_empty, if_neg hjk]
  rw [hsum hj L t, Measure.sum_apply _ hevent]
  simp_rw [hterm]
  simp

theorem assemble_cycle_winding (ho : OrbitEnumerationStatement) (hr : RootPartitionStatement)
    (hcend : CycleEndpointsStatement) (hc : JoinContinuityStatement)
    (hjoin : JoinDisplacementStatement) (hl : LiftExistsStatement)
    (hu : LiftDisplacementUniqueStatement) (hend : EuclideanEndpointStatement)
    (hbose : BoseEndpointsStatement) (hsum : CycleDisplacementStatement)
    (hjoinend : JoinEndpointsStatement) (hloopint : ClosedLoopIntegerStatement)
    (hcyclesint : CycleIntegerStatement) : CycleWindingStatement := by
  intro N L a β _hstd
  filter_upwards [hbose hend N L a β] with s hs
  have hi := hcyclesint ho hcend hc hjoinend hloopint hl N L s hs
  have hw := hsum ho hr hcend hc hjoin hl hu N L s hs
  let K := ((cycles N L s).map (fun c => integerLoopWinding L c.2)).sum
  have hv : winding N L s = integerVector K := by
    rw [hw, integerVector_sum, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl (fun c hc => hi c hc)
  have hk : integerWinding N L s = K := by
    exact (congrArg integerPart hv).trans (integerPart_integerVector K)
  exact ⟨hi, hv.trans (congrArg integerVector hk.symm), hk⟩

theorem assemble_package (hdelete : CycleDeletionStatement) (hsector : LoopSectorsStatement)
    (hwinding : CycleWindingStatement) (hc : JoinContinuityStatement)
    (hd : LiftDisplacementMeasurableStatement) : CyclePackageStatement :=
  ⟨hdelete, hsector, hwinding, count_measurable hc hd⟩

end SFLean.Full.Cycles
