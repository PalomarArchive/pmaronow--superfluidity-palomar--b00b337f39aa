module

public import SFLean.Full.Contrib.CRM.Frames
public import SFLean.Full.Contrib.CRM.OpenDomain

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Contrib.CRM
open SFLean.Full.Thermal.Energy

theorem removal_of_leaves
    (hstart : ConfigurationLawStatement)
    (hbasis : WeakBasisStatement)
    (hheat : HeatComparisonStatement)
    (hbounds : NativeKernelBoundsStatement)
    (hflat : FlatLawStatement)
    (hjet : EuclideanJetTransportStatement)
    (hbridge : BridgeKernelTransportStatement)
    (htransport : LabelledFKTransportStatement)
    (hsplit : NativePartitionSplitStatement)
    (hsymmetric : SymmetricTraceStatement)
    (hdistBasis : DistinguishedBasisStatement)
    (hdistMinmax : DistinguishedMinmaxStatement)
    (hdistExpansion : DistinguishedExpansionStatement)
    (hdistTrace : DistinguishedTraceStatement)
    (hsubsum : PermutationSubsumStatement)
    (hfield : FieldWeightComparisonStatement)
    (hmass : CutoffMassStatement)
    (hgradient : NormalizationGradientStatement)
    (hdomain : InsertionDomainStatement)
    (hinsertion : NormalizedInsertionStatement)
    (hnonzero : NonzeroSectorsStatement)
    (horbital : BulkOrbitalStatement)
    (hlow : ContainerModesStatement)
    (hmaps : PlaneWaveMapsStatement)
    (hbound : CubeFrameBoundStatement)
    (henergy : FrameEnergyStatement)
    (hframeTrace : FrameTraceStatement) : SFLean.Full.Contrib.SUPC.RemovalStatement := by
  intro hfk s hs
  have haction := labelledFK_of_leaves hflat hjet hbridge hbounds htransport
  obtain ⟨C0, hC0, hm⟩ := hmass
  obtain ⟨C, hC0C, hg⟩ := normalization_gradient hgradient C0 hC0 hm
  have hC : 1 ≤ C := hC0.trans hC0C
  have hi := normalized_insertion hinsertion hdomain C hC (mass_mono hC0C hm) hg
  obtain ⟨Cf, hf, hframes⟩ := fourier_frames hlow hmaps
    (containerFrameBound_of_shared hbound) henergy C hC hi
  obtain ⟨D0, hD0, hfloor⟩ := numerical_floor s hs C Cf hC hf
  refine ⟨5*C+5/4, D0, by linarith, hD0, ?_⟩
  intro q hq
  have hp := SFLean.Full.W.CRM.parameters_valid s hs D0 q hq
  have ha := SFLean.Full.W.CRM.alpha_one s hs D0 q hq
  obtain ⟨hsmall, hpay⟩ := hfloor q hq
  have horb := shape_orbital horbital q hq.1
  have hn := hnonzero _ hp ha C hC (hi _ hp.1) hsmall horb
  have hb := minmax_basis hbasis _ hp
  have hh := heat_summability hbasis hheat _ hp
  have hfull := hsymmetric haction hbounds hstart hfk q hp hb hh
  have hnative := hsplit hbounds hstart q hp
  have hid (j : ℕ) (hj : j ≤ 2*q.N) :
      partition (energyParameters q) j (fun _ => 0) =
        SFLean.Full.Thermal.Slab.partitionAt (SUPC.native q).geometry j
          (SFLean.Full.Thermal.Slab.radius (SUPC.native q))
          (SFLean.Full.Thermal.Slab.beta (SUPC.native q)) := by
    rw [SFLean.Full.W.CRM.native_radius q hq.1]
    exact (hfull j (hn j hj)).trans (hnative j).symm
  have hz (j : ℕ) (hj : j ≤ 2*q.N) :
      partitionValid (energyParameters q) j (fun _ => 0) :=
    hh j (hn j hj) (fun _ => 0) zeroField_bounded
  have hratio := ARM.zero_frame_ratio (energyParameters q) (5*C) Cf hp
    (hframes q hp ha hsmall horb) (by
      intro j hj hmax f Cframe hc hbnd he
      cases j with
      | zero => omega
      | succ n =>
        obtain ⟨E, v, hv⟩ := hdistBasis _ hp n (hn (n+1) hmax)
        exact hframeTrace _ hp hb hh n E v hv (hdistMinmax _ hp n E v hv)
          (hdistExpansion _ hp n E v hv)
          f (5*C) Cframe hc hbnd he)
    (by
      intro j hj hmax _f
      cases j with
      | zero => omega
      | succ n =>
        obtain ⟨E, v, hv⟩ := hdistBasis _ hp n (hn (n+1) hmax)
        change distinguishedPartition (energyParameters q) (n+1) (fun _ => 0) ≤ _
        rw [hdistTrace haction hbounds hstart hfk hdistMinmax q hp n E v hv,
          hfull (n+1) (hn (n+1) hmax)]
        exact hsubsum _ n)
  have hraw := ARM.zero_increment_of_ratio (energyParameters q) (5*C) Cf hp hf hz hratio
  have hinc (j : ℕ) (hj : 1 ≤ j) (hmax : j ≤ q.N) :
      freeEnergy (energyParameters q) j (fun _ => 0) -
        freeEnergy (energyParameters q) (j-1) (fun _ => 0) ≤ (5*C+5/4)*q.alpha := by
    have hr := hraw j hj (by change j ≤ 2*q.N; omega)
    have ht := hpay j hj (by change j ≤ 2*q.N; omega)
    change 1 ≤ (energyParameters q).alpha at ha
    change _ ≤ (5*C+5/4)*(energyParameters q).alpha
    nlinarith
  have hrem := ARM.partition_ratio_of_increments (energyParameters q) (5*C+5/4)
    q.T.property (fun j hj => hz j (by change j ≤ q.N at hj; omega)) hinc
  refine ⟨?_, ?_⟩
  · intro j hj W hW
    change j ≤ q.N at hj
    have hZ := hz j (by omega)
    have hpos : 0 < SFLean.Full.Thermal.Slab.partitionAt (SUPC.native q).geometry j
        (SFLean.Full.Thermal.Slab.radius (SUPC.native q))
        (SFLean.Full.Thermal.Slab.beta (SUPC.native q)) := by
      rw [← hid j (by omega)]
      exact pos_iff_ne_zero.mpr hZ.1
    have hfinite : SFLean.Full.Thermal.Slab.partitionAt (SUPC.native q).geometry j
        (SFLean.Full.Thermal.Slab.radius (SUPC.native q))
        (SFLean.Full.Thermal.Slab.beta (SUPC.native q)) < ⊤ := by
      rw [← hid j (by omega)]
      exact lt_top_iff_ne_top.mpr hZ.2
    obtain ⟨hlo, hhi⟩ := hfield (SUPC.native q) q.T.property j W hW
    exact ⟨hpos.trans_le hlo,
      hhi.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite)⟩
  · intro J hJ
    change J ≤ q.N at hJ
    have hr : partition (energyParameters q) J (fun _ => 0) /
        partition (energyParameters q) q.N (fun _ => 0) ≤
        ENNReal.ofReal (Real.exp (q.T.val⁻¹*(5*C+5/4)*q.alpha*((q.N-J : ℕ) : ℝ))) :=
      hrem J hJ
    rw [hid J (by omega), hid q.N (by omega)] at hr
    simpa only [SFLean.Full.Thermal.Slab.partition, SFLean.Full.Thermal.Slab.beta,
      SUPC.native, energyParameters, Nat.cast_sub hJ] using hr

end SFLean.Full.Contrib.CRM
