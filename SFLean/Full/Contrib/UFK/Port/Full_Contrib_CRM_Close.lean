module

public import SFLean.Full.Contrib.CRM.Close
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_Kernel
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CRM_OpenDomain
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_SUPC_Residuals

@[expose] public section

noncomputable section
namespace SFLean.Full.Contrib.UFK
open SFLean.Full.Contrib.CRM


open MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Thermal.Energy

theorem P_Contrib_CRM_removal_of_leaves
    (hstart : _root_.SFLean.Full.Contrib.CRM.ConfigurationLawStatement)
    (hbasis : _root_.SFLean.Full.Contrib.CRM.WeakBasisStatement)
    (hheat : _root_.SFLean.Full.Contrib.CRM.HeatComparisonStatement)
    (hbounds : _root_.SFLean.Full.Contrib.CRM.NativeKernelBoundsStatement)
    (hflat : _root_.SFLean.Full.Contrib.CRM.FlatLawStatement)
    (hjet : _root_.SFLean.Full.Contrib.CRM.EuclideanJetTransportStatement)
    (hbridge : _root_.SFLean.Full.Contrib.CRM.BridgeKernelTransportStatement)
    (htransport : SFLean.Full.Contrib.UFK.P_Contrib_CRM_LabelledFKTransportStatement)
    (hsplit : _root_.SFLean.Full.Contrib.CRM.NativePartitionSplitStatement)
    (hsymmetric : SFLean.Full.Contrib.UFK.P_Contrib_CRM_SymmetricTraceStatement)
    (hdistBasis : _root_.SFLean.Full.Contrib.CRM.DistinguishedBasisStatement)
    (hdistMinmax : _root_.SFLean.Full.Contrib.CRM.DistinguishedMinmaxStatement)
    (hdistExpansion : _root_.SFLean.Full.Contrib.CRM.DistinguishedExpansionStatement)
    (hdistTrace : SFLean.Full.Contrib.UFK.P_Contrib_CRM_DistinguishedTraceStatement)
    (hsubsum : _root_.SFLean.Full.Contrib.CRM.PermutationSubsumStatement)
    (hfield : _root_.SFLean.Full.Contrib.CRM.FieldWeightComparisonStatement)
    (hmass : _root_.SFLean.Full.Contrib.CRM.CutoffMassStatement)
    (hgradient : _root_.SFLean.Full.Contrib.CRM.NormalizationGradientStatement)
    (hdomain : _root_.SFLean.Full.Contrib.CRM.InsertionDomainStatement)
    (hinsertion : _root_.SFLean.Full.Contrib.CRM.NormalizedInsertionStatement)
    (hnonzero : _root_.SFLean.Full.Contrib.CRM.NonzeroSectorsStatement)
    (horbital : _root_.SFLean.Full.Contrib.CRM.BulkOrbitalStatement)
    (hlow : _root_.SFLean.Full.Contrib.CRM.ContainerModesStatement)
    (hmaps : _root_.SFLean.Full.Contrib.CRM.PlaneWaveMapsStatement)
    (hbound : _root_.SFLean.Full.Contrib.CRM.CubeFrameBoundStatement)
    (henergy : _root_.SFLean.Full.Contrib.CRM.FrameEnergyStatement)
    (hframeTrace : _root_.SFLean.Full.Contrib.CRM.FrameTraceStatement) : SFLean.Full.Contrib.UFK.P_Contrib_SUPC_RemovalStatement := by
  intro hfk s hs
  have haction := SFLean.Full.Contrib.UFK.P_Contrib_CRM_labelledFK_of_leaves hflat hjet hbridge hbounds htransport
  obtain ⟨C0, hC0, hm⟩ := hmass
  obtain ⟨C, hC0C, hg⟩ := _root_.SFLean.Full.Contrib.CRM.normalization_gradient hgradient C0 hC0 hm
  have hC : 1 ≤ C := hC0.trans hC0C
  have hi := _root_.SFLean.Full.Contrib.CRM.normalized_insertion hinsertion hdomain C hC (_root_.SFLean.Full.Contrib.CRM.mass_mono hC0C hm) hg
  obtain ⟨Cf, hf, hframes⟩ := _root_.SFLean.Full.Contrib.CRM.fourier_frames hlow hmaps
    (_root_.SFLean.Full.Contrib.CRM.containerFrameBound_of_shared hbound) henergy C hC hi
  obtain ⟨D0, hD0, hfloor⟩ := _root_.SFLean.Full.Contrib.CRM.numerical_floor s hs C Cf hC hf
  refine ⟨5*C+5/4, D0, by linarith, hD0, ?_⟩
  intro q hq
  have hp := _root_.SFLean.Full.W.CRM.parameters_valid s hs D0 q hq
  have ha := _root_.SFLean.Full.W.CRM.alpha_one s hs D0 q hq
  obtain ⟨hsmall, hpay⟩ := hfloor q hq
  have horb := _root_.SFLean.Full.Contrib.CRM.shape_orbital horbital q hq.1
  have hn := hnonzero _ hp ha C hC (hi _ hp.1) hsmall horb
  have hb := _root_.SFLean.Full.Contrib.CRM.minmax_basis hbasis _ hp
  have hh := _root_.SFLean.Full.Contrib.CRM.heat_summability hbasis hheat _ hp
  have hfull := hsymmetric haction hbounds hstart hfk q hp hb hh
  have hnative := hsplit hbounds hstart q hp
  have hid (j : ℕ) (hj : j ≤ 2*q.N) :
      _root_.SFLean.Full.Thermal.Energy.partition (_root_.SFLean.Full.Contrib.CRM.energyParameters q) j (fun _ => 0) =
        _root_.SFLean.Full.Thermal.Slab.partitionAt (_root_.SFLean.Full.Contrib.SUPC.native q).geometry j
          (_root_.SFLean.Full.Thermal.Slab.radius (_root_.SFLean.Full.Contrib.SUPC.native q))
          (_root_.SFLean.Full.Thermal.Slab.beta (_root_.SFLean.Full.Contrib.SUPC.native q)) := by
    rw [_root_.SFLean.Full.W.CRM.native_radius q hq.1]
    exact (hfull j (hn j hj)).trans (hnative j).symm
  have hz (j : ℕ) (hj : j ≤ 2*q.N) :
      _root_.SFLean.Full.Thermal.Energy.partitionValid (_root_.SFLean.Full.Contrib.CRM.energyParameters q) j (fun _ => 0) :=
    hh j (hn j hj) (fun _ => 0) _root_.SFLean.Full.Thermal.Energy.zeroField_bounded
  have hratio := _root_.SFLean.Full.Contrib.ARM.zero_frame_ratio (_root_.SFLean.Full.Contrib.CRM.energyParameters q) (5*C) Cf hp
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
        change _root_.SFLean.Full.Thermal.Energy.distinguishedPartition (_root_.SFLean.Full.Contrib.CRM.energyParameters q) (n+1) (fun _ => 0) ≤ _
        rw [hdistTrace haction hbounds hstart hfk hdistMinmax q hp n E v hv,
          hfull (n+1) (hn (n+1) hmax)]
        exact hsubsum _ n)
  have hraw := _root_.SFLean.Full.Contrib.ARM.zero_increment_of_ratio (_root_.SFLean.Full.Contrib.CRM.energyParameters q) (5*C) Cf hp hf hz hratio
  have hinc (j : ℕ) (hj : 1 ≤ j) (hmax : j ≤ q.N) :
      _root_.SFLean.Full.Thermal.Energy.freeEnergy (_root_.SFLean.Full.Contrib.CRM.energyParameters q) j (fun _ => 0) -
        _root_.SFLean.Full.Thermal.Energy.freeEnergy (_root_.SFLean.Full.Contrib.CRM.energyParameters q) (j-1) (fun _ => 0) ≤ (5*C+5/4)*q.alpha := by
    have hr := hraw j hj (by change j ≤ 2*q.N; omega)
    have ht := hpay j hj (by change j ≤ 2*q.N; omega)
    change 1 ≤ (_root_.SFLean.Full.Contrib.CRM.energyParameters q).alpha at ha
    change _ ≤ (5*C+5/4)*(_root_.SFLean.Full.Contrib.CRM.energyParameters q).alpha
    nlinarith
  have hrem := _root_.SFLean.Full.Contrib.ARM.partition_ratio_of_increments (_root_.SFLean.Full.Contrib.CRM.energyParameters q) (5*C+5/4)
    q.T.property (fun j hj => hz j (by change j ≤ q.N at hj; omega)) hinc
  refine ⟨?_, ?_⟩
  · intro j hj W hW
    change j ≤ q.N at hj
    have hZ := hz j (by omega)
    have hpos : 0 < _root_.SFLean.Full.Thermal.Slab.partitionAt (_root_.SFLean.Full.Contrib.SUPC.native q).geometry j
        (_root_.SFLean.Full.Thermal.Slab.radius (_root_.SFLean.Full.Contrib.SUPC.native q))
        (_root_.SFLean.Full.Thermal.Slab.beta (_root_.SFLean.Full.Contrib.SUPC.native q)) := by
      rw [← hid j (by omega)]
      exact _root_.pos_iff_ne_zero.mpr hZ.1
    have hfinite : _root_.SFLean.Full.Thermal.Slab.partitionAt (_root_.SFLean.Full.Contrib.SUPC.native q).geometry j
        (_root_.SFLean.Full.Thermal.Slab.radius (_root_.SFLean.Full.Contrib.SUPC.native q))
        (_root_.SFLean.Full.Thermal.Slab.beta (_root_.SFLean.Full.Contrib.SUPC.native q)) < ⊤ := by
      rw [← hid j (by omega)]
      exact _root_.lt_top_iff_ne_top.mpr hZ.2
    obtain ⟨hlo, hhi⟩ := hfield (_root_.SFLean.Full.Contrib.SUPC.native q) q.T.property j W hW
    exact ⟨hpos.trans_le hlo,
      hhi.trans_lt (_root_.ENNReal.mul_lt_top _root_.ENNReal.ofReal_lt_top hfinite)⟩
  · intro J hJ
    change J ≤ q.N at hJ
    have hr : _root_.SFLean.Full.Thermal.Energy.partition (_root_.SFLean.Full.Contrib.CRM.energyParameters q) J (fun _ => 0) /
        _root_.SFLean.Full.Thermal.Energy.partition (_root_.SFLean.Full.Contrib.CRM.energyParameters q) q.N (fun _ => 0) ≤
        _root_.ENNReal.ofReal (_root_.Real.exp (q.T.val⁻¹*(5*C+5/4)*q.alpha*((q.N-J : ℕ) : ℝ))) :=
      hrem J hJ
    rw [hid J (by omega), hid q.N (by omega)] at hr
    simpa only [_root_.SFLean.Full.Thermal.Slab.partition, _root_.SFLean.Full.Thermal.Slab.beta,
      _root_.SFLean.Full.Contrib.SUPC.native, _root_.SFLean.Full.Contrib.CRM.energyParameters, _root_.Nat.cast_sub hJ] using hr

end SFLean.Full.Contrib.UFK
