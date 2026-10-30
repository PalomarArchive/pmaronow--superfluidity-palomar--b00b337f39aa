module

public import SFLean.W.CFD23.Trace
public import SFLean.W.UFK.Base
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD_Thermal
public import SFLean.Full.Contrib.UFK.Port.Full_Contrib_CFD23_Residuals

@[expose] public section

noncomputable section
namespace SFLean.Full.W.UFK
open SFLean.Full.W.CFD23


open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

open SFLean.Full.Thermal.Energy SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23

/-- Parseval and Tonelli identify both minmax sums once the rows are bound. -/
theorem P_W_CFD23_projected_trace (hrows : _root_.SFLean.Full.Contrib.CFD23.ProjectedRowsStatement)
    (hcoeff : SFLean.Full.Contrib.UFK.P_Contrib_CFD23_ProjectedCoefficientsStatement) (hconv : _root_.SFLean.Full.Contrib.CFD23.ProjectedConvolutionStatement)
    (hfk : SFLean.Full.Contrib.UFK.BasisStatement) (hcore : _root_.SFLean.Full.Contrib.CFD.ContainerCoreStatement)
    (q : _root_.SFLean.Full.Contrib.SUPC.Job) (hp : _root_.SFLean.Full.Thermal.Energy.parametersValid (_root_.SFLean.Full.Contrib.CFD.energy q)) (n : ℕ) (hn : 1 ≤ n)
    (hne : _root_.SFLean.Full.Thermal.Energy.nonzeroSector (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) (n+1))
    (b : _root_.Bool) (W : _root_.SFLean.Full.Thermal.Energy.Point → ℝ) (hW : _root_.SFLean.Full.Thermal.Energy.boundedField W) :
    _root_.SFLean.Full.Contrib.CFD23.projectedPartition (_root_.SFLean.Full.Contrib.CFD.energy q) n b W =
      ∫⁻ X, _root_.SFLean.Full.Contrib.CFD23.projectedDiagonal (_root_.SFLean.Full.Contrib.CFD.energy q) (_root_.SFLean.Full.Contrib.CFD23.containerFieldKernel q) n W b X
        ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1) := by
  obtain ⟨a, v, hv⟩ := _root_.SFLean.Full.W.CFD23.projected_spectrum _ hp.1 _ n b hne W hW
  let S := _root_.SFLean.Full.Contrib.CFD23.projectedCarrier (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) n b
  let : _root_.IsClosed (S : _root_.Set (_root_.SFLean.Full.Thermal.Energy.Scalar (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1))) :=
    _root_.Submodule.isClosed_topologicalClosure _
  let : _root_.CompleteSpace S := _root_.inferInstance
  have hs : (_root_.Submodule.span ℂ (_root_.Set.range (fun k => (v k).1))).topologicalClosure = S :=
    _root_.SetLike.coe_injective hv.2.2.2.1
  obtain ⟨e, he⟩ := _root_.SFLean.Full.Contrib.CC01.HalfTrace.carrier_basis S (fun k => (v k).1) hv.2.2.1 hs
  obtain ⟨hLp, hmem⟩ := hrows q hp n hn hne b W hW
  have hc := hcoeff hfk hcore q hp n hn hne b W hW a v hv hLp
  have ht := _root_.SFLean.Full.W.CC01.OldLabel.row_norm_trace
    (_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1)) S e
    (_root_.SFLean.Full.Contrib.CFD23.projectedRow (_root_.SFLean.Full.Contrib.CFD.energy q) (_root_.SFLean.Full.Contrib.CFD23.containerFieldKernel q) n W b)
    (fun k => _root_.Real.exp (-a k/(2*(_root_.SFLean.Full.Contrib.CFD.energy q).T))) hmem
    (fun k => by simpa only [he] using hc k)
  rw [_root_.SFLean.Full.W.CFD23.projectedPartition_eq_heat hp.2.2.2.1 hW hv]
  calc
    (∑' k, _root_.ENNReal.ofReal (_root_.Real.exp (-a k/(_root_.SFLean.Full.Contrib.CFD.energy q).T))) =
        ∑' k, _root_.ENNReal.ofReal (_root_.Real.exp (-a k/(2*(_root_.SFLean.Full.Contrib.CFD.energy q).T)) ^ 2) :=
      _root_.tsum_congr fun k => (_root_.SFLean.Full.W.CFD23.halfWeight_square _ _ hp.2.2.2.1).symm
    _ = ∫⁻ X, _root_.ENNReal.ofReal
        (‖_root_.SFLean.Full.Contrib.CFD23.projectedRow (_root_.SFLean.Full.Contrib.CFD.energy q) (_root_.SFLean.Full.Contrib.CFD23.containerFieldKernel q) n W b X‖ ^ 2)
          ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1) := ht.symm
    _ = _ := (_root_.MeasureTheory.lintegral_congr_ae (hconv q hp n hn hne b W hW hLp)).symm

theorem P_W_CFD23_PositivePermutationStatement_of_residuals
    (hrows : _root_.SFLean.Full.Contrib.CFD23.ProjectedRowsStatement) (hcoeff : SFLean.Full.Contrib.UFK.P_Contrib_CFD23_ProjectedCoefficientsStatement)
    (hconv : _root_.SFLean.Full.Contrib.CFD23.ProjectedConvolutionStatement) : SFLean.Full.Contrib.UFK.P_Contrib_CFD_PositivePermutationStatement := by
  intro hfk hcore q hp j W f hj hW
  by_cases hj1 : j = 1
  · subst j
    exact _root_.SFLean.Full.W.DEDUP12.positivePermutation_one _ W f
  obtain ⟨n, rfl⟩ := _root_.Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hn : 1 ≤ n := by omega
  change _root_.SFLean.Full.Contrib.CFD23.projectedPartition (_root_.SFLean.Full.Contrib.CFD.energy q) n _root_.Bool.false W ≤
    ((n+1 : ℕ) : ℝ≥0∞) * _root_.SFLean.Full.Contrib.CFD23.projectedPartition (_root_.SFLean.Full.Contrib.CFD.energy q) n _root_.Bool.true W
  by_cases hne : _root_.SFLean.Full.Thermal.Energy.nonzeroSector (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (_root_.SFLean.Full.Thermal.Energy.radius (_root_.SFLean.Full.Contrib.CFD.energy q)) (n+1)
  · rw [SFLean.Full.W.UFK.P_W_CFD23_projected_trace hrows hcoeff hconv hfk hcore q hp n hn hne _root_.Bool.false W hW,
      SFLean.Full.W.UFK.P_W_CFD23_projected_trace hrows hcoeff hconv hfk hcore q hp n hn hne _root_.Bool.true W hW]
    calc
      _ ≤ ∫⁻ X, ((n+1 : ℕ) : ℝ≥0∞) *
          _root_.SFLean.Full.Contrib.CFD23.projectedDiagonal (_root_.SFLean.Full.Contrib.CFD.energy q) (_root_.SFLean.Full.Contrib.CFD23.containerFieldKernel q) n W _root_.Bool.true X
            ∂_root_.SFLean.Full.Thermal.Energy.configLaw (_root_.SFLean.Full.Contrib.CFD.energy q).geometry (n+1) :=
        _root_.MeasureTheory.lintegral_mono fun X => _root_.SFLean.Full.W.CFD23.projectedDiagonal_le _ _ n W X
      _ = _ := _root_.MeasureTheory.lintegral_const_mul' _ _ (_root_.ENNReal.natCast_ne_top _)
  · rw [_root_.SFLean.Full.W.CFD23.projectedPartition_zero_of_no_sector _ hp.1 n _root_.Bool.false W hne]
    exact _root_.zero_le

end SFLean.Full.W.UFK
