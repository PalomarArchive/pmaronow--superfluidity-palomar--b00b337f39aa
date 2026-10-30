module

public import SFLean.W.NIX001.PathProbability
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.Full.Winding.Easy
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH011.KilledSymmetry
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH013.Winding
public import SFLean.W.PATH017.SplitMeasureExt
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH019.Finite
public import SFLean.W.PATH024.Diagonal
public import SFLean.W.PATH024.Split
public import SFLean.W.PATH025.KernelBorel
public import SFLean.W.PATH026.Overlap
public import SFLean.W.PATH027.OverlapCauchy
public import SFLean.W.PATH028.Haar
public import SFLean.W.PATH028.Kernel
public import SFLean.W.PATH028.Lattice
public import SFLean.W.PATH038.SectorShear
public import SFLean.W.PATH039.RawLaplace
public import SFLean.W.PATH040.WeightedShear

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators

namespace SFLean.Full.W.NIX001
open SFLean.Full.Defs.Paths SFLean.Full.Normal

theorem integer_winding_measurable (N : ℕ) (L : Length) :
    Measurable (integerWinding N L) := by
  apply Measurable.of_eval
  intro c
  exact ((by fun_prop : Measurable (fun v : R3 => v c)).comp
    (PATH013.measurable_winding lift_exists lift_displacement_unique N L)).floor

theorem integer_winding_realization : IntegerWindingStatement := by
  intro N L a β
  have hi := PATH013.WindingIntegerStatement_holds PATH013.WindingSectorStatement_holds
    lift_exists lift_displacement_unique OAIBridge.euclidean_endpoint N L a β
  filter_upwards [hi] with s hs
  obtain ⟨k, hk⟩ := hs
  simp [SFLean.Full.Normal.integerWinding, SFLean.Full.Normal.integerPart, hk, integerVector]

theorem euclidean_bridge_split : EuclideanBridgeSplitStatement :=
  assemble_euclidean_split OAIBridge.bridge_projection
    PATH017.SplitMeasureExtStatement_holds
    PATH019.SplitBridgeFiniteStatement_holds
    PATH018.SplitFiniteDimensionalStatement_holds

theorem displacement_measurable : LiftDisplacementMeasurableStatement :=
  PATH013.measurable_displacement lift_exists lift_displacement_unique

theorem physical_laplace_bound (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (hstd : SFLean.Full.Winding.Std N L a) (t : R3) :
    SFLean.Full.Winding.laplace (bose N L a β) (winding N L) t ≤
      SFLean.Full.Winding.gaussianBound N L β t := by
  obtain ⟨hz, hf⟩ := partition_regular N L a β hstd.2.1 hstd.2.2
  have hover := SFLean.Full.Winding.assemble_overlap
    PATH013.measurable_euclideanBridge PATH010.BridgeRepresentativeStatement_holds
    PATH013.DomainMeasurableStatement_holds euclidean_bridge_split
    PATH012.TorusKilledSplitStatement_holds PATH011.TorusKilledSymmetryStatement_holds
    PATH024.SymmetrizedKernelSplitStatement_holds PATH028.KernelTranslationStatement_holds
    PATH024.PartitionDiagonalStatement_holds PATH026.OverlapFactorizationStatement_holds
    PATH028.TranslationPreservingStatement_holds PATH025.KernelBorelStatement_holds
    PATH027.OverlapCauchyStatement_holds PATH028.OverlapLatticeStatement_holds
    N L a β hstd hf
  have hi (u : R3) : SFLean.Full.Winding.laplace (bose N L a β) (winding N L) u =
      SFLean.Full.Winding.gaussianBound N L β u *
        overlap N L a β (SFLean.Full.Winding.shearVector L β u) / partition N L a β := by
    rw [SFLean.Full.Winding.laplace_normalize, PATH039.RawLaplaceStatement_holds
      lift_exists lift_displacement_unique OAIBridge.euclidean_endpoint
      PATH013.WindingSectorStatement_holds SFLean.Full.Winding.normalized_shear
      SFLean.Full.Winding.gaussian_square PATH040.WeightedShearStatement_holds
      SFLean.Full.Winding.shear_survival PATH038.SectorShearStatement_holds
      PATH013.measurable_euclideanBridge PATH010.BridgeRepresentativeStatement_holds
      PATH013.DomainMeasurableStatement_holds displacement_measurable
      SFLean.Full.Winding.winding_measurable]
  exact (SFLean.Full.Winding.laplace_of_overlap N L a β hz hf hover hi
    SFLean.Full.Winding.lattice_shear t).2.2.1

theorem L4MGFStatement_holds (C : CycleMap) : L4MGFStatement C := by
  intro N L a β hstd
  have hL : (lengthOfReal L).val = L := by simp [lengthOfReal, hstd.2.1]
  have hβ : (durationOfReal β).val = β := by simp [durationOfReal, hstd.2.2.2.1]
  have hw : Measurable (fun s : CommonSample =>
      integerWinding N (lengthOfReal L) (decode N (lengthOfReal L) s)) :=
    (integer_winding_measurable N (lengthOfReal L)).comp (decode_measurable N (lengthOfReal L))
  refine ⟨hw, ?_⟩
  intro t
  have hm : Measurable (fun s : CommonSample => ENNReal.ofReal
      (Real.exp (SFLean.Normal.dot t
        (integerWinding N (lengthOfReal L) (decode N (lengthOfReal L) s))))) :=
    (measurable_of_countable (fun k : Fin 3 → ℤ =>
      ENNReal.ofReal (Real.exp (SFLean.Normal.dot t k)))).comp hw
  change (∫⁻ s, ENNReal.ofReal (Real.exp (SFLean.Normal.dot t
      (integerWinding N (lengthOfReal L) (decode N (lengthOfReal L) s))))
      ∂(bose N (lengthOfReal L) a (durationOfReal β)).map (embed N (lengthOfReal L))) ≤ _
  rw [lintegral_map hm (embed_measurable N (lengthOfReal L))]
  simp only [decode_embed]
  have he : (∫⁻ s, ENNReal.ofReal (Real.exp (SFLean.Normal.dot t
      (integerWinding N (lengthOfReal L) s)))
      ∂bose N (lengthOfReal L) a (durationOfReal β)) =
      SFLean.Full.Winding.laplace (bose N (lengthOfReal L) a (durationOfReal β))
        (winding N (lengthOfReal L)) t := by
    apply lintegral_congr_ae
    filter_upwards [integer_winding_realization N (lengthOfReal L) a (durationOfReal β)] with s hs
    rw [hs]
    simp [SFLean.Normal.dot, integerVector, PiLp.inner_apply, mul_comm]
  rw [he]
  have hb := physical_laplace_bound N (lengthOfReal L) a (durationOfReal β)
    ⟨hstd.1, hstd.2.2.1, hstd.2.2.2.2⟩ t
  simpa only [SFLean.Full.Winding.gaussianBound, hL, hβ,
    EuclideanSpace.real_norm_sq_eq, SFLean.Normal.sqNorm] using hb

end SFLean.Full.W.NIX001
