module

public import SFLean.Full.Contrib.CFD.Dict
public import SFLean.W.AFD10.Spectral
public import SFLean.W.AFD10.Vacuum

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD10
open SFLean.Full SFLean.Full.Contrib SFLean.Full.Contrib.CFD
open SFLean.Full.Thermal.Energy

theorem fieldOnCell_bounded (p : Parameters) (W : Defs.Paths.R3 → ℝ)
    (hW : Thermal.Slab.boundedField (physical p).geometry W) :
    boundedField (fieldOnCell W) :=
  ⟨hW.1.comp (WithLp.measurable_toLp 2 Point), 1, zero_le_one,
    fun x => hW.2.1 (WithLp.toLp 2 x)⟩

theorem loop_diagonal (p : Parameters) (hp : parametersValid p)
    (d : ThermalData p.geometry) (hd : MinmaxBasisStatement p d)
    (hr : rowsAt p d) (hc : convolutionAt p)
    (J : ℕ) (hJ : 0 < J) (hJN : J ≤ p.N)
    (hne : nonzeroSector p.geometry (radius p) J)
    (W : Defs.Paths.R3 → ℝ) (hW : Thermal.Slab.boundedField (physical p).geometry W) :
    (fun X => loopWeight p J W (configEquiv J X)) =ᵐ[configLaw p.geometry J]
      AFD10.diagonal p d J (fieldOnCell W) := by
  obtain ⟨R, hrep, hR⟩ := hr J hJ hJN hne W hW
  have hW' := fieldOnCell_bounded p W hW
  filter_upwards [hc J hJ hJN W hW R hrep, hR] with X hX hRX
  rw [hX, AFD10.carrier_parseval p d hd J hJ hne (fieldOnCell W) hW' (R X) hRX.1]
  apply tsum_congr
  intro k
  rw [hRX.2 k, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _),
    AFD10.heatWeight_half _ hp.2.2.2.1 _
      ((hd J hJ hne _ hW').1 k).1 ((hd J hJ hne _ hW').1 k).2]

theorem fieldKernel_vacuum (g : Thermal.Slab.Geometry) (r u : ℝ)
    (W : Defs.Paths.R3 → ℝ) (X Y : Defs.Paths.Start 0) :
    Thermal.Slab.fieldKernel g 0 r u W X Y = 1 := by
  cases g with
  | torus L => exact AFD10.fieldKernel_vacuum L r u W X Y
  | container U =>
    have hs : Thermal.Slab.survival (.container U) 0 r = univ := by
      ext x
      simp [Thermal.Slab.survival, Thermal.Slab.allowed]
    have ht (x : Thermal.Slab.Path 0) : Thermal.Slab.timePotential W x = 0 := by
      simp [Thermal.Slab.timePotential]
    simp only [Thermal.Slab.fieldKernel, hs, ht, mul_zero, Real.exp_zero,
      ENNReal.ofReal_one, Measure.restrict_univ, lintegral_one]
    simp [Thermal.Slab.freeBridge, Defs.Paths.euclideanBridge, Defs.Paths.endpointWeight,
      Defs.Paths.normalizedEuclideanBridge,
      Measure.map_apply (Defs.Paths.measurable_euclideanPaths _ _ _ _) MeasurableSet.univ,
      Defs.Paths.independentNoise, Defs.Paths.Direction]

theorem slab_vacuum_law (q : Thermal.Slab.Parameters) (W : Defs.Paths.R3 → ℝ) :
    Thermal.Slab.fieldEquilibrium q 0 W = Thermal.Slab.positionLaw q.geometry 0 := by
  have hm : Thermal.Slab.positionLaw q.geometry 0 univ = 1 := by
    cases q.geometry <;>
      simp [Thermal.Slab.positionLaw, Defs.Paths.startLaw,
        Defs.Paths.fundamentalCube, Defs.Paths.configurationLebesgue]
  have hf (r u : ℝ) (X Y : Defs.Paths.Start 0) :
      Thermal.Slab.fieldKernel q.geometry 0 r u W X Y = 1 :=
    fieldKernel_vacuum _ _ _ _ _ _
  have hp : Thermal.Slab.fieldPartition q 0 W = 1 := by
    simp [Thermal.Slab.fieldPartition, hf, hm]
  simp [Thermal.Slab.fieldEquilibrium, hp, hf]

theorem fieldPartition_integral (p : Parameters) (J : ℕ) (W : Defs.Paths.R3 → ℝ) :
    Thermal.Slab.fieldPartition (physical p) J W =
      ∫⁻ X, loopWeight p J W X ∂Thermal.Slab.positionLaw (physical p).geometry J := by
  unfold loopWeight Thermal.Slab.fieldPartition
  rw [lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero])]

theorem FieldGibbsLawStatement_holds : SFLean.Full.Contrib.CFD.FieldGibbsLawStatement := by
  intro p hp d hd hv hs _hg hrows hconv hconfig J hJN hne W hW
  have hW' := fieldOnCell_bounded p W hW
  by_cases hJ : J = 0
  · subst J
    rw [AFD10.gibbs_vacuum_law p d (fieldOnCell W) (hv _ hW').2.1,
      (hconfig 0).map_eq, slab_vacuum_law]
  · have hJpos : 0 < J := Nat.pos_of_ne_zero hJ
    have hloop := loop_diagonal p hp d hd hrows hconv J hJpos hJN hne W hW
    have hz := hs J hne (fieldOnCell W) hW'
    have hZ : Thermal.Slab.fieldPartition (physical p) J W =
        partition p J (fieldOnCell W) := by
      calc
        _ = ∫⁻ X, loopWeight p J W X
            ∂Thermal.Slab.positionLaw (physical p).geometry J :=
          fieldPartition_integral p J W
        _ = ∫⁻ X, loopWeight p J W (configEquiv J X)
            ∂configLaw p.geometry J :=
          MeasurePreserving.lintegral_map_equiv _ (configEquiv J) (hconfig J)
        _ = ∫⁻ X, AFD10.diagonal p d J (fieldOnCell W) X
            ∂configLaw p.geometry J := lintegral_congr_ae hloop
        _ = _ := AFD10.diagonal_integral p d hd J hJpos hne _ hW'
    have hlaw : positionLaw (gibbs p d J (fieldOnCell W)) =
        (configLaw p.geometry J).withDensity (fun X =>
          (Thermal.Slab.fieldPartition (physical p) J W)⁻¹ *
            loopWeight p J W (configEquiv J X)) := by
      apply withDensity_congr_ae
      filter_upwards [hloop] with X hX
      rw [AFD10.gibbs_density p d J hJpos _ hz X, hZ, hX]
    rw [hlaw, AFD10.map_withDensity_equiv (configEquiv J) _ (fun X =>
      (Thermal.Slab.fieldPartition (physical p) J W)⁻¹ * loopWeight p J W X),
      (hconfig J).map_eq]
    simp only [Thermal.Slab.fieldEquilibrium, loopWeight, mul_assoc]

end SFLean.Full.W.CFD10
