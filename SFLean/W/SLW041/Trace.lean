module

public import SFLean.Full.Slabs.Refinements
public import SFLean.W.PATH024.Diagonal
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH005.Normalizer

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW041
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem kernelMass_eq {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) (s : Duration) (Y Z : Config N X) :
    kernelMass G s (Y,Z) = (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), G.bridge s Y (fun i => Z (π i)) G.survival := by
  classical
  simp only [kernelMass, rawSlab, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply_of_countable, tsum_fintype]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hm : Measurable (fun x : SlabPath N X => ((⟨π, π.bijective⟩ : PermCode N), x)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_apply hm MeasurableSet.univ]
  simp

theorem torus_kernelMass_eq (N : ℕ) (L : Length) (a : ℝ) (s : Duration)
    (Y Z : Configuration N L) :
    kernelMass (torusGas N L a) s (Y,Z) = symmetrizedKernel N L a s Y Z := by
  rw [kernelMass_eq]
  rfl

theorem torus_diagonal_trace (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    (∫⁻ Y, kernelMass (torusGas N L a) β (Y,Y) ∂cutMeasure (torusGas N L a)) =
      partition N L a β := by
  simp_rw [torus_kernelMass_eq]
  exact (SFLean.Full.W.PATH024.PartitionDiagonalStatement_holds
    SFLean.Full.W.PATH024.measurable_euclideanBridge
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds N L a β).symm

theorem container_diagonal_trace (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (x₀ : R3) (hΩ : IsOpen Ω) (β : Duration) :
    (∫⁻ Y, kernelMass (containerGas N L a Ω x₀) β (Y,Y)
      ∂cutMeasure (containerGas N L a Ω x₀)) = containerPartition N L a Ω β := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  have hm (π : Equiv.Perm (Fin N)) :=
    SFLean.Full.W.PATH005.measurable_survival_integrand N β π _ hs
  simp_rw [kernelMass_eq]
  change (∫⁻ Y in containerAllowed N L a Ω, (N.factorial : ℝ≥0∞)⁻¹ *
    ∑ π : Equiv.Perm (Fin N), euclideanBridge N β Y (fun i => Y (π i))
      (containerSurvives N L a Ω) ∂configurationLebesgue N) = _
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ => hm π),
    lintegral_finsetSum _ (fun π _ => hm π)]
  exact (SFLean.Full.W.PATH005.container_partition_eq N L a Ω β hs).symm

theorem DiagonalTraceStatement_holds : SFLean.Full.Slabs.DiagonalTraceStatement := by
  constructor
  · intro N L a _ β
    exact torus_diagonal_trace N L a β
  · intro N L a Ω x₀ hs β
    exact container_diagonal_trace N L a Ω x₀ hs.2.2.1 β

end SFLean.Full.W.SLW041
