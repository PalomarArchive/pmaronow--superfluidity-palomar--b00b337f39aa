module

public import SFLean.Full.Cycles.DeletionNodes

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CYW004
open SFLean.Full.Defs.Paths SFLean.Full.Cycles

theorem partition_sum (hd : DomainMeasurableStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration) :
    partition N L a β = (N.factorial : ℝ≥0∞)⁻¹ *
      ∑ π : Equiv.Perm (Fin N), survivingPermutationLaw N L a β π univ := by
  have hs := (hd.1 N L a).2.measurableSet
  have ht : MeasurableSet {s : Sample N L | s.2 ∈ survives N L a} :=
    hs.preimage measurable_snd
  simp only [partition, rawBose, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Measure.sum_apply _ ht, tsum_fintype, survivingPermutationLaw,
    permutationPathLaw, Measure.map_apply measurable_snd hs, permutationLaw]
  exact congrArg (fun t => (N.factorial : ℝ≥0∞)⁻¹ * t)
    (Finset.sum_congr rfl (fun _ _ => (Measure.sum_apply _ ht).symm))

theorem ComplementPartitionStatement_holds : SFLean.Full.Cycles.ComplementPartitionStatement := by
  intro hd _ r L a β
  rw [partition_sum hd]
  rw [← mul_assoc, ENNReal.mul_inv_cancel]
  · exact (one_mul _).symm
  · exact_mod_cast Nat.factorial_ne_zero r
  · exact ENNReal.natCast_ne_top _

theorem zero_bridge (β : Duration) (X Y : Start 0) :
    euclideanBridge 0 β X Y = Measure.dirac 0 := by
  simp only [euclideanBridge, endpointWeight, Finset.univ_eq_empty,
    Finset.prod_empty, one_smul, normalizedEuclideanBridge, independentNoise]
  rw [Measure.pi_of_empty, Measure.map_dirac' (measurable_euclideanPaths 0 β X Y)]
  congr 1
  exact Subsingleton.elim _ _

theorem zero_start_mass (L : Length) : startLaw 0 L univ = 1 := by
  have hc : fundamentalCube 0 L = univ := by ext X; simp [fundamentalCube]
  simp [startLaw, hc, configurationLebesgue]

theorem zero_sector (L : Length) (β : Duration) (π : Equiv.Perm (Fin 0))
    (k : Sector 0) :
    sectorLaw 0 L β π k = Measure.dirac (⟨π, π.bijective⟩, 0) := by
  unfold sectorLaw
  simp_rw [zero_bridge]
  rw [Measure.bind_const, zero_start_mass, one_smul, Measure.map_dirac]
  congr 1

theorem ZeroParticlePartitionStatement_holds : SFLean.Full.Cycles.ZeroParticlePartitionStatement := by
  intro L a β
  have hs : {s : Sample 0 L | s.2 ∈ survives 0 L a} = univ := by
    ext s
    simp [survives, allowed]
  simp [partition, rawBose, hs, zero_sector]

end SFLean.Full.W.CYW004
