module

public import SFLean.Full.Normal.TraceNodes
public import SFLean.Full.Operators.Fix.PathSplits
public import SFLean.Full.Operators.Easy
public import SFLean.W.PATH028.Haar
public import SFLean.W.PATH024.Diagonal
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH013.Domains

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.NIX020

open SFLean.Full.Operators

attribute [local irreducible] SFLean.Full.Defs.Paths.euclideanBridge
  SFLean.Full.Defs.Paths.torusBridge SFLean.Full.Defs.Paths.killedKernel

theorem torusLaw_eq_pathLaw (N : ℕ) (L : Length) :
    torusLaw N L = SFLean.Full.Defs.Paths.torusLebesgue N L := by
  have hc : circleLaw L = SFLean.Full.W.PATH028.circleLebesgue L := by
    unfold circleLaw realLebesgue SFLean.Full.W.PATH028.circleLebesgue
    rw [(stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume, restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq
  rw [SFLean.Full.W.PATH028.torusLebesgue_eq_pi]
  simp only [torusLaw, hc]

theorem torusAllowed_eq_pathAllowed (N : ℕ) (L : Length) (a : ℝ) :
    torusAllowed N L a = SFLean.Full.Defs.Paths.allowed N L a := rfl

theorem canonicalHeat_eq_torusPartition (N : ℕ) (hN : 0 < N) (L : Length)
    (a : ℝ) (T : Temperature) :
    SFLean.Full.Normal.canonicalHeat N L a T.val⁻¹ = torusPartition N L a T 0 := by
  simp only [SFLean.Full.Normal.canonicalHeat, ne_of_gt hN, ite_false,
    torusPartition, partition, twisted_zero]

theorem measurable_permutationKernel (N : ℕ) (L : Length) (a : ℝ)
    (β : SFLean.Full.Defs.Paths.Duration) (σ : Equiv.Perm (Fin N)) :
    Measurable (fun X : Configuration N L =>
      SFLean.Full.Defs.Paths.killedKernel N L a β X (torusPermute σ X)) := by
  have hσ : Measurable (fun X : Configuration N L => (X, fun i => X (σ i))) :=
    measurable_id.prodMk (Measurable.of_eval fun i => measurable_pi_apply (σ i))
  exact (SFLean.Full.W.PATH024.measurable_killedKernel
    SFLean.Full.W.PATH024.measurable_euclideanBridge
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds N L a β).comp hσ

theorem killedKernel_zero_outside (N : ℕ) (L : Length) (a : ℝ)
    (β : SFLean.Full.Defs.Paths.Duration) (X Y : Configuration N L)
    (hX : X ∉ torusAllowed N L a) :
    SFLean.Full.Defs.Paths.killedKernel N L a β X Y = 0 := by
  unfold SFLean.Full.Defs.Paths.killedKernel
  apply SFLean.Full.W.PATH024.torusBridge_zero_outside
    SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds
  rw [torusAllowed_eq_pathAllowed] at hX
  simpa only [SFLean.Full.W.PATH024.project_representative] using hX

theorem diagonal_zero_outside (N : ℕ) (L : Length) (a : ℝ)
    (β : SFLean.Full.Defs.Paths.Duration) (X : Configuration N L)
    (hX : X ∉ torusAllowed N L a) :
    SFLean.Full.Defs.Paths.symmetrizedKernel N L a β X X = 0 := by
  simp only [SFLean.Full.Defs.Paths.symmetrizedKernel,
    killedKernel_zero_outside N L a β X _ hX, Finset.sum_const_zero, mul_zero]

theorem diagonal_integral_eq_permutationAverage (N : ℕ) (L : Length) (a : ℝ)
    (β : SFLean.Full.Defs.Paths.Duration) :
    (∫⁻ X in torusAllowed N L a,
      SFLean.Full.Defs.Paths.symmetrizedKernel N L a β X X ∂torusLaw N L) =
      (N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        ∫⁻ X in torusAllowed N L a,
          SFLean.Full.Defs.Paths.killedKernel N L a β X (torusPermute σ X) ∂torusLaw N L := by
  change (∫⁻ X in torusAllowed N L a,
    (N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
      SFLean.Full.Defs.Paths.killedKernel N L a β X (torusPermute σ X) ∂torusLaw N L) = _
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun σ _ =>
      measurable_permutationKernel N L a β σ),
    lintegral_finsetSum _ (fun σ _ => measurable_permutationKernel N L a β σ)]

theorem pathPartition_eq_permutationAverage (N : ℕ) (L : Length) (a : ℝ)
    (β : SFLean.Full.Defs.Paths.Duration) :
    SFLean.Full.Defs.Paths.partition N L a β =
      (N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        ∫⁻ X in torusAllowed N L a,
          SFLean.Full.Defs.Paths.killedKernel N L a β X (torusPermute σ X) ∂torusLaw N L := by
  rw [SFLean.Full.W.PATH024.PartitionDiagonalStatement_holds
    SFLean.Full.W.PATH024.measurable_euclideanBridge
    SFLean.Full.W.PATH010.BridgeRepresentativeStatement_holds
    SFLean.Full.W.PATH013.DomainMeasurableStatement_holds N L a β]
  rw [← torusLaw_eq_pathLaw, ← torusAllowed_eq_pathAllowed]
  exact diagonal_integral_eq_permutationAverage N L a β

theorem unrestricted_diagonal_eq_permutationAverage (N : ℕ) (L : Length) (a : ℝ)
    (β : SFLean.Full.Defs.Paths.Duration) :
    (∫⁻ X, SFLean.Full.Defs.Paths.symmetrizedKernel N L a β X X ∂torusLaw N L) =
      (N.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        ∫⁻ X in torusAllowed N L a,
          SFLean.Full.Defs.Paths.killedKernel N L a β X (torusPermute σ X) ∂torusLaw N L := by
  rw [← diagonal_integral_eq_permutationAverage]
  symm
  apply setLIntegral_eq_of_support_subset
  intro X hX
  by_contra hout
  exact hX (diagonal_zero_outside N L a β X hout)

theorem bosePermutationTrace_iff_massIdentity :
    SFLean.Full.Normal.BosePermutationTraceStatement ↔
      SFLean.Full.Operators.Fix.TorusBoseMassIdentityStatementV2 := by
  constructor
  · intro h N hN L a T ha hne
    rw [← canonicalHeat_eq_torusPartition N hN L a T]
    change SFLean.Full.Normal.canonicalHeat N L a T.val⁻¹ =
      SFLean.Full.Defs.Paths.partition N L a (SFLean.Full.Operators.Fix.duration T)
    rw [pathPartition_eq_permutationAverage]
    exact h N hN L a (SFLean.Full.Operators.Fix.duration T) ha hne
  · intro h N hN L a β ha hne
    let T : Temperature := ⟨β.val⁻¹, inv_pos.mpr β.property⟩
    have hβ : SFLean.Full.Operators.Fix.duration T = β := by
      apply Subtype.ext
      simp [SFLean.Full.Operators.Fix.duration, T]
    have heq : SFLean.Full.Normal.canonicalHeat N L a β.val =
        SFLean.Full.Defs.Paths.partition N L a β := by
      calc
        SFLean.Full.Normal.canonicalHeat N L a β.val = torusPartition N L a T 0 := by
          simpa [T] using canonicalHeat_eq_torusPartition N hN L a T
        _ = SFLean.Full.Defs.Paths.partition N L a β := by
          simpa only [SFLean.Full.Operators.Fix.torusLoopLaw, hβ,
            SFLean.Full.Defs.Paths.partition] using h N hN L a T ha hne
    exact heq.trans (pathPartition_eq_permutationAverage N L a β)

theorem TorusLoopDisintegrationStatementV2_holds :
    SFLean.Full.Operators.Fix.TorusLoopDisintegrationStatementV2 := by
  intro N _ L a T _ _
  change SFLean.Full.Defs.Paths.partition N L a (SFLean.Full.Operators.Fix.duration T) = _
  exact (pathPartition_eq_permutationAverage N L a _).trans
    (unrestricted_diagonal_eq_permutationAverage N L a _).symm

theorem bosePermutationTrace_of_diagonalTrace
    (h : SFLean.Full.Operators.Fix.TorusDiagonalTraceStatementV2) :
    SFLean.Full.Normal.BosePermutationTraceStatement :=
  bosePermutationTrace_iff_massIdentity.mpr
    (SFLean.Full.Operators.Fix.torusBoseMassIdentity_v2 h
      TorusLoopDisintegrationStatementV2_holds)

theorem bosePermutationTrace_of_traceIdentity
    (h : SFLean.Full.Operators.Fix.TorusBoseTraceIdentityStatementV2) :
    SFLean.Full.Normal.BosePermutationTraceStatement :=
  bosePermutationTrace_iff_massIdentity.mpr h.2.2

theorem bosePermutationTrace_iff_diagonalTrace :
    SFLean.Full.Normal.BosePermutationTraceStatement ↔
      SFLean.Full.Operators.Fix.TorusDiagonalTraceStatementV2 := by
  constructor
  · intro h N hN L a T ha hne
    exact ((bosePermutationTrace_iff_massIdentity.mp h) N hN L a T ha hne).trans
      (TorusLoopDisintegrationStatementV2_holds N hN L a T ha hne)
  · exact bosePermutationTrace_of_diagonalTrace

end SFLean.Full.W.NIX020
