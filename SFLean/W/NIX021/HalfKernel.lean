module

public import SFLean.W.NIX021.KernelAverage
public import SFLean.W.PATH009.GaussianLattice
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH024.Diagonal
public import SFLean.W.PATH024.Split
public import SFLean.W.PATH028.Haar

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX021
open SFLean.Full.Operators SFLean.Full.Normal

attribute [local irreducible] Defs.Paths.killedKernel Defs.Paths.euclideanBridge

theorem torusLaw_eq_pathLaw (N : ℕ) (L : Length) :
    torusLaw N L = Defs.Paths.torusLebesgue N L := by
  rw [OPW009.torusLaw_eq, PATH028.torusLebesgue_eq_pi]
  rfl

theorem euclideanBridge_split : Defs.Paths.EuclideanBridgeSplitStatement := by
  intro N β γ X Z
  exact PATH018.euclidean_split N β γ X Z

theorem old_permuted_kernel_split (n : ℕ) (L : Length) (a : ℝ)
    (β γ : Defs.Paths.Duration) (X Z : Configuration (n + 1) L)
    (hX : X ∈ torusAllowed (n + 1) L a) (hZ : Z ∈ torusAllowed (n + 1) L a)
    (π σ : Equiv.Perm (Fin n)) :
    (∫⁻ Y in torusAllowed (n + 1) L a,
      Defs.Paths.killedKernel (n + 1) L a β X (oldPermute π Y) *
        Defs.Paths.killedKernel (n + 1) L a γ Y (oldPermute σ Z)
      ∂torusLaw (n + 1) L) =
      Defs.Paths.killedKernel (n + 1) L a (Defs.Paths.addDuration β γ)
        X (oldPermute (σ * π) Z) := by
  have h := PATH024.permuted_kernel_split
    PATH008.EuclideanKernelMeasurableStatement_holds
    PATH010.BridgeRepresentativeStatement_holds PATH013.DomainMeasurableStatement_holds
    euclideanBridge_split PATH012.TorusKilledSplitStatement_holds
    PATH011.TorusKilledSymmetryStatement_holds (n + 1) L a β γ X Z hX hZ
    (fixFirst π) (fixFirst σ)
  change (∫⁻ Y in Defs.Paths.allowed (n + 1) L a,
    Defs.Paths.killedKernel (n + 1) L a β X (torusPermute (fixFirst π) Y) *
      Defs.Paths.killedKernel (n + 1) L a γ Y (torusPermute (fixFirst σ) Z)
    ∂Defs.Paths.torusLebesgue (n + 1) L) =
      Defs.Paths.killedKernel (n + 1) L a (Defs.Paths.addDuration β γ) X
        (torusPermute (fixFirst π) (torusPermute (fixFirst σ) Z)) at h
  have ha : Defs.Paths.allowed (n + 1) L a = torusAllowed (n + 1) L a := rfl
  simpa only [← torusLaw_eq_pathLaw, fixFirst_permute, oldPermute_comp, ha] using h

theorem oldKernelAverage_comp (n : ℕ) (L : Length) (a : ℝ)
    (β γ : Defs.Paths.Duration) (X Z : Configuration (n + 1) L)
    (hX : X ∈ torusAllowed (n + 1) L a) (hZ : Z ∈ torusAllowed (n + 1) L a) :
    (∫⁻ Y in torusAllowed (n + 1) L a,
      oldKernelAverage n L a β X Y * oldKernelAverage n L a γ Y Z
      ∂torusLaw (n + 1) L) =
      oldKernelAverage n L a (Defs.Paths.addDuration β γ) X Z := by
  let c : ℝ≥0∞ := (n.factorial : ℝ≥0∞)⁻¹
  let F (π σ : Equiv.Perm (Fin n)) (Y : Configuration (n + 1) L) :=
    Defs.Paths.killedKernel (n + 1) L a β X (oldPermute π Y) *
      Defs.Paths.killedKernel (n + 1) L a γ Y (oldPermute σ Z)
  have hm (π σ : Equiv.Perm (Fin n)) : Measurable (F π σ) := by
    exact ((measurable_killedKernel (n + 1) L a β).comp
      (measurable_const.prodMk (oldPermute_measurePreserving π).measurable)).mul
        ((measurable_killedKernel (n + 1) L a γ).comp
          (measurable_id.prodMk measurable_const))
  have hexpand (Y : Configuration (n + 1) L) :
      oldKernelAverage n L a β X Y * oldKernelAverage n L a γ Y Z =
        c * c * ∑ π, ∑ σ, F π σ Y := by
    unfold oldKernelAverage F
    dsimp only [c]
    rw [mul_mul_mul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [show (fun Y => oldKernelAverage n L a β X Y * oldKernelAverage n L a γ Y Z) =
    (fun Y => c * c * ∑ π, ∑ σ, F π σ Y) from funext hexpand]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ =>
    Finset.measurable_sum _ fun σ _ => hm π σ),
    lintegral_finsetSum _ (fun π _ => Finset.measurable_sum _ fun σ _ => hm π σ)]
  simp_rw [lintegral_finsetSum _ (fun σ _ => hm _ σ)]
  have hp (π : Equiv.Perm (Fin n)) :
      (∑ σ, ∫⁻ Y in torusAllowed (n + 1) L a, F π σ Y ∂torusLaw (n + 1) L) =
        ∑ σ : Equiv.Perm (Fin n),
          Defs.Paths.killedKernel (n + 1) L a (Defs.Paths.addDuration β γ) X
            (oldPermute σ Z) := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin n),
          Defs.Paths.killedKernel (n + 1) L a (Defs.Paths.addDuration β γ) X
            (oldPermute (σ * π) Z) := by
        apply Finset.sum_congr rfl
        intro σ _
        exact old_permuted_kernel_split n L a β γ X Z hX hZ π σ
      _ = _ := Equiv.sum_comp (Equiv.mulRight π)
        (fun σ => Defs.Paths.killedKernel (n + 1) L a (Defs.Paths.addDuration β γ) X
          (oldPermute σ Z))
  simp_rw [hp]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_fin]
  change c * c * ((n.factorial : ℝ≥0∞) * _) = c * _
  rw [mul_assoc c c, ← mul_assoc c (n.factorial : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero n) (by simp), one_mul]

theorem oldKernelAverage_half_square (n : ℕ) (L : Length) (a : ℝ)
    (β : Defs.Paths.Duration) (X : Configuration (n + 1) L)
    (hX : X ∈ torusAllowed (n + 1) L a) :
    (∫⁻ Y in torusAllowed (n + 1) L a,
      oldKernelAverage n L a (Defs.Paths.halfDuration β) X Y ^ 2
      ∂torusLaw (n + 1) L) = oldKernelAverage n L a β X X := by
  have hhalf : Defs.Paths.addDuration (Defs.Paths.halfDuration β)
      (Defs.Paths.halfDuration β) = β := by
    apply Subtype.ext
    change β.val / 2 + β.val / 2 = β.val
    ring
  calc
    _ = ∫⁻ Y in torusAllowed (n + 1) L a,
        oldKernelAverage n L a (Defs.Paths.halfDuration β) X Y *
          oldKernelAverage n L a (Defs.Paths.halfDuration β) Y X
        ∂torusLaw (n + 1) L := by
      apply lintegral_congr
      intro Y
      rw [pow_two, oldKernelAverage_symm n L a (Defs.Paths.halfDuration β) Y X]
    _ = _ := by
      simpa only [hhalf] using oldKernelAverage_comp n L a
        (Defs.Paths.halfDuration β) (Defs.Paths.halfDuration β) X X hX hX

theorem permutation_trace_half_square (n : ℕ) (L : Length) (a : ℝ)
    (β : Defs.Paths.Duration) :
    ((n.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
      ∫⁻ X in torusAllowed (n + 1) L a,
        Defs.Paths.killedKernel (n + 1) L a β X (oldPermute σ X)
        ∂torusLaw (n + 1) L) =
      ∫⁻ X in torusAllowed (n + 1) L a, ∫⁻ Y in torusAllowed (n + 1) L a,
        oldKernelAverage n L a (Defs.Paths.halfDuration β) X Y ^ 2
        ∂torusLaw (n + 1) L ∂torusLaw (n + 1) L := by
  rw [← oldKernelAverage_diagonal]
  apply setLIntegral_congr_fun
    (PATH013.isOpen_allowed (n + 1) L a).measurableSet
  intro X hX
  exact (oldKernelAverage_half_square n L a β X hX).symm

theorem oldKernelAverage_le_bose (n : ℕ) (L : Length) (a : ℝ)
    (β : Defs.Paths.Duration) (X Y : Configuration (n + 1) L) :
    oldKernelAverage n L a β X Y ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * Defs.Paths.symmetrizedKernel (n + 1) L a β X Y := by
  let F : Equiv.Perm (Fin (n + 1)) → ℝ≥0∞ :=
    fun τ => Defs.Paths.killedKernel (n + 1) L a β X (torusPermute τ Y)
  calc
    _ = (n.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n), F (fixFirst σ) := by
      simp only [F, oldKernelAverage, fixFirst_permute]
    _ ≤ (n.factorial : ℝ≥0∞)⁻¹ * ∑ τ : Equiv.Perm (Fin (n + 1)), F τ :=
      mul_le_mul_right (positive_permutation_sum n F) _
    _ = _ := by
      change (n.factorial : ℝ≥0∞)⁻¹ * (∑ τ, F τ) =
        ((n + 1 : ℕ) : ℝ≥0∞) * (((n + 1).factorial : ℝ≥0∞)⁻¹ * ∑ τ, F τ)
      rw [← mul_assoc, ← factorial_coefficient]

theorem oldKernelAverage_diagonal_le_partition (n : ℕ) (L : Length) (a : ℝ)
    (β : Defs.Paths.Duration) :
    (∫⁻ X in torusAllowed (n + 1) L a, oldKernelAverage n L a β X X
      ∂torusLaw (n + 1) L) ≤
      ((n + 1 : ℕ) : ℝ≥0∞) * Defs.Paths.partition (n + 1) L a β := by
  have hpath := PATH024.PartitionDiagonalStatement_holds
    PATH008.EuclideanKernelMeasurableStatement_holds
    PATH010.BridgeRepresentativeStatement_holds PATH013.DomainMeasurableStatement_holds
    (n + 1) L a β
  have ha : Defs.Paths.allowed (n + 1) L a = torusAllowed (n + 1) L a := rfl
  rw [ha, ← torusLaw_eq_pathLaw] at hpath
  calc
    _ ≤ ∫⁻ X in torusAllowed (n + 1) L a,
        ((n + 1 : ℕ) : ℝ≥0∞) * Defs.Paths.symmetrizedKernel (n + 1) L a β X X
        ∂torusLaw (n + 1) L :=
      lintegral_mono (fun X => oldKernelAverage_le_bose n L a β X X)
    _ = ((n + 1 : ℕ) : ℝ≥0∞) *
        ∫⁻ X in torusAllowed (n + 1) L a, Defs.Paths.symmetrizedKernel (n + 1) L a β X X
        ∂torusLaw (n + 1) L :=
      lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
    _ = _ := by rw [← hpath]

theorem oldKernelAverage_half_square_finite (n : ℕ) (L : Length) (a : ℝ)
    (β : Defs.Paths.Duration) (ha : 0 < a) (hne : (torusAllowed (n + 1) L a).Nonempty) :
    (∫⁻ X in torusAllowed (n + 1) L a, ∫⁻ Y in torusAllowed (n + 1) L a,
      oldKernelAverage n L a (Defs.Paths.halfDuration β) X Y ^ 2
      ∂torusLaw (n + 1) L ∂torusLaw (n + 1) L) ≠ ⊤ := by
  rw [← permutation_trace_half_square, ← oldKernelAverage_diagonal]
  have hf := PATH024.NormalizerFiniteStatement_holds
    PATH009.GaussianLatticeBoundStatement_holds Defs.Paths.OAIBridge.euclidean_endpoint
    (n + 1) L a β ⟨Nat.succ_le_succ (Nat.zero_le n), ha, hne⟩
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf)
    (oldKernelAverage_diagonal_le_partition n L a β)

theorem distinguished_trace_iff_half_square :
    DistinguishedPermutationTraceStatement ↔
      ∀ (n : ℕ) (L : Length) (a : ℝ) (β : Defs.Paths.Duration),
        0 < a → (torusAllowed (n + 1) L a).Nonempty →
          distinguishedHeat n L a β.val =
            ∫⁻ X in torusAllowed (n + 1) L a, ∫⁻ Y in torusAllowed (n + 1) L a,
              oldKernelAverage n L a (Defs.Paths.halfDuration β) X Y ^ 2
              ∂torusLaw (n + 1) L ∂torusLaw (n + 1) L := by
  simp only [DistinguishedPermutationTraceStatement, ← permutation_trace_half_square]

end SFLean.Full.W.NIX021
