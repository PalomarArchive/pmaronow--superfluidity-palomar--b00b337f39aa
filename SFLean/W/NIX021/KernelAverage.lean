module

public import SFLean.W.NIX021.OldLabels
public import SFLean.W.PATH008.KernelMeasurable
public import SFLean.W.PATH011.KilledSymmetry
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH025.KernelBorel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX021
open SFLean.Full.Operators SFLean.Full.Normal

attribute [local irreducible] Defs.Paths.killedKernel

def oldKernelAverage (n : ℕ) (L : Length) (a : ℝ) (β : Defs.Paths.Duration)
    (X Y : Configuration (n + 1) L) : ℝ≥0∞ :=
  (n.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
    Defs.Paths.killedKernel (n + 1) L a β X (oldPermute σ Y)

theorem measurable_killedKernel (N : ℕ) (L : Length) (a : ℝ)
    (β : Defs.Paths.Duration) :
    Measurable (fun p : Configuration N L × Configuration N L =>
      Defs.Paths.killedKernel N L a β p.1 p.2) :=
  PATH025.measurable_killedKernel PATH008.EuclideanKernelMeasurableStatement_holds
    N L a β (PATH013.DomainMeasurableStatement_holds.1 N L a).2.measurableSet

theorem measurable_oldKernelAverage (n : ℕ) (L : Length) (a : ℝ)
    (β : Defs.Paths.Duration) :
    Measurable (fun p : Configuration (n + 1) L × Configuration (n + 1) L =>
      oldKernelAverage n L a β p.1 p.2) := by
  unfold oldKernelAverage
  apply measurable_const.mul
  apply Finset.measurable_sum
  intro σ _
  exact (measurable_killedKernel (n + 1) L a β).comp
    (measurable_fst.prodMk ((oldPermute_measurePreserving σ).measurable.comp measurable_snd))

theorem killedKernel_oldPermute {n : ℕ} {L : Length} (a : ℝ) (β : Defs.Paths.Duration)
    (σ : Equiv.Perm (Fin n)) (X Y : Configuration (n + 1) L) :
    Defs.Paths.killedKernel (n + 1) L a β (oldPermute σ X) (oldPermute σ Y) =
      Defs.Paths.killedKernel (n + 1) L a β X Y := by
  have h := (PATH011.TorusKilledSymmetryStatement_holds (n + 1) L a β X Y).2
    (fixFirst σ)
  change Defs.Paths.killedKernel (n + 1) L a β
    (torusPermute (fixFirst σ) X) (torusPermute (fixFirst σ) Y) = _ at h
  simpa only [fixFirst_permute] using h

theorem killedKernel_oldPermute_first {n : ℕ} {L : Length} (a : ℝ)
    (β : Defs.Paths.Duration) (σ : Equiv.Perm (Fin n))
    (X Y : Configuration (n + 1) L) :
    Defs.Paths.killedKernel (n + 1) L a β (oldPermute σ X) Y =
      Defs.Paths.killedKernel (n + 1) L a β X (oldPermute σ⁻¹ Y) := by
  simpa only [oldPermute_comp, inv_mul_cancel, oldPermute_one] using
    killedKernel_oldPermute a β σ X (oldPermute σ⁻¹ Y)

theorem oldKernelAverage_invariant_right {n : ℕ} {L : Length} (a : ℝ)
    (β : Defs.Paths.Duration) (τ : Equiv.Perm (Fin n))
    (X Y : Configuration (n + 1) L) :
    oldKernelAverage n L a β X (oldPermute τ Y) = oldKernelAverage n L a β X Y := by
  simp only [oldKernelAverage, oldPermute_comp]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ => Defs.Paths.killedKernel (n + 1) L a β X (oldPermute σ Y))

theorem oldKernelAverage_symm (n : ℕ) (L : Length) (a : ℝ) (β : Defs.Paths.Duration)
    (X Y : Configuration (n + 1) L) :
    oldKernelAverage n L a β X Y = oldKernelAverage n L a β Y X := by
  simp only [oldKernelAverage]
  congr 1
  calc
    (∑ σ : Equiv.Perm (Fin n),
        Defs.Paths.killedKernel (n + 1) L a β X (oldPermute σ Y)) =
        ∑ σ : Equiv.Perm (Fin n),
          Defs.Paths.killedKernel (n + 1) L a β Y (oldPermute σ⁻¹ X) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [(PATH011.TorusKilledSymmetryStatement_holds (n + 1) L a β X
        (oldPermute σ Y)).1, killedKernel_oldPermute_first]
    _ = _ := Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
      (fun σ => Defs.Paths.killedKernel (n + 1) L a β Y (oldPermute σ X))

theorem oldKernelAverage_invariant_left {n : ℕ} {L : Length} (a : ℝ)
    (β : Defs.Paths.Duration) (τ : Equiv.Perm (Fin n))
    (X Y : Configuration (n + 1) L) :
    oldKernelAverage n L a β (oldPermute τ X) Y = oldKernelAverage n L a β X Y := by
  rw [oldKernelAverage_symm, oldKernelAverage_invariant_right, oldKernelAverage_symm]

theorem oldKernelAverage_diagonal (n : ℕ) (L : Length) (a : ℝ) (β : Defs.Paths.Duration) :
    (∫⁻ Z in torusAllowed (n + 1) L a, oldKernelAverage n L a β Z Z
      ∂torusLaw (n + 1) L) =
      (n.factorial : ℝ≥0∞)⁻¹ * ∑ σ : Equiv.Perm (Fin n),
        ∫⁻ Z in torusAllowed (n + 1) L a,
          Defs.Paths.killedKernel (n + 1) L a β Z (oldPermute σ Z)
          ∂torusLaw (n + 1) L := by
  have hm (σ : Equiv.Perm (Fin n)) : Measurable
      (fun Z : Configuration (n + 1) L =>
        Defs.Paths.killedKernel (n + 1) L a β Z (oldPermute σ Z)) :=
    (measurable_killedKernel (n + 1) L a β).comp
      (measurable_id.prodMk (oldPermute_measurePreserving σ).measurable)
  unfold oldKernelAverage
  rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun σ _ => hm σ)),
    lintegral_finsetSum _ (fun σ _ => hm σ)]

theorem distinguished_trace_iff_diagonal :
    DistinguishedPermutationTraceStatement ↔
      ∀ (n : ℕ) (L : Length) (a : ℝ) (β : Defs.Paths.Duration),
        0 < a → (torusAllowed (n + 1) L a).Nonempty →
          distinguishedHeat n L a β.val =
            ∫⁻ Z in torusAllowed (n + 1) L a, oldKernelAverage n L a β Z Z
              ∂torusLaw (n + 1) L := by
  simp only [DistinguishedPermutationTraceStatement, oldKernelAverage_diagonal]

theorem oldKernelAverage_zero (L : Length) (a : ℝ) (β : Defs.Paths.Duration)
    (X Y : Configuration 1 L) :
    oldKernelAverage 0 L a β X Y = Defs.Paths.killedKernel 1 L a β X Y := by
  have hp (σ : Equiv.Perm (Fin 0)) : oldPermute σ Y = Y := by
    rw [Subsingleton.elim σ 1, oldPermute_one]
  simp [oldKernelAverage, hp]

end SFLean.Full.W.NIX021
