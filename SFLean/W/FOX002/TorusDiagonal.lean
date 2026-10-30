module

public import SFLean.Full.Operators.Fix.PathSplits
public import SFLean.W.OPW001.NamedLaw
public import SFLean.W.PATH028.Haar
public import SFLean.W.PATH024.Diagonal
public import SFLean.W.PATH010.Representative
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH011.KilledSymmetry
public import SFLean.W.PATH012.Kernel
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH024.Split
public import SFLean.W.PATH026.Overlap
public import SFLean.W.SLW019.FreeBridgeBound

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FOX002

open SFLean.Full.Operators
open SFLean.Full.Operators.Fix
open SFLean.Full.Defs

theorem torusLaw_eq_torusLebesgue (N : ℕ) (L : Length) :
    torusLaw N L = Paths.torusLebesgue N L := by
  rw [torusLaw, PATH028.torusLebesgue_eq_pi]
  simp_rw [OPW001.circleLaw_eq]

theorem torusAllowed_eq_allowed (N : ℕ) (L : Length) (a : ℝ) :
    torusAllowed N L a = Paths.allowed N L a := rfl

theorem symmetrizedKernel_measurable (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) :
    Measurable (fun p : Configuration N L × Configuration N L =>
      Paths.symmetrizedKernel N L a β p.1 p.2) :=
  PATH024.measurable_symmetrizedKernel PATH024.measurable_euclideanBridge
    PATH013.DomainMeasurableStatement_holds N L a β

theorem symmetrizedKernel_symmetry (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (X Y : Configuration N L) :
    Paths.symmetrizedKernel N L a β X Y = Paths.symmetrizedKernel N L a β Y X :=
  PATH026.symmetrizedKernel_symmetry PATH011.TorusKilledSymmetryStatement_holds
    N L a β X Y

theorem killedKernel_zero_left (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (X Y : Configuration N L) (hX : X ∉ torusAllowed N L a) :
    Paths.killedKernel N L a β X Y = 0 := by
  rw [(PATH011.TorusKilledSymmetryStatement_holds N L a β X Y).1]
  exact PATH012.killedKernel_zero_of_endpoint PATH013.DomainMeasurableStatement_holds
    N L a β Y X hX

theorem symmetrizedKernel_zero_left (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (X Y : Configuration N L) (hX : X ∉ torusAllowed N L a) :
    Paths.symmetrizedKernel N L a β X Y = 0 := by
  simp only [Paths.symmetrizedKernel, killedKernel_zero_left N L a β X _ hX,
    Finset.sum_const_zero, mul_zero]

theorem symmetrizedKernel_zero_right (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (X Y : Configuration N L) (hY : Y ∉ torusAllowed N L a) :
    Paths.symmetrizedKernel N L a β X Y = 0 := by
  rw [symmetrizedKernel_symmetry]
  exact symmetrizedKernel_zero_left N L a β Y X hY

theorem diagonal_eq_pathPartition (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) :
    (∫⁻ X, Paths.symmetrizedKernel N L a β X X ∂torusLaw N L) =
      Paths.partition N L a β := by
  rw [PATH024.PartitionDiagonalStatement_holds PATH024.measurable_euclideanBridge
    PATH010.BridgeRepresentativeStatement_holds PATH013.DomainMeasurableStatement_holds]
  rw [torusLaw_eq_torusLebesgue]
  symm
  apply setLIntegral_eq_of_support_subset
  intro X hX
  by_contra hnot
  exact hX (symmetrizedKernel_zero_left N L a β X X hnot)

theorem TorusLoopDisintegrationStatementV2_holds :
    TorusLoopDisintegrationStatementV2 := by
  intro N _ L a T _ _
  exact (diagonal_eq_pathPartition N L a (duration T)).symm

theorem diagonalTrace_iff_massIdentity :
    TorusDiagonalTraceStatementV2 ↔ TorusBoseMassIdentityStatementV2 := by
  constructor
  · intro h
    exact torusBoseMassIdentity_v2 h TorusLoopDisintegrationStatementV2_holds
  · intro h N hN L a T ha hne
    exact (h N hN L a T ha hne).trans
      (TorusLoopDisintegrationStatementV2_holds N hN L a T ha hne)

theorem symmetrizedKernel_split (N : ℕ) (L : Length) (a : ℝ)
    (β γ : Paths.Duration) (X Z : Configuration N L) :
    (∫⁻ Y, Paths.symmetrizedKernel N L a β X Y *
      Paths.symmetrizedKernel N L a γ Y Z ∂torusLaw N L) =
      Paths.symmetrizedKernel N L a (Paths.addDuration β γ) X Z := by
  by_cases hX : X ∈ torusAllowed N L a
  · by_cases hZ : Z ∈ torusAllowed N L a
    · rw [torusLaw_eq_torusLebesgue]
      have hs := PATH024.SymmetrizedKernelSplitStatement_holds
        PATH024.measurable_euclideanBridge PATH010.BridgeRepresentativeStatement_holds
        PATH013.DomainMeasurableStatement_holds PATH018.euclidean_split
        PATH012.TorusKilledSplitStatement_holds PATH011.TorusKilledSymmetryStatement_holds
        N L a β γ X Z hX hZ
      rw [setLIntegral_eq_of_support_subset] at hs
      · exact hs
      · intro Y hY
        by_contra hnot
        exact hY (by
          dsimp only
          rw [symmetrizedKernel_zero_right N L a β X Y hnot, zero_mul])
    · simp only [symmetrizedKernel_zero_right N L a γ _ Z hZ,
        symmetrizedKernel_zero_right N L a (Paths.addDuration β γ) X Z hZ,
        mul_zero, lintegral_zero]
  · simp only [symmetrizedKernel_zero_left N L a β X _ hX,
      symmetrizedKernel_zero_left N L a (Paths.addDuration β γ) X Z hX,
      zero_mul, lintegral_zero]

theorem diagonal_eq_half_square (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) (X : Configuration N L) :
    Paths.symmetrizedKernel N L a β X X =
      ∫⁻ Y, Paths.symmetrizedKernel N L a (Paths.halfDuration β) X Y ^ 2
        ∂torusLaw N L := by
  have hh : Paths.addDuration (Paths.halfDuration β) (Paths.halfDuration β) = β := by
    apply Subtype.ext
    change β.val / 2 + β.val / 2 = β.val
    ring
  have hs := symmetrizedKernel_split N L a (Paths.halfDuration β) (Paths.halfDuration β) X X
  rw [hh] at hs
  rw [← hs]
  apply lintegral_congr
  intro Y
  rw [symmetrizedKernel_symmetry N L a (Paths.halfDuration β) Y X, pow_two]

theorem diagonal_integral_eq_half_square (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) :
    (∫⁻ X, Paths.symmetrizedKernel N L a β X X ∂torusLaw N L) =
      ∫⁻ X, ∫⁻ Y, Paths.symmetrizedKernel N L a (Paths.halfDuration β) X Y ^ 2
        ∂torusLaw N L ∂torusLaw N L :=
  lintegral_congr (diagonal_eq_half_square N L a β)

theorem symmetrizedKernel_uniform_bound (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ X Y : Configuration N L, Paths.symmetrizedKernel N L a β X Y ≤ C := by
  classical
  obtain ⟨C, _hC, hb⟩ := PATH009.GaussianLatticeBoundStatement_holds L β
  refine ⟨ENNReal.ofReal C ^ N, (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne, ?_⟩
  have hk (X Y : Configuration N L) : Paths.killedKernel N L a β X Y ≤
      ENNReal.ofReal C ^ N := by
    calc
      _ ≤ Paths.torusBridge N L β (Paths.representative N L X)
          (Paths.representative N L Y) univ := measure_mono (subset_univ _)
      _ = _ := SLW019.torus_bridge_univ N L β _ _
      _ ≤ ∏ _ : Fin N, ENNReal.ofReal C := Finset.prod_le_prod fun i _ => hb _
      _ = _ := by simp
  intro X Y
  calc
    _ ≤ (N.factorial : ℝ≥0∞)⁻¹ *
        ∑ _ : Equiv.Perm (Fin N), ENNReal.ofReal C ^ N :=
      mul_le_mul' le_rfl (Finset.sum_le_sum fun π _ => hk X (fun i => Y (π i)))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, ENNReal.inv_mul_cancel
        (by exact_mod_cast Nat.factorial_ne_zero N) (by simp), one_mul]

theorem TorusKernelFiniteStatementV2_holds : TorusKernelFiniteStatementV2 := by
  intro N L a β X Y
  obtain ⟨C, hC, hb⟩ := symmetrizedKernel_uniform_bound N L a β
  exact ne_top_of_le_ne_top hC (hb X Y)

theorem torusLaw_finite (N : ℕ) (L : Length) : IsFiniteMeasure (torusLaw N L) := by
  rw [torusLaw_eq_torusLebesgue]
  let : IsFiniteMeasure (Paths.startLaw N L) := ⟨PATH024.startLaw_finite N L⟩
  unfold Paths.torusLebesgue
  infer_instance

theorem diagonal_integral_finite (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) :
    (∫⁻ X, Paths.symmetrizedKernel N L a β X X ∂torusLaw N L) ≠ ⊤ := by
  let : IsFiniteMeasure (torusLaw N L) := torusLaw_finite N L
  obtain ⟨C, hC, hb⟩ := symmetrizedKernel_uniform_bound N L a β
  apply ne_top_of_le_ne_top (b := C * (torusLaw N L) univ)
    (ENNReal.mul_ne_top hC (measure_ne_top _ _))
  exact (lintegral_mono fun X => hb X X).trans_eq (lintegral_const C)

theorem half_square_integral_finite (N : ℕ) (L : Length) (a : ℝ)
    (β : Paths.Duration) :
    (∫⁻ X, ∫⁻ Y, Paths.symmetrizedKernel N L a (Paths.halfDuration β) X Y ^ 2
      ∂torusLaw N L ∂torusLaw N L) ≠ ⊤ := by
  rw [← diagonal_integral_eq_half_square]
  exact diagonal_integral_finite N L a β

end SFLean.Full.W.FOX002
