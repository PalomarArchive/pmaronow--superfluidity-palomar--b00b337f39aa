module

public import SFLean.W.F2OP001.Parseval
public import SFLean.W.F2OP001.KernelRows

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators
open SFLean.Full.Defs SFLean.Full.Operators
open SFLean.Full.Fix2.OP

namespace SFLean.Full.W.F2OP001

theorem torus_diagonal_eq_weights {I : Type*} [Countable I]
    (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration)
    (e : HilbertBasis I ℂ (torusSpace N L a)) (w : I → ℝ)
    (hcoeff : ∀ i, ∀ᵐ X ∂torusLaw N L,
      ‖inner ℂ (e i) (physicalKernelRow N L a (Paths.halfDuration β) X)‖ ^ 2 =
        w i ^ 2 * ‖(e i : TorusL2 N L) X‖ ^ 2) :
    (∫⁻ X, Paths.symmetrizedKernel N L a β X X ∂torusLaw N L) =
      ∑' i, ENNReal.ofReal (w i ^ 2) := by
  have hrow : ∀ᵐ X ∂torusLaw N L,
      (physicalKernelRow N L a (Paths.halfDuration β) X : TorusL2 N L) =ᵐ[torusLaw N L]
        boseKernelValue N L a (Paths.halfDuration β) X :=
    ae_of_all _ fun X => boseKernelRow_ae N L a (Paths.halfDuration β) X
  have h := kernel_square_integral_eq_weights (torusSpace N L a) e
    (physicalKernelRow N L a (Paths.halfDuration β))
    (boseKernelValue N L a (Paths.halfDuration β)) w hrow hcoeff
  rw [FOX002.diagonal_integral_eq_half_square]
  convert h using 1
  apply lintegral_congr
  intro X
  apply lintegral_congr
  intro Y
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, boseKernelValue_enorm]

theorem heatWeight_half_square (β : Paths.Duration) (E : EReal)
    (hbot : E ≠ ⊥) (htop : E ≠ ⊤) :
    heatWeight β.val E =
      ENNReal.ofReal (Real.exp (-(Paths.halfDuration β).val * E.toReal) ^ 2) := by
  rw [heatWeight, ite_eq_right htop, ite_eq_right hbot, pow_two, ← Real.exp_add]
  congr 2
  change -β.val * E.toReal = -(β.val / 2) * E.toReal + -(β.val / 2) * E.toReal
  ring

theorem torus_diagonalTrace_of_coefficients (N : ℕ) (L : Length) (a : ℝ)
    (T : Temperature)
    (hlevels : finiteLevels scalar (torusFormDomain N L a) kinetic)
    (e : HilbertBasis ℕ ℂ (torusSpace N L a))
    (hcoeff : ∀ k, ∀ᵐ X ∂torusLaw N L,
      ‖inner ℂ (e k)
        (physicalKernelRow N L a (Paths.halfDuration (duration T)) X)‖ ^ 2 =
      Real.exp (-(Paths.halfDuration (duration T)).val *
        (minmax scalar (torusFormDomain N L a) kinetic k).toReal) ^ 2 *
          ‖(e k : TorusL2 N L) X‖ ^ 2) :
    torusPartition N L a T 0 =
      ∫⁻ X, Paths.symmetrizedKernel N L a (duration T) X X ∂torusLaw N L := by
  rw [torusPartition, twisted_zero, partition, heatSum]
  calc
    _ = ∑' k, ENNReal.ofReal
        (Real.exp (-(Paths.halfDuration (duration T)).val *
          (minmax scalar (torusFormDomain N L a) kinetic k).toReal) ^ 2) := by
      apply tsum_congr
      intro k
      exact heatWeight_half_square (duration T) _ (hlevels k).1 (hlevels k).2
    _ = _ := (torus_diagonal_eq_weights N L a (duration T) e _ hcoeff).symm

end SFLean.Full.W.F2OP001
