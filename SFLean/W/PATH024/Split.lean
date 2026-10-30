module

public import SFLean.W.PATH024.Geometry
public import Mathlib.Data.Fintype.Perm

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.PATH024
open SFLean.Full.Defs.Paths

attribute [local irreducible] euclideanBridge torusBridge killedKernel

theorem allowed_permute (N : ℕ) (L : Length) (a : ℝ)
    (X : Configuration N L) (hX : X ∈ allowed N L a) (π : Equiv.Perm (Fin N)) :
    (fun i => X (π i)) ∈ allowed N L a := by
  intro i j hij
  exact hX (π i) (π j) (fun he => hij (π.injective he))

theorem killedKernel_permute_first (hs : TorusKilledSymmetryStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β : Duration)
    (X Y : Configuration N L) (π : Equiv.Perm (Fin N)) :
    killedKernel N L a β X (fun i => Y (π i)) =
      killedKernel N L a β (fun i => X (π.symm i)) Y := by
  simpa only [Equiv.symm_apply_apply] using
    (hs N L a β (fun i => X (π.symm i)) Y).2 π

theorem permuted_kernel_split (hj : EuclideanKernelMeasurableStatement)
    (hr : BridgeRepresentativeStatement) (hd : DomainMeasurableStatement)
    (hb : EuclideanBridgeSplitStatement) (hk : TorusKilledSplitStatement)
    (hs : TorusKilledSymmetryStatement)
    (N : ℕ) (L : Length) (a : ℝ) (β γ : Duration) (X Z : Configuration N L)
    (hX : X ∈ allowed N L a) (hZ : Z ∈ allowed N L a)
    (π σ : Equiv.Perm (Fin N)) :
    (∫⁻ Y in allowed N L a,
      killedKernel N L a β X (fun i => Y (π i)) *
        killedKernel N L a γ Y (fun i => Z (σ i)) ∂torusLebesgue N L) =
      killedKernel N L a (addDuration β γ) X (fun i => Z (σ (π i))) := by
  simp_rw [killedKernel_permute_first hs N L a β X _ π]
  rw [hk hj hb hr hd N L a β γ _ _ (allowed_permute N L a X hX π.symm)
    (allowed_permute N L a Z hZ σ)]
  exact (killedKernel_permute_first hs N L a (addDuration β γ) X
    (fun i => Z (σ i)) π).symm

theorem SymmetrizedKernelSplitStatement_holds :
    SFLean.Full.Winding.SymmetrizedKernelSplitStatement := by
  intro hj hr hd hb hk hs N L a β γ X Z hX hZ
  let c : ℝ≥0∞ := (N.factorial : ℝ≥0∞)⁻¹
  let F (π σ : Equiv.Perm (Fin N)) (Y : Configuration N L) :=
    killedKernel N L a β X (fun i => Y (π i)) *
      killedKernel N L a γ Y (fun i => Z (σ i))
  have hm (π σ : Equiv.Perm (Fin N)) : Measurable (F π σ) := by
    have hleft : Measurable (fun Y : Configuration N L => (X, fun i => Y (π i))) := by
      fun_prop
    have hright : Measurable (fun Y : Configuration N L => (Y, fun i => Z (σ i))) := by
      fun_prop
    exact ((measurable_killedKernel hj hd N L a β).comp hleft).mul
      ((measurable_killedKernel hj hd N L a γ).comp hright)
  have hexpand (Y : Configuration N L) :
      symmetrizedKernel N L a β X Y * symmetrizedKernel N L a γ Y Z =
        c * c * ∑ π, ∑ σ, F π σ Y := by
    unfold symmetrizedKernel F
    dsimp only [c]
    rw [mul_mul_mul_comm, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  rw [show (fun Y => symmetrizedKernel N L a β X Y * symmetrizedKernel N L a γ Y Z) =
    (fun Y => c * c * ∑ π, ∑ σ, F π σ Y) from funext hexpand]
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun π _ =>
    Finset.measurable_sum _ fun σ _ => hm π σ)]
  rw [lintegral_finsetSum _ (fun π _ => Finset.measurable_sum _ fun σ _ => hm π σ)]
  simp_rw [lintegral_finsetSum _ (fun σ _ => hm _ σ)]
  have hp (π : Equiv.Perm (Fin N)) :
      (∑ σ, ∫⁻ Y in allowed N L a, F π σ Y ∂torusLebesgue N L) =
        ∑ σ : Equiv.Perm (Fin N), killedKernel N L a (addDuration β γ) X (fun i => Z (σ i)) := by
    have he : (∑ σ : Equiv.Perm (Fin N), killedKernel N L a (addDuration β γ) X
        (fun i => Z ((σ * π) i))) =
        ∑ σ : Equiv.Perm (Fin N), killedKernel N L a (addDuration β γ) X (fun i => Z (σ i)) :=
      Equiv.sum_comp (Equiv.mulRight π)
        (fun σ => killedKernel N L a (addDuration β γ) X (fun i => Z (σ i)))
    calc
      _ = ∑ σ : Equiv.Perm (Fin N), killedKernel N L a (addDuration β γ) X
          (fun i => Z (σ (π i))) := by
        apply Finset.sum_congr rfl
        intro σ _
        exact permuted_kernel_split hj hr hd hb hk hs N L a β γ X Z hX hZ π σ
      _ = _ := he
  simp_rw [hp]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_fin]
  change c * c * ((N.factorial : ℝ≥0∞) * _) = c * _
  rw [mul_assoc c c, ← mul_assoc c (N.factorial : ℝ≥0∞),
    ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero N)
      (by simp), one_mul]

end SFLean.Full.W.PATH024
