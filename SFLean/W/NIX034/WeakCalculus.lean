module

public import SFLean.Full.Normal.WeakFoundationNodes
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX034

open SFLean.Full.Operators SFLean.Full.Normal

theorem circle_law_eq (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  unfold circleLaw realLebesgue
  rw [OrthonormalBasis.addHaar_eq_volume, Measure.restrict_congr_set Ico_ae_eq_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torus_law_eq (n : ℕ) (L : Length) :
    torusLaw n L = (MeasureSpace.volume : Measure (Configuration n L)) := by
  simp only [torusLaw, circle_law_eq, ← volume_pi]

theorem weak_gradient_const (n : ℕ) (L : Length) (c : ℂ) :
    HasWeakGradient n L (fun _ => c) (fun _ => 0) := by
  constructor
  · rw [torus_law_eq]
    exact memLp_const c
  intro τ hτ p
  have hd : Integrable (torusDerivative n L τ p) (torusLaw n L) := by
    rw [torus_law_eq]
    exact integrableOn_univ.mp
      ((OAI.HardSphere.continuous_coordDerivative hτ p).continuousOn.integrableOn_compact
        isCompact_univ)
  have hz : (fun Z => (0 : TorusL2 n L) Z * τ Z) =ᵐ[torusLaw n L]
      (fun _ => (0 : ℂ)) := by
    filter_upwards [Lp.coeFn_zero ℂ 2 (torusLaw n L)] with Z hZ
    change (0 : TorusL2 n L) Z = 0 at hZ
    rw [hZ, zero_mul]
  refine ⟨hd.const_mul c, (integrable_zero _ ℂ _).congr hz.symm, ?_⟩
  rw [integral_const_mul, integral_congr_ae hz, integral_zero, neg_zero]
  have he : (∫ Z, torusDerivative n L τ p Z ∂torusLaw n L) = 0 := by
    rw [torus_law_eq]
    exact OAI.HardSphere.integral_coordDerivative hτ p
  rw [he, mul_zero]

theorem weak_gradient_const_mul {n : ℕ} {L : Length}
    {f : Configuration n L → ℂ} {g : Direction n → TorusL2 n L}
    (hg : HasWeakGradient n L f g) (c : ℂ) :
    HasWeakGradient n L (fun Z => c * f Z) (fun p => c • g p) := by
  refine ⟨hg.1.const_mul c, ?_⟩
  intro τ hτ p
  obtain ⟨hi, hj, he⟩ := hg.2 τ hτ p
  have hae : (fun Z => (c • g p) Z * τ Z) =ᵐ[torusLaw n L]
      (fun Z => c * (g p Z * τ Z)) := by
    filter_upwards [Lp.coeFn_smul c (g p)] with Z hZ
    simp only [hZ, Pi.smul_apply, smul_eq_mul, mul_assoc]
  refine ⟨?_, (hj.const_mul c).congr hae.symm, ?_⟩
  · simpa only [mul_assoc] using hi.const_mul c
  calc
    (∫ Z, c * f Z * torusDerivative n L τ p Z ∂torusLaw n L) =
        c * ∫ Z, f Z * torusDerivative n L τ p Z ∂torusLaw n L := by
      simp only [mul_assoc, integral_const_mul]
    _ = -(c * ∫ Z, g p Z * τ Z ∂torusLaw n L) := by rw [he, mul_neg]
    _ = -(∫ Z, (c • g p) Z * τ Z ∂torusLaw n L) := by
      rw [integral_congr_ae hae, integral_const_mul]

theorem finite_minimum_lipschitz {α ι : Type*} [PseudoMetricSpace α]
    [Fintype ι] [Nonempty ι] (f : ι → α → ℝ) (K : ι → ℝ≥0)
    (hf : ∀ i, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i, K i) (fun x => sInf (Set.range (fun i => f i x))) := by
  classical
  apply LipschitzWith.of_le_add_mul (∑ i, K i)
  intro x y
  obtain ⟨i, hi⟩ := Set.mem_range.mp
    ((Set.finite_range (fun i => f i y)).isCompact.sInf_mem (Set.range_nonempty _))
  have hK : (K i : ℝ) ≤ ↑(∑ j, K j) := by
    exact_mod_cast Finset.single_le_sum (fun j _ => (bot_le : 0 ≤ K j))
      (Finset.mem_univ i)
  calc
    sInf (Set.range (fun j => f j x)) ≤ f i x :=
      csInf_le (Set.finite_range _).bddBelow ⟨i, rfl⟩
    _ ≤ f i y + K i * dist x y := (hf i).le_add_mul x y
    _ ≤ sInf (Set.range (fun j => f j y)) + ↑(∑ j, K j) * dist x y := by
      rw [hi]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hK
        (dist_nonneg : 0 ≤ dist x y))

end SFLean.Full.W.NIX034
