module

public import SFLean.W.ACAL28.Blocks
public import SFLean.W.ACAL28.Averaging

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL28
open Thermal.Energy Thermal.Spatial THW079

theorem block_sum (n k : ℕ) (F : Equiv.Perm (Fin (n+k)) → ℂ) (c : ℂ)
    (hF : ∀ π, F π = if π ∈ (blockHom n k).range then c else 0) :
    (∑ π, F π) = (Nat.factorial n * Nat.factorial k : ℕ) * c := by
  simp_rw [hF]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype (fun π => π ∈ (blockHom n k).range), blockHom_card]

theorem tensor_scalar_gram (g : Geometry) (r : ℝ) (n k : ℕ)
    (u : Jet g n) (v : Jet g k)
    (hu : u ∈ formDomain g r n univ true) (hv : v ∈ formDomain g r k univ true)
    (S T : Set Point) (hST : Disjoint S T)
    (hs : ∀ᵐ X ∂configLaw g n, u.1 X ≠ 0 → ∀ i, X i ∈ S)
    (ht : ∀ᵐ X ∂configLaw g k, v.1 X ≠ 0 → ∀ i, X i ∈ T) :
    (∑ π : Equiv.Perm (Fin (n+k)), inner ℂ (tensorJet g n k u v).1
      (permutationCLM g π (tensorJet g n k u v).1)) =
      (Nat.factorial n * Nat.factorial k : ℕ) *
        inner ℂ (tensorJet g n k u v).1 (tensorJet g n k u v).1 := by
  apply block_sum
  intro π
  split_ifs with hπ
  · rw [show permutationCLM g π (tensorJet g n k u v).1 =
      (tensorJet g n k u v).1 from tensor_block_invariant g r n k u v hu hv π hπ]
  · exact inner_zero_of_supported (blockRegion_disjoint n k hST π hπ)
      (tensor_supported g n k S T u.1 v.1 hs ht)
      (permutation_supported g π (tensor_supported g n k S T u.1 v.1 hs ht))

theorem tensor_jet_block_invariant (g : Geometry) (r : ℝ) (n k : ℕ)
    (u : Jet g n) (v : Jet g k)
    (hu : u ∈ formDomain g r n univ true) (hv : v ∈ formDomain g r k univ true)
    (hw : tensorJet g n k u v ∈ formDomain g r (n+k) univ false)
    (π : Equiv.Perm (Fin (n+k))) (hπ : π ∈ (blockHom n k).range) :
    permutationJet g π (tensorJet g n k u v) = tensorJet g n k u v := by
  exact form_jet_ext (permutationJet_domain g r (n+k) π hw) hw
    (tensor_block_invariant g r n k u v hu hv π hπ)

theorem tensor_kinetic_gram (g : Geometry) (r : ℝ) (n k : ℕ)
    (u : Jet g n) (v : Jet g k)
    (hu : u ∈ formDomain g r n univ true) (hv : v ∈ formDomain g r k univ true)
    (hw : tensorJet g n k u v ∈ formDomain g r (n+k) univ false)
    (S T : Set Point) (hS : IsClosed S) (hT : IsClosed T) (hST : Disjoint S T)
    (hs : ∀ᵐ X ∂configLaw g n, u.1 X ≠ 0 → ∀ i, X i ∈ S)
    (ht : ∀ᵐ X ∂configLaw g k, v.1 X ≠ 0 → ∀ i, X i ∈ T) :
    (∑ π : Equiv.Perm (Fin (n+k)), kineticInner (tensorJet g n k u v)
      (permutationJet g π (tensorJet g n k u v))) =
      (Nat.factorial n * Nat.factorial k : ℕ) *
        kineticInner (tensorJet g n k u v) (tensorJet g n k u v) := by
  apply block_sum
  intro π
  split_ifs with hπ
  · rw [tensor_jet_block_invariant g r n k u v hu hv hw π hπ]
  · have hclosed : IsClosed ((permuteConfig π) ⁻¹' blockRegion n k S T) := by
      apply (blockRegion_closed n k hS hT).preimage
      unfold permuteConfig
      fun_prop
    exact kineticInner_zero_of_supported hw (permutationJet_domain g r (n+k) π hw)
      (blockRegion_closed n k hS hT) hclosed (blockRegion_disjoint n k hST π hπ)
      (tensor_supported g n k S T u.1 v.1 hs ht)
      (permutation_supported g π (tensor_supported g n k S T u.1 v.1 hs ht))

def fillingSymJet (g : Geometry) (n k : ℕ) (w : Jet g (n+k)) : Jet g (n+k) :=
  (fillingCoefficient n k : ℂ) • sumPermutationJet g (n+k) w

theorem fillingSymJet_domain (g : Geometry) (r : ℝ) (n k : ℕ)
    {w : Jet g (n+k)} (hw : w ∈ formDomain g r (n+k) univ false) :
    fillingSymJet g n k w ∈ formDomain g r (n+k) univ true :=
  (THW019.formSubmodule g r (n+k) univ true).smul_mem _
    (sumPermutationJet_domain g r (n+k) hw)

theorem fillingSymJet_tensor_fst (g : Geometry) (n k : ℕ)
    (u : Jet g n) (v : Jet g k) :
    (fillingSymJet g n k (tensorJet g n k u v)).1 = fillingMap g n k v.1 u.1 := by
  rw [fillingMap_apply]
  change (fillingCoefficient n k : ℂ) • (sumPermutationJet g (n+k) _).1 = _
  rw [sumPermutationJet_fst]
  rfl

theorem fillingSymJet_norm (g : Geometry) (r : ℝ) (n k : ℕ)
    (u : Jet g n) (v : Jet g k)
    (hu : u ∈ formDomain g r n univ true) (hv : v ∈ formDomain g r k univ true)
    (S T : Set Point) (hST : Disjoint S T)
    (hs : ∀ᵐ X ∂configLaw g n, u.1 X ≠ 0 → ∀ i, X i ∈ S)
    (ht : ∀ᵐ X ∂configLaw g k, v.1 X ≠ 0 → ∀ i, X i ∈ T) :
    ‖(fillingSymJet g n k (tensorJet g n k u v)).1‖ =
      ‖u.1‖ * ‖v.1‖ := by
  let w := tensorJet g n k u v
  have hgram := tensor_scalar_gram g r n k u v hu hv S T hST hs ht
  have hnorm := sumPermutationJet_norm_sq g (n+k) w
  rw [hgram] at hnorm
  have hself : (inner ℂ (tensorJet g n k u v).1 (tensorJet g n k u v).1).re =
      ‖w.1‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, hself] at hnorm
  have heq : ‖(fillingSymJet g n k w).1‖^2 = ‖w.1‖^2 := by
    change ‖(fillingCoefficient n k : ℂ) • (sumPermutationJet g (n+k) w).1‖^2 = _
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hnorm]
    have hc := fillingCoefficient_normalization n k
    push_cast
    calc
      _ = (fillingCoefficient n k^2 * (Nat.factorial (n+k) : ℝ) *
        (Nat.factorial n : ℝ) * (Nat.factorial k : ℝ)) * ‖w.1‖^2 := by ring
      _ = _ := by rw [hc, one_mul]
  have hn : ‖(fillingSymJet g n k w).1‖ = ‖w.1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp heq
  exact hn.trans (norm_tensorConfig g n k v.1 u.1)

theorem fillingSymJet_kinetic (g : Geometry) (r : ℝ) (n k : ℕ)
    (u : Jet g n) (v : Jet g k)
    (hu : u ∈ formDomain g r n univ true) (hv : v ∈ formDomain g r k univ true)
    (hw : tensorJet g n k u v ∈ formDomain g r (n+k) univ false)
    (S T : Set Point) (hS : IsClosed S) (hT : IsClosed T) (hST : Disjoint S T)
    (hs : ∀ᵐ X ∂configLaw g n, u.1 X ≠ 0 → ∀ i, X i ∈ S)
    (ht : ∀ᵐ X ∂configLaw g k, v.1 X ≠ 0 → ∀ i, X i ∈ T) :
    kinetic (fillingSymJet g n k (tensorJet g n k u v)) =
      kinetic u * ‖v.1‖^2 + kinetic v * ‖u.1‖^2 := by
  let w := tensorJet g n k u v
  have hgram := tensor_kinetic_gram g r n k u v hu hv hw S T hS hT hST hs ht
  have hkin := sumPermutationJet_kinetic g (n+k) w
  rw [hgram] at hkin
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero, kineticInner_self] at hkin
  change kinetic ((fillingCoefficient n k : ℂ) • sumPermutationJet g (n+k) w) = _
  rw [kinetic_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs, hkin]
  have hc := fillingCoefficient_normalization n k
  rw [← kinetic_tensorJet g n k u v]
  push_cast
  calc
    _ = (fillingCoefficient n k^2 * (Nat.factorial (n+k) : ℝ) *
      (Nat.factorial n : ℝ) * (Nat.factorial k : ℝ)) * kinetic w := by ring
    _ = _ := by rw [hc, one_mul]

end SFLean.Full.W.ACAL28
