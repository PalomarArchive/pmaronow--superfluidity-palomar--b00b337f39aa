module

public import SFLean.W.WRX005.BlockBasics
public import SFLean.Full.Operators.Fix.Reuse.OPW007.TorusInjective
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace SFLean.Full.W.WRX005
open SFLean.Full.Response SFLean.Full.Operators

variable {N : ℕ} {L : Length} {a : ℝ}

theorem inner_twist (x y f g : TorusL2 N L) (q : ℝ) :
    inner ℂ (-Complex.I • x + (q : ℂ) • f) (-Complex.I • y + (q : ℂ) • g) =
      inner ℂ x y + (q : ℂ) * (inner ℂ (-Complex.I • x) g +
        inner ℂ f (-Complex.I • y)) + (q : ℂ)^2 * inner ℂ f g := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  ring_nf
  simp [Complex.I_sq]

theorem twisted_expansion (hs : TotalMomentumSymmetryStatement)
    (v u : TorusJet N L) (hv : v ∈ torusFormDomain N L a)
    (hu : u ∈ torusFormDomain N L a) (ϑ : R3) :
    twistedPair ϑ v u = kineticPair v u +
      ((2 / L.val : ℝ) : ℂ) * ∑ b : Fin 3, (ϑ b : ℂ) *
        inner ℂ (scalar v) (-Complex.I • ∑ j : Fin N, gradient u (j, b)) +
      ((N * ‖ϑ‖^2 / L.val^2 : ℝ) : ℂ) * inner ℂ (scalar v) (scalar u) := by
  have hc (b : Fin 3) :
      (∑ j : Fin N, inner ℂ
        (-Complex.I • gradient v (j,b) + ((ϑ b / L.val : ℝ) : ℂ) • scalar v)
        (-Complex.I • gradient u (j,b) + ((ϑ b / L.val : ℝ) : ℂ) • scalar u)) =
      (∑ j : Fin N, inner ℂ (gradient v (j,b)) (gradient u (j,b))) +
      2 * ((ϑ b / L.val : ℝ) : ℂ) *
        inner ℂ (scalar v) (-Complex.I • ∑ j : Fin N, gradient u (j,b)) +
      (N : ℂ) * ((ϑ b / L.val : ℝ) : ℂ)^2 * inner ℂ (scalar v) (scalar u) := by
    simp_rw [inner_twist]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [← inner_sum, ← sum_inner, ← Finset.smul_sum,
      ← hs N L a u v hu hv b, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  unfold twistedPair kineticPair
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun j b =>
    inner ℂ (gradient v (j,b)) (gradient u (j,b)))]
  simp_rw [hc]
  simp only [Finset.sum_add_distrib]
  congr 1
  · congr 1
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  · rw [EuclideanSpace.real_norm_sq_eq]
    push_cast
    simp only [div_pow, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    ring

theorem block_kinetic (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (k c) (v : TorusJet N L) (hv : v ∈ torusFormDomain N L a) :
    kineticPair v (blockJet B k c) =
      (B.energy k : ℂ) * inner ℂ (scalar v) (blockScalar B k c) := by
  have he : blockScalar B k c ∈ energyVectors N L a (B.energy k) :=
    (hB.2.2.2.2.2.1 k).subset ⟨c, rfl⟩
  obtain ⟨w, hw, hscalar, hweak⟩ := he
  have hu : blockJet B k c ∈ torusFormDomain N L a := blockJet_mem B hB k c
  -- Equality of the scalar representatives determines the weak gradients.
  have hinj := SFLean.Full.Operators.Fix.Reuse.OPW007.TorusScalarInjectiveStatement_holds
  have heq := hinj N L a hw hu hscalar
  simpa only [heq] using hweak v hv

theorem blockHamiltonian_scalar (B : EnergyBlocks N L a) (k : ℕ) (ϑ : R3) (c) :
    blockScalar B k ((blockHamiltonian B k ϑ).mulVec c) =
      ((B.energy k + N * ‖ϑ‖^2 / L.val^2 : ℝ) : ℂ) • blockScalar B k c +
      ((2 / L.val : ℝ) : ℂ) • ∑ b : Fin 3,
        (ϑ b : ℂ) • blockScalar B k ((B.momentum k b).mulVec c) := by
  change blockScalarLM B k _ = _
  simp only [blockHamiltonian, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, map_add, map_smul, blockMomentum, Matrix.sum_mulVec,
    map_sum, blockScalarLM_apply]

theorem TwistedFormExpansionStatement_holds : TwistedFormExpansionStatement := by
  intro hs N L a B hB hD k ϑ c v hv
  unfold MomentumDerivatives at hD
  refine ⟨blockJet_mem B hB k c, ?_⟩
  rw [twisted_expansion hs v (blockJet B k c) hv (blockJet_mem B hB k c),
    block_kinetic B hB k c v hv, blockHamiltonian_scalar]
  simp only [inner_add_right, inner_smul_right, inner_sum, Complex.ofReal_add]
  simp_rw [hD]
  simp only [inner_smul_right, inner_sum, blockScalar]
  ring

end SFLean.Full.W.WRX005
