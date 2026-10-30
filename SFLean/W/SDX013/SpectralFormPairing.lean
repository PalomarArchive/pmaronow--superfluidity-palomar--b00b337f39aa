module

public import SFLean.Full.Thermal.Sandwich.Evolution
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section
set_option autoImplicit false
open scoped BigOperators Topology

namespace SFLean.Full.W.SDX013

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator-domain condition gives convergence of the generator expansion. -/
theorem generatorSummable (K : Hamiltonian H I) (g : H)
    (hg : g ∈ operatorDomain K) :
    Summable (fun i => ((K.energy i : ℂ) * inner ℂ (K.basis i) g) • K.basis i) := by
  have hc : Summable (fun i => ‖(K.energy i : ℂ) * inner ℂ (K.basis i) g‖ ^ 2) := by
    simpa only [operatorDomain, Set.mem_ofPred_eq, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs] using hg
  exact (K.basis.orthonormal.orthogonalFamily.summable_iff_norm_sq_summable _).2 hc

/-- Pairing the generator expansion with a fixed vector preserves its sum. -/
theorem spectralPairingHasSum (K : Hamiltonian H I) (f g : H)
    (hg : g ∈ operatorDomain K) :
    HasSum (fun i => (K.energy i : ℂ) * star (inner ℂ (K.basis i) f) *
      inner ℂ (K.basis i) g) (inner ℂ f (generator K g)) := by
  simpa only [innerSL_apply_apply, inner_smul_right, RCLike.star_def, inner_conj_symm,
    mul_comm, mul_left_comm, mul_assoc, generator] using
    (generatorSummable K g hg).hasSum.mapL (innerSL ℂ f)

theorem SpectralFormPairingStatement_holds (K : Hamiltonian H I) :
    SFLean.Full.Thermal.Sandwich.SpectralFormPairingStatement K := by
  intro _ f _ g hg
  have hs := spectralPairingHasSum K f g hg
  exact ⟨hs.summable, hs.tsum_eq.symm⟩

end SFLean.Full.W.SDX013
