module

public import SFLean.W.SDX035.Basis
public import SFLean.Full.Thermal.Sandwich.OperatorAdapters
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section
open scoped BigOperators
open SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.SDX035

section Form
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem formPair_summable (K : Hamiltonian H I) {f g : H}
    (hf : f ∈ formDomain K) (hg : g ∈ formDomain K) :
    Summable (fun i => (K.energy i : ℂ) * star (inner ℂ (K.basis i) f) *
      inner ℂ (K.basis i) g) := by
  apply Summable.of_norm
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hf.add hg)
  intro i
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star]
  have h : ‖inner ℂ (K.basis i) f‖ * ‖inner ℂ (K.basis i) g‖ ≤
      ‖inner ℂ (K.basis i) f‖ ^ 2 + ‖inner ℂ (K.basis i) g‖ ^ 2 := by
    nlinarith [sq_nonneg (‖inner ℂ (K.basis i) f‖ - ‖inner ℂ (K.basis i) g‖)]
  simpa only [mul_add, mul_assoc] using mul_le_mul_of_nonneg_left h (abs_nonneg (K.energy i))

end Form

section FiniteSum
variable {S : Type*} [Fintype S] {E : S → Type*} {J : S → Type*}
  [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)]
  [∀ s, CompleteSpace (E s)]

def finiteSumHamiltonian (K : ∀ s, Hamiltonian (E s) (J s)) :
    Hamiltonian (PiLp 2 E) (Σ s, J s) where
  basis := finiteSumBasis (fun s => (K s).basis)
  energy j := (K j.1).energy j.2

theorem finiteSumHamiltonian_domain (K : ∀ s, Hamiltonian (E s) (J s))
    (f : PiLp 2 E) :
    f ∈ formDomain (finiteSumHamiltonian K) ↔ ∀ s, f s ∈ formDomain (K s) := by
  simp only [formDomain, Set.mem_ofPred_eq, finiteSumHamiltonian, finiteSumBasis_inner]
  rw [summable_sigma_of_nonneg (fun j => mul_nonneg (abs_nonneg _) (sq_nonneg _))]
  exact and_iff_left (hasSum_fintype _).summable

theorem finiteSumHamiltonian_pair (K : ∀ s, Hamiltonian (E s) (J s))
    {f g : PiLp 2 E} (hf : f ∈ formDomain (finiteSumHamiltonian K))
    (hg : g ∈ formDomain (finiteSumHamiltonian K)) :
    formPair (finiteSumHamiltonian K) f g = ∑ s, formPair (K s) (f s) (g s) := by
  unfold formPair
  rw [(formPair_summable (finiteSumHamiltonian K) hf hg).tsum_sigma, tsum_fintype]
  simp only [finiteSumHamiltonian, finiteSumBasis_inner]

theorem finiteSumHamiltonian_heatRegular (K : ∀ s, Hamiltonian (E s) (J s))
    (hK : ∀ s, HeatRegular (K s)) : HeatRegular (finiteSumHamiltonian K) := by
  classical
  choose a ha using fun s => (hK s).1
  obtain ⟨a₀, ha₀⟩ := (Set.finite_range a).bddBelow
  constructor
  · refine ⟨a₀, fun j => ?_⟩
    exact (ha₀ (Set.mem_range_self j.1)).trans (ha j.1 j.2)
  · intro t ht
    exact (summable_sigma_of_nonneg (fun j => (Real.exp_pos _).le)).mpr
      ⟨fun s => (hK s).2 t ht, (hasSum_fintype _).summable⟩

end FiniteSum

theorem FiniteColorOperatorRealizationStatement_holds
    {X : Type*} [MeasurableSpace X] {N C : ℕ} (B : ColorGeometry X N C)
    {J : Assignment N C → Type*}
    (K : ∀ σ, Hamiltonian (MeasureTheory.Lp ℂ 2
      (B.law.restrict (colorAllowed B σ))) (J σ)) :
    SFLean.Full.Thermal.Sandwich.FiniteColorOperatorRealizationStatement B K := by
  intro hK
  refine ⟨finiteSumHamiltonian K, ?_, finiteSumHamiltonian_heatRegular K hK⟩
  exact ⟨finiteSumHamiltonian_domain K,
    fun _ hf _ hg => finiteSumHamiltonian_pair K hf hg⟩

end SFLean.Full.W.SDX035
