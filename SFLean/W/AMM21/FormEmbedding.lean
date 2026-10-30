module

public import SFLean.W.AMM21.RangeForm
public import SFLean.W.AMM21.CompactDiagonal
public import SFLean.W.SDX016.Regularity

@[expose] public section

noncomputable section
open Set Filter
open scoped BigOperators Topology

namespace SFLean.Full.W.AMM21
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Entropy.Vendor.QuantumTrace

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def shiftedHamiltonian (K : Hamiltonian H I) (c : ℝ) : Hamiltonian H I :=
  ⟨K.basis, fun i => K.energy i + c⟩

theorem shifted_domain (K : Hamiltonian H I) (c : ℝ) :
    formDomain (shiftedHamiltonian K c) = formDomain K := by
  exact SDX016.same_basis_formDomain K _ |c| (fun i => by simp)

theorem shifted_pair (K : Hamiltonian H I) (c : ℝ) (f g : H)
    (hf : f ∈ formDomain K) (hg : g ∈ formDomain K) :
    formPair (shiftedHamiltonian K c) f g = formPair K f g + (c : ℂ) * inner ℂ f g := by
  have hbase := (SDX016.formPair_summable K f g hf hg).hasSum
  have hinner := (K.basis.hasSum_inner_mul_inner f g).mul_left (c : ℂ)
  have hs := hbase.add hinner
  change HasSum _ (formPair K f g + (c : ℂ) * inner ℂ f g) at hs
  rw [← hs.tsum_eq]
  apply tsum_congr
  intro i
  simp only [shiftedHamiltonian, Complex.ofReal_add, Complex.star_def, inner_conj_symm]
  ring

/-- The inverse square root of a positive shift identifies the complete form norm. -/
theorem spectral_form_embedding (K : Hamiltonian H I) (hK : HeatRegular K) :
    ∃ (c : ℝ) (T : H →L[ℂ] H), IsCompactOperator T ∧ Function.Injective T ∧
      DenseRange T ∧ formDomain K = range T ∧
      ∀ u v : H, inner ℂ u v = formPair K (T u) (T v) + (c : ℂ) * inner ℂ (T u) (T v) := by
  obtain ⟨B, hB⟩ := hK.1
  let c := 1 - B
  have he (i : I) : 1 ≤ K.energy i + c := by dsimp [c]; linarith [hB i]
  have hepos (i : I) : 0 < K.energy i + c := zero_lt_one.trans_le (he i)
  let p : I → ℝ := fun i => (Real.sqrt (K.energy i + c))⁻¹
  have hp (i : I) : 0 < p i := inv_pos.mpr (Real.sqrt_pos.mpr (hepos i))
  have hpb (i : I) : ‖(p i : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp i)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (he i))
  let T := basisDiagonal K.basis p ⟨1, hpb⟩
  have hTe (i : I) : T (K.basis i) = (p i : ℂ) • K.basis i :=
    basisDiagonal_eigen _ _ _ i
  have hpzero : Tendsto p cofinite (𝓝 0) := by
    apply tendsto_inv_atTop_zero.comp
    apply Real.tendsto_sqrt_atTop.comp
    exact tendsto_atTop_add_const_right _ c (SDX016.heatRegular_energy_tendsto K hK)
  have hspec : singularHamiltonian K.basis p = shiftedHamiltonian K c := by
    dsimp only [singularHamiltonian, shiftedHamiltonian]
    congr 1
    ext i
    dsimp only [p]
    rw [inv_pow, inv_inv, Real.sq_sqrt (hepos i).le]
  have hD : formDomain K = range T := by
    rw [← shifted_domain K c, ← hspec]
    exact singular_domain K.basis K.basis T p hp hTe
  refine ⟨c, T, basisDiagonal_compact _ _ _ hpzero,
    basisDiagonal_injective _ _ _ (fun i => (hp i).ne'),
    basisDiagonal_denseRange _ _ _ (fun i => (hp i).ne'), hD, ?_⟩
  intro u v
  have hu : T u ∈ formDomain K := hD.symm ▸ mem_range_self u
  have hv : T v ∈ formDomain K := hD.symm ▸ mem_range_self v
  rw [← shifted_pair K c _ _ hu hv, ← hspec]
  exact (singular_pair K.basis K.basis T p hp hTe u v).symm

end SFLean.Full.W.AMM21
