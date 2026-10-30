module

public import SFLean.Full.Response.MomentumNodes
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Recover total weak momentum from the coordinates of a closed energy block. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped ENNReal Topology BigOperators
open SFLean.Full.Defs SFLean.Full.Operators SFLean.Full.Response

namespace SFLean.Full.W.WRX019

theorem derivative_mem_closedSubmodule
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedSpace ℝ H]
    [IsScalarTower ℝ ℂ H] (S : Submodule ℂ H) (hS : IsClosed (S : Set H))
    {f : ℝ → H} {d : H} (hd : HasDerivAt f d 0) (hf : ∀ t, f t ∈ S) :
    d ∈ S := by
  apply hS.mem_of_tendsto hd.tendsto_slope_zero
  exact Filter.Eventually.of_forall fun t =>
    (S.restrictScalars ℝ).smul_mem t⁻¹ (S.sub_mem (hf (0 + t)) (hf 0))

variable {N : ℕ} {L : Length} {a : ℝ}

theorem blockScalar_eq_sum (B : EnergyBlocks N L a) (k : ℕ)
    (c : Fin (B.size k) → ℂ) :
    blockScalar B k c = ∑ i, c i • scalar (B.vector k i) := by
  simp [blockScalar, blockJet, scalar, WithLp.ofLp_sum]

def blockMap (B : EnergyBlocks N L a) (k : ℕ) :
    (Fin (B.size k) → ℂ) →ₗ[ℂ] TorusL2 N L where
  toFun := blockScalar B k
  map_add' c d := by
    simp [blockScalar_eq_sum, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp [blockScalar_eq_sum, Pi.smul_apply, Finset.smul_sum, mul_smul]

theorem blockRange_closed (B : EnergyBlocks N L a) (k : ℕ) :
    IsClosed ((blockMap B k).range : Set (TorusL2 N L)) :=
  (blockMap B k).range.closed_of_finiteDimensional

theorem scalar_mem_physical {u : TorusJet N L} (hu : u ∈ torusFormDomain N L a) :
    scalar u ∈ physicalSpace (torusFormDomain N L a) :=
  (Submodule.span ℂ (scalar '' torusFormDomain N L a)).le_topologicalClosure
    (Submodule.subset_span ⟨u, hu, rfl⟩)

theorem energyVectors_translate
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L)
    (hU : TranslationCommutes a U) {e : ℝ} {f : TorusL2 N L}
    (hf : f ∈ energyVectors N L a e) (z : R3) :
    U z f ∈ energyVectors N L a e := by
  obtain ⟨u, hu, huf, he⟩ := hf
  let f₀ : torusSpace N L a := ⟨scalar u, scalar_mem_physical hu⟩
  let g₀ : torusSpace N L a := (e : ℂ) • f₀
  have hfg : (f₀, g₀) ∈ weakGraph (torusFormDomain N L a) kineticPair := by
    refine ⟨u, hu, rfl, ?_⟩
    intro v hv
    simpa only [g₀, Submodule.coe_smul, inner_smul_right, f₀, huf] using he v hv
  obtain ⟨f', g', hff, hgg, u', hu', huf', he'⟩ := hU z f₀ g₀ hfg
  have hg' : (g' : TorusL2 N L) = (e : ℂ) • U z f := by
    simpa only [g₀, Submodule.coe_smul, map_smul, f₀, huf] using hgg
  refine ⟨u', hu', huf'.trans ?_, ?_⟩
  · simpa only [f₀, huf] using hff
  · intro v hv
    rw [he' v hv, hg', inner_smul_right]

theorem gradient_blockJet (B : EnergyBlocks N L a) (k : ℕ)
    (c : Fin (B.size k) → ℂ) (p : Direction N) :
    gradient (blockJet B k c) p = ∑ i, c i • gradient (B.vector k i) p := by
  simp [blockJet, gradient, WithLp.ofLp_sum]

theorem blockScalar_single (B : EnergyBlocks N L a) (k : ℕ) (j : Fin (B.size k)) :
    blockScalar B k (Pi.single j 1) = scalar (B.vector k j) := by
  classical
  simp [blockScalar_eq_sum, Pi.single_apply]

theorem block_orthonormal (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ) :
    Orthonormal ℂ (fun i : Fin (B.size k) => scalar (B.vector k i)) := by
  apply hB.2.2.2.1.comp (fun i => Sigma.mk k i)
  intro i j hij
  simpa using hij

theorem block_reconstruction (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (k : ℕ)
    {f : TorusL2 N L} (hf : f ∈ (blockMap B k).range) :
    blockScalar B k (fun i => inner ℂ (scalar (B.vector k i)) f) = f := by
  obtain ⟨c, rfl⟩ := hf
  have hc : (fun i => inner ℂ (scalar (B.vector k i)) (blockScalar B k c)) = c := by
    funext i
    rw [blockScalar_eq_sum]
    exact (block_orthonormal B hB k).inner_right_fintype c i
  change blockScalar B k (fun i => inner ℂ (scalar (B.vector k i)) (blockScalar B k c)) =
    blockScalar B k c
  rw [hc]

theorem momentum_column_reconstruction
    (hs : SobolevTranslationDerivativeStatement)
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (B : EnergyBlocks N L a)
    (hU : IsTranslation U) (hUC : TranslationCommutes a U) (hB : SpectralBlocks B)
    (k : ℕ) (b : Fin 3) (j : Fin (B.size k)) :
    blockScalar B k (fun i => physicalMomentum B k b i j) =
      -Complex.I • ∑ m : Fin N, gradient (B.vector k j) (m, b) := by
  have hrange := hB.2.2.2.2.2.1 k
  have hj : scalar (B.vector k j) ∈ energyVectors N L a (B.energy k) := by
    rw [← hrange]
    exact ⟨Pi.single j 1, blockScalar_single B k j⟩
  have horbit (s : ℝ) :
      U (coordinateVector b s) (scalar (B.vector k j)) ∈ (blockMap B k).range := by
    change U (coordinateVector b s) (scalar (B.vector k j)) ∈ Set.range (blockScalar B k)
    rw [hrange]
    exact energyVectors_translate U hUC hj (coordinateVector b s)
  have hd := hs N L a U hU (B.vector k j) (hB.2.2.1 k j) b
  have hm := derivative_mem_closedSubmodule (blockMap B k).range (blockRange_closed B k) hd horbit
  have hp : -Complex.I • ∑ m : Fin N, gradient (B.vector k j) (m, b) ∈
      (blockMap B k).range := by
    apply (blockMap B k).range.smul_mem
    simpa only [neg_neg] using (blockMap B k).range.neg_mem hm
  exact block_reconstruction B hB k hp

theorem blockScalar_mulVec (B : EnergyBlocks N L a) (k : ℕ)
    (M : Matrix (Fin (B.size k)) (Fin (B.size k)) ℂ) (c : Fin (B.size k) → ℂ) :
    blockScalar B k (M.mulVec c) =
      ∑ j, c j • blockScalar B k (fun i => M i j) := by
  simp only [blockScalar_eq_sum, Matrix.mulVec, dotProduct, Finset.sum_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

theorem DerivativeBlockReconstructionStatement_holds :
    SFLean.Full.Response.DerivativeBlockReconstructionStatement := by
  intro hs N L a U B hU hUC hB k b c
  change Fin (B.size k) → ℂ at c
  change blockScalar B k ((physicalMomentum B k b).mulVec c) =
    -Complex.I • ∑ m : Fin N, gradient (blockJet B k c) (m, b)
  rw [blockScalar_mulVec]
  simp_rw [momentum_column_reconstruction hs U B hU hUC hB]
  simp only [gradient_blockJet, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

end SFLean.Full.W.WRX019
