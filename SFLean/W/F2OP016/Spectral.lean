module

public import SFLean.Full.Fix2.OP.Response
public import SFLean.W.WRX029.BlockSpectrum
public import SFLean.W.WRX026.Spectral

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2OP016

open SFLean.Full.Operators SFLean.Full.Defs SFLean.Full.Response

variable {N : ℕ} {L : Length} {a : ℝ}

theorem block_heat_summable (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (t : ℝ) (hf : heatSum scalar (torusFormDomain N L a) kinetic t ≠ ⊤) :
    Summable (fun i : Σ k, Fin (B.size k) => Real.exp (-t * B.energy i.1)) := by
  obtain ⟨e, he⟩ := WRX029.block_minmax_enumeration B hB
  apply e.summable_iff.mp
  have hlevels : finiteLevels scalar (torusFormDomain N L a) kinetic := by
    intro k
    rw [he k]
    simp
  convert Operators.Fix.Reuse.OPW046.heat_weights_summable _ _ hlevels t hf using 1
  funext k
  rw [he k, EReal.toReal_coe]
  rfl

theorem block_heat_sum (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (t : ℝ) :
    heatSum scalar (torusFormDomain N L a) kinetic t =
      ∑' i : Σ k, Fin (B.size k), ENNReal.ofReal (Real.exp (-t * B.energy i.1)) := by
  obtain ⟨e, he⟩ := WRX029.block_minmax_enumeration B hB
  rw [← e.tsum_eq]
  apply tsum_congr
  intro n
  simp [heatWeight, he n]

theorem block_heat_sum_real (B : EnergyBlocks N L a) (hB : SpectralBlocks B) (t : ℝ)
    (hf : heatSum scalar (torusFormDomain N L a) kinetic t ≠ ⊤) :
    (heatSum scalar (torusFormDomain N L a) kinetic t).toReal =
      ∑' i : Σ k, Fin (B.size k), Real.exp (-t * B.energy i.1) := by
  have hs := block_heat_summable B hB t hf
  rw [block_heat_sum B hB t,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) hs,
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => Real.exp_nonneg _))]

theorem block_vector_physical (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (i : Σ k, Fin (B.size k)) :
    scalar (B.vector i.1 i.2) ∈ torusSpace N L a := by
  change scalar (B.vector i.1 i.2) ∈ physicalSpace (torusFormDomain N L a)
  rw [← hB.2.2.2.2.1]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)

theorem block_heat_action (B : EnergyBlocks N L a) (hB : SpectralBlocks B)
    (hspec : ∃ u, IsMinmaxEigenfamily (torusFormDomain N L a) kinetic kineticPair u)
    (t : ℝ) (hf : heatSum scalar (torusFormDomain N L a) kinetic t ≠ ⊤)
    (i : Σ k, Fin (B.size k)) :
    heatOperator (torusFormDomain N L a) kinetic kineticPair t
        (scalar (B.vector i.1 i.2)) =
      (Real.exp (-t * B.energy i.1) : ℂ) • scalar (B.vector i.1 i.2) := by
  let f : torusSpace N L a := ⟨scalar (B.vector i.1 i.2), block_vector_physical B hB i⟩
  apply WRX026.heat_weak_eigenvector _ _ _ hspec
    (fun u v => by simp [kineticPair, inner_conj_symm]) t hf f
  refine ⟨B.vector i.1 i.2, hB.2.2.1 _ _, rfl, ?_⟩
  intro v hv
  simpa only [Submodule.coe_smul, inner_smul_right] using
    WRX029.block_vector_equation B hB i.1 i.2 v hv

end SFLean.Full.W.F2OP016
