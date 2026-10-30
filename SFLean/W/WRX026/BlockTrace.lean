module

public import SFLean.W.WRX026.Spectral
public import SFLean.W.WRX026.Matrices

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators ComplexConjugate

namespace SFLean.Full.W.WRX026
open SFLean.Full.Operators SFLean.Full.Response SFLean.Full.Defs

variable {N : ℕ} {L : Length} {a : ℝ}

theorem blockScalar_eq (B : EnergyBlocks N L a) (k : ℕ)
    (c : Fin (B.size k) → ℂ) :
    blockScalar B k c = ∑ i, c i • scalar (B.vector k i) := by
  change (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => TorusL2 N L) none)
    (∑ i, c i • B.vector k i) = _
  simp only [map_sum, map_smul]
  rfl

theorem blockScalar_smul (B : EnergyBlocks N L a) (k : ℕ)
    (c : Fin (B.size k) → ℂ) (z : ℂ) :
    blockScalar B k (z • c) = z • blockScalar B k c := by
  simp only [blockScalar_eq, Pi.smul_apply, Finset.smul_sum, smul_smul, smul_eq_mul]

theorem block_core_eigenvector (B : EnergyBlocks N L a) (hcore : BlockOperatorCore B)
    (ϑ : R3) (k : ℕ) (c : Fin (B.size k) → ℂ) (ev : ℝ)
    (hc : (blockHamiltonian B k ϑ).mulVec c = (ev : ℂ) • c)
    (f : torusSpace N L a) (hf : (f : TorusL2 N L) = blockScalar B k c) :
    (f, (ev : ℂ) • f) ∈ weakGraph (torusFormDomain N L a) (twistedPair ϑ) := by
  classical
  rw [hcore ϑ]
  apply subset_closure
  refine ⟨{k}, Function.update (fun j => (0 : Fin (B.size j) → ℂ)) k c, ?_, ?_⟩
  · simpa only [Finset.sum_singleton, Function.update_self] using hf
  · simpa only [Finset.sum_singleton, Function.update_self, hc,
      blockScalar_smul, Submodule.coe_smul] using congrArg (fun x => (ev : ℂ) • x) hf

theorem twistedPair_symm (ϑ : R3) (u v : TorusJet N L) :
    twistedPair ϑ u v = conj (twistedPair ϑ v u) := by
  simp only [twistedPair, map_sum, inner_conj_symm]

theorem BlockHeatTraceStatement_holds : SFLean.Full.Response.BlockHeatTraceStatement := by
  classical
  intro hspec hheat htrace hdiag N hN L a T ha hne B hB hH hcore ϑ
  choose Q p hQ hQ' hp using fun k => hdiag (B.size k) (B.momentum k)
    (hH.1 k) (hH.2 k)
  let v : (Σ k, Fin (B.size k)) → TorusL2 N L :=
    fun i => scalar (B.vector i.1 i.2)
  have hv : Orthonormal ℂ v := hB.2.2.2.1
  have hspan : (Submodule.span ℂ (range (rotate v Q))).topologicalClosure =
      torusSpace N L a := by
    rw [rotate_span v Q hQ']
    exact hB.2.2.2.2.1
  obtain ⟨e, he⟩ := complete_family_basis (torusSpace N L a) (rotate v Q)
    (rotate_orthonormal v hv Q hQ) hspan
  let E : (Σ k, Fin (B.size k)) → ℝ := fun i =>
    B.energy i.1 + N * ‖ϑ‖ ^ 2 / L.val ^ 2 +
      2 / L.val * momentumValue B i.1 (p i.1) ϑ i.2
  have hgraph (i : Σ k, Fin (B.size k)) :
      (e i, (E i : ℂ) • e i) ∈ weakGraph (torusFormDomain N L a) (twistedPair ϑ) := by
    apply block_core_eigenvector B hcore ϑ i.1 (fun j => Q i.1 j i.2) (E i)
    · exact diagonal_column (Q i.1) _ (hQ' i.1) _
        (hamiltonian_diagonal B i.1 (Q i.1) (p i.1) (hQ i.1) (hp i.1) ϑ) i.2
    · rw [he, blockScalar_eq]
      rfl
  have hu := hspec N hN L a ha hne ϑ
  have hfinite := (hheat N hN L a ha hne ϑ T.val⁻¹ (inv_pos.mpr T.property)).2.1
  have haction (i : Σ k, Fin (B.size k)) :
      heatOperator (torusFormDomain N L a) (twisted ϑ) (twistedPair ϑ) T.val⁻¹
        (e i : TorusL2 N L) = (Real.exp (-T.val⁻¹ * E i) : ℂ) • (e i : TorusL2 N L) :=
    heat_weak_eigenvector _ _ _ hu (twistedPair_symm ϑ) _ hfinite (e i) (E i) (hgraph i)
  have hflat : HasSum (fun i => Real.exp (-T.val⁻¹ * E i))
      (torusPartition N L a T ϑ).toReal := by
    have ht := htrace N L _ _ _ hu T.val⁻¹ (inv_pos.mpr T.property) hfinite _ e
    refine ht.congr_fun ?_
    intro i
    rw [haction, inner_smul_right]
    simp only [← Submodule.coe_inner, orthonormal_iff_ite.mp e.orthonormal,
      ite_true, mul_one, Complex.ofReal_re]
  have hgroup : HasSum (fun k => ∑ i : Fin (B.size k),
      Real.exp (-T.val⁻¹ * E ⟨k, i⟩)) (torusPartition N L a T ϑ).toReal := by
    simpa only [tsum_fintype] using hflat.sigma
      (fun k => (hasSum_fintype (fun i : Fin (B.size k) =>
        Real.exp (-T.val⁻¹ * E ⟨k, i⟩))))
  let G : ℝ := Real.exp (-T.val⁻¹ * N * ‖ϑ‖ ^ 2 / L.val ^ 2)
  have hG : G ≠ 0 := (Real.exp_pos _).ne'
  have hterms (k : ℕ) :
      (G : ℂ) * blockTraceTerm B (inverseTemperature T) ϑ k =
        ((∑ i : Fin (B.size k), Real.exp (-T.val⁻¹ * E ⟨k, i⟩) : ℝ) : ℂ) := by
    rw [block_trace_diagonal B k (Q k) (p k) (hQ k) (hQ' k) (hp k), Finset.mul_sum,
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    dsimp [G, E, inverseTemperature]
    ring
  have hcgroup := hgroup.mapL Complex.ofRealCLM
  have hscaled : HasSum (fun k => (G : ℂ) * blockTraceTerm B (inverseTemperature T) ϑ k)
      ((torusPartition N L a T ϑ).toReal : ℂ) := hcgroup.congr_fun hterms
  have hs : Summable (blockTraceTerm B (inverseTemperature T) ϑ) := by
    exact (summable_mul_left_iff (Complex.ofReal_ne_zero.mpr hG)).mp hscaled.summable
  refine ⟨hs, ?_⟩
  change ((torusPartition N L a T ϑ).toReal : ℂ) = (G : ℂ) * ∑' k,
    blockTraceTerm B (inverseTemperature T) ϑ k
  rw [← hs.tsum_mul_left, hscaled.tsum_eq]

end SFLean.Full.W.WRX026
