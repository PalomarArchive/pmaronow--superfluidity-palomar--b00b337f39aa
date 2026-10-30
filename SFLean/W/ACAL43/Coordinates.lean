module

public import SFLean.W.ACAL43.Reference
public import SFLean.W.THX002.StateEntropy
public import SFLean.W.ENW007.PowerTrace

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators Topology ComplexOrder

namespace SFLean.Full.W.ACAL43
open SFLean.Full.Entropy
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL43

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def synthesis {v : ℕ → E} (hv : Orthonormal ℂ v) : Hilbert ℕ →ₗᵢ[ℂ] E :=
  hv.orthogonalFamily.linearIsometry

theorem synthesis_basis {v : ℕ → E} (hv : Orthonormal ℂ v) (i : ℕ) :
    synthesis hv (coordinateBasis ℕ i) = v i := by
  rw [← HilbertBasis.repr_symm_single]
  simp only [coordinateBasis]
  exact (hv.orthogonalFamily.linearIsometry_apply_single (i := i) (1 : ℂ)).trans (by simp)

theorem synthesis_range {v : ℕ → E} (hv : Orthonormal ℂ v) :
    LinearMap.range (synthesis hv).toLinearMap =
      (Submodule.span ℂ (range v)).topologicalClosure := by
  rw [synthesis, OrthogonalFamily.range_linearIsometry]
  congr 1
  simp [← LinearMap.span_singleton_eq_range, ← Submodule.span_iUnion]

theorem analysis_norm_of_range (V : Hilbert ℕ →ₗᵢ[ℂ] E) {x : E}
    (hx : x ∈ LinearMap.range V.toLinearMap) :
    ‖V.toContinuousLinearMap.adjoint x‖ = ‖x‖ := by
  obtain ⟨y, rfl⟩ := hx
  have he : V.toContinuousLinearMap.adjoint (V y) = y :=
    congrArg (fun T : Hilbert ℕ →L[ℂ] Hilbert ℕ => T y) V.adjoint_comp_self
  simpa only [LinearIsometry.coe_toLinearMap] using
    (congrArg norm he).trans (V.norm_map y).symm

def analysisStateOperator {g : Geometry} {j : ℕ}
    (V : Hilbert ℕ →ₗᵢ[ℂ] Scalar g j) (σ : State g j) : Operator ℕ :=
  ∑' k, SFLean.Full.W.THW009.weightedRank σ.weight
    (fun k => V.toContinuousLinearMap.adjoint (σ.vector k).1) k

theorem analysisStateOperator_density {g : Geometry} {j : ℕ}
    (V : Hilbert ℕ →ₗᵢ[ℂ] Scalar g j) {σ : State g j}
    (hσ : spectralStateValid σ)
    (hv : ∀ k, 0 < σ.weight k →
      ‖V.toContinuousLinearMap.adjoint (σ.vector k).1‖ = 1) :
    Density (coordinateBasis ℕ) (analysisStateOperator V σ) := by
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp
    (SFLean.Full.W.THW009.weightedRank_positive _ _ hσ.1), ?_⟩
  exact SFLean.Full.W.THW009.weightedRank_trace (coordinateBasis ℕ) _ _ hσ.1 hσ.2.1 hv

theorem analysisStateOperator_pair {g : Geometry} {j : ℕ}
    (V : Hilbert ℕ →ₗᵢ[ℂ] Scalar g j) {σ : State g j}
    (hσ : spectralStateValid σ)
    (hv : ∀ k, 0 < σ.weight k →
      ‖V.toContinuousLinearMap.adjoint (σ.vector k).1‖ = 1)
    (u w : Hilbert ℕ) :
    inner ℂ u (analysisStateOperator V σ w) = statePair σ (V u) (V w) := by
  rw [analysisStateOperator, SFLean.Full.W.THW009.weightedRank_pair _ _
    (SFLean.Full.W.THW009.weightedRank_summable _ _ hσ.1 hσ.2.1.summable hv)]
  apply tsum_congr
  intro k
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  simp only [LinearIsometry.coe_toContinuousLinearMap]

theorem density_spectral_nat {T : Operator ℕ} (hT : Density (coordinateBasis ℕ) T) :
    ∃ (b : HilbertBasis ℕ ℂ (Hilbert ℕ)) (w : ℕ → ℝ), Spectral b T w := by
  classical
  obtain ⟨J, c, u, hu, _, he⟩ :=
    SFLean.Full.Entropy.Vendor.QuantumTrace.exists_positive_eigenbasis
      (coordinateBasis ℕ) hT.1 hT.2
  let := SFLean.Full.W.ENW007.hilbertBasis_index_countable (coordinateBasis ℕ) c
  let := SFLean.Full.W.ENW007.hilbertBasis_index_infinite (coordinateBasis ℕ) c
  let : Encodable J := Encodable.ofCountable J
  let : Denumerable J := Denumerable.ofEncodableOfInfinite J
  let e : ℕ ≃ J := (Denumerable.eqv J).symm
  obtain ⟨b, hb⟩ := SFLean.Full.W.ENW007.hilbertBasis_reindex_nat c e
  exact ⟨b, fun n => u (e n), fun n => hu _, fun n => by rw [hb]; exact he _⟩

theorem state_analysis_norm {g : Geometry} {j : ℕ} {r : ℝ}
    {v : ℕ → Scalar g j} (hv : Orthonormal ℂ v)
    (hc : closure (Submodule.span ℂ (range v) : Set (Scalar g j)) =
      scalarCarrier g r j true)
    {σ : State g j} (hσ : stateValid r univ σ) (k : ℕ) (hk : 0 < σ.weight k) :
    ‖(synthesis hv).toContinuousLinearMap.adjoint (σ.vector k).1‖ = 1 := by
  rw [analysis_norm_of_range, (hσ.2.2.1 k hk).2]
  rw [synthesis_range]
  change (σ.vector k).1 ∈ closure (Submodule.span ℂ (range v) : Set (Scalar g j))
  rw [hc]
  exact subset_closure ⟨σ.vector k, (hσ.2.2.1 k hk).1, rfl⟩

theorem CoordinateSpectralPairStatement_holds : CoordinateSpectralPairStatement := by
  intro p d hp hd τ hτ
  obtain ⟨_, _, hv, hc⟩ := hd.1 p.N hp.2.1 hd.2.2.2.2
    (fun _ => 0) zero_boundedField
  let V := synthesis hv
  have hΓ := (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) zero_boundedField).2.1
  have hτspec : spectralStateValid τ :=
    ⟨hτ.1, hτ.2.1, fun k hk => (hτ.2.2.1 k hk).2, hτ.2.2.2⟩
  have hΓspec : spectralStateValid (gibbs p d p.N (fun _ => 0)) :=
    ⟨hΓ.1, hΓ.2.1, fun k hk => (hΓ.2.2.1 k hk).2, hΓ.2.2.2⟩
  have hτnorm := state_analysis_norm hv hc hτ
  have hΓnorm := state_analysis_norm hv hc hΓ
  let A := analysisStateOperator V τ
  let B := analysisStateOperator V (gibbs p d p.N (fun _ => 0))
  have hA : Density (coordinateBasis ℕ) A :=
    analysisStateOperator_density V hτspec hτnorm
  have hB : Density (coordinateBasis ℕ) B :=
    analysisStateOperator_density V hΓspec hΓnorm
  have hApair (i j : ℕ) : inner ℂ (coordinateBasis ℕ i) (A (coordinateBasis ℕ j)) =
      statePair τ (d.eigenjet p.N (fun _ => 0) i).1
        (d.eigenjet p.N (fun _ => 0) j).1 := by
    rw [analysisStateOperator_pair V hτspec hτnorm, synthesis_basis, synthesis_basis]
  have hBpair (i j : ℕ) : inner ℂ (coordinateBasis ℕ i) (B (coordinateBasis ℕ j)) =
      statePair (gibbs p d p.N (fun _ => 0))
        (d.eigenjet p.N (fun _ => 0) i).1
        (d.eigenjet p.N (fun _ => 0) j).1 := by
    rw [analysisStateOperator_pair V hΓspec hΓnorm, synthesis_basis, synthesis_basis]
  have hBeig : Spectral (coordinateBasis ℕ) B (gibbs p d p.N (fun _ => 0)).weight := by
    refine ⟨hΓ.1, ?_⟩
    intro j
    apply basis_inner_ext (coordinateBasis ℕ)
    intro i
    rw [hBpair, certified_gibbs_pair p d hp hd, inner_smul_right]
    congr 1
    rw [orthonormal_iff_ite.mp hv,
      orthonormal_iff_ite.mp (coordinateBasis ℕ).orthonormal]
  obtain ⟨b, w, hw⟩ := density_spectral_nat hA
  exact ⟨⟨A, B, b, coordinateBasis ℕ, w, (gibbs p d p.N (fun _ => 0)).weight⟩,
    ⟨hA, hB, hw, hBeig⟩, rfl, hApair, hBpair⟩

end SFLean.Full.W.ACAL43
