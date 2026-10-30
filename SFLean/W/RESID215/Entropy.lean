module

public import SFLean.W.ACAL43.Coordinates
public import SFLean.W.ENW010.Reconstruction

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set InnerProductSpace
open scoped BigOperators Topology ComplexOrder

namespace SFLean.Full.W.RESID215
open SFLean.Full.Entropy
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL43 SFLean.Full.W.ACAL43

theorem synthesis_analysis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : Hilbert ℕ →ₗᵢ[ℂ] E) {x : E}
    (hx : x ∈ LinearMap.range V.toLinearMap) :
    V (V.toContinuousLinearMap.adjoint x) = x := by
  obtain ⟨y, rfl⟩ := hx
  have he := congrArg (fun T : Operator ℕ => T y) V.adjoint_comp_self
  exact congrArg V he

theorem analysis_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (V : Hilbert ℕ →ₗᵢ[ℂ] E) {x y : E}
    (hx : x ∈ LinearMap.range V.toLinearMap) :
    inner ℂ (V.toContinuousLinearMap.adjoint x) (V.toContinuousLinearMap.adjoint y) =
      inner ℂ x y := by
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact congrArg (fun z => inner ℂ z y) (synthesis_analysis V hx)

theorem weighted_entropy_hasSum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    {w : ℕ → ℝ} {v : ℕ → E} (hw : ∀ k, 0 ≤ w k) (hw1 : HasSum w 1)
    (hn : ∀ k, 0 < w k → ‖v k‖ = 1)
    (ho : ∀ k l, 0 < w k → 0 < w l → k ≠ l → inner ℂ (v k) (v l) = 0)
    {s : ℝ} (hs : HasSum (fun k => Real.negMulLog (w k)) s)
    {I : Type*} (a : HilbertBasis I ℂ E) :
    HasSum (diagonal a (entropyOp (∑' k, SFLean.Full.W.THW009.weightedRank w v k))) s := by
  classical
  let A := ∑' k, SFLean.Full.W.THW009.weightedRank w v k
  have hsum := SFLean.Full.W.THW009.weightedRank_summable w v hw hw1.summable hn
  have hA : Density a A :=
    ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp
      (SFLean.Full.W.THW009.weightedRank_positive w v hw),
      SFLean.Full.W.THW009.weightedRank_trace a w v hw hw1 hn⟩
  have heig (k : ℕ) (hk : 0 < w k) : A (v k) = (w k : ℂ) • v k := by
    apply (hasSum_apply hsum.hasSum (v k)).unique
    convert hasSum_ite_eq k ((w k : ℂ) • v k) using 1
    funext l
    by_cases hlk : l = k
    · subst l
      simp [SFLean.Full.W.THW009.weightedRank, inner_self_eq_norm_sq_to_K, hn k hk]
    · by_cases hl : w l = 0
      · simp [SFLean.Full.W.THW009.weightedRank, hl, hlk]
      · simp [SFLean.Full.W.THW009.weightedRank, hlk,
          ho l k (lt_of_le_of_ne (hw l) (Ne.symm hl)) hk hlk]
  have horth : Orthonormal ℂ (fun k : {k // 0 < w k} => v k) := by
    rw [orthonormal_iff_ite]
    intro k l
    by_cases hkl : k = l
    · subst l
      simp [inner_self_eq_norm_sq_to_K, hn k k.property]
    · simp [hkl, ho k l k.property l.property (fun h => hkl (Subtype.ext h))]
  obtain ⟨W, b, hW, hb⟩ := horth.toSubtypeRange.exists_hilbertBasis_extension
  let e : {k // 0 < w k} → W := fun k => ⟨v k, hW ⟨k, rfl⟩⟩
  have hbe (k : {k // 0 < w k}) : b (e k) = v k := congrFun hb (e k)
  have hinj : Function.Injective e := by
    intro k l hkl
    exact horth.linearIndependent.injective (congrArg Subtype.val hkl)
  have hzero (l : W) (hl : l ∉ range e) : A (b l) = 0 := by
    apply (hasSum_apply hsum.hasSum (b l)).unique
    convert (hasSum_zero : HasSum (fun _ : ℕ => (0 : E)) 0) using 1
    funext k
    by_cases hk : w k = 0
    · simp [SFLean.Full.W.THW009.weightedRank, hk]
    · have hpos := lt_of_le_of_ne (hw k) (Ne.symm hk)
      have hne : e ⟨k, hpos⟩ ≠ l := fun hh => hl ⟨⟨k, hpos⟩, hh⟩
      have hz := b.orthonormal.inner_eq_zero hne
      rw [hbe] at hz
      simp [SFLean.Full.W.THW009.weightedRank, hz]
  have hdiag (k : {k // 0 < w k}) : diagonal b (entropyOp A) (e k) =
      Real.negMulLog (w k) := by
    change (inner ℂ (b (e k)) (Vendor.QuantumTrace.entropyOperator A (b (e k)))).re = _
    rw [hbe, Vendor.QuantumTrace.entropyOperator_apply_eigenvector hA.1.isSymmetric
      (heig k k.property), inner_smul_right, inner_self_eq_norm_sq_to_K, hn k k.property]
    simp
  have hdiagzero (l : W) (hl : l ∉ range e) : diagonal b (entropyOp A) l = 0 := by
    have he : A (b l) = ((0 : ℝ) : ℂ) • b l := by simpa using hzero l hl
    change (inner ℂ (b l) (Vendor.QuantumTrace.entropyOperator A (b l))).re = 0
    rw [Vendor.QuantumTrace.entropyOperator_apply_eigenvector hA.1.isSymmetric he]
    simp
  have hsupp : Function.support (fun k => Real.negMulLog (w k)) ⊆ {k | 0 < w k} := by
    intro k hk
    by_contra hn
    have hz : w k = 0 := le_antisymm (le_of_not_gt hn) (hw k)
    exact hk (by simp [hz])
  have hs' : HasSum (fun k : {k // 0 < w k} => Real.negMulLog (w k)) s :=
    (hasSum_subtype_iff_of_support_subset hsupp).mpr hs
  have ht : HasSum (diagonal b (entropyOp A)) s := by
    apply (hinj.hasSum_iff hdiagzero).mp
    simpa only [Function.comp_def, hdiag] using hs'
  exact Vendor.QuantumTrace.hasSum_trace_basis b a
    (Vendor.QuantumTrace.entropyOperator_positive hA.1
      (Vendor.QuantumTrace.norm_le_trace a hA.1 hA.2)) ht

theorem represented_operator_eq (p : Parameters) (d : ThermalData p.geometry)
    (τ : State p.geometry p.N) (hτ : stateValid (radius p) univ τ)
    (hv : Orthonormal ℂ (fun k => (d.eigenjet p.N (fun _ => 0) k).1))
    (hc : closure (Submodule.span ℂ (range (fun k =>
      (d.eigenjet p.N (fun _ => 0) k).1)) : Set (Scalar p.geometry p.N)) =
      scalarCarrier p.geometry (radius p) p.N true)
    (r : RelativePair (Hilbert ℕ)) (hrep : CoordinatePairRepresents p d τ r) :
    r.first = analysisStateOperator (synthesis hv) τ := by
  have hspec := SFLean.Full.W.THW016.stateValid_spectral hτ
  apply ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr (coordinateBasis ℕ).dense_span)
  rintro _ ⟨j, rfl⟩
  apply basis_inner_ext (coordinateBasis ℕ)
  intro i
  rw [hrep.1, analysisStateOperator_pair _ hspec (state_analysis_norm hv hc hτ),
    synthesis_basis, synthesis_basis]

theorem state_in_synthesis_range {g : Geometry} {j : ℕ} {r : ℝ}
    {v : ℕ → Scalar g j} (hv : Orthonormal ℂ v)
    (hc : closure (Submodule.span ℂ (range v) : Set (Scalar g j)) =
      scalarCarrier g r j true)
    {σ : State g j} (hσ : stateValid r univ σ) {k : ℕ} (hk : 0 < σ.weight k) :
    (σ.vector k).1 ∈ LinearMap.range (synthesis hv).toLinearMap := by
  rw [synthesis_range]
  change (σ.vector k).1 ∈ closure (Submodule.span ℂ (range v) : Set (Scalar g j))
  rw [hc]
  exact subset_closure ⟨σ.vector k, (hσ.2.2.1 k hk).1, rfl⟩

theorem represented_entropy_hasSum (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (τ : State p.geometry p.N) (hτ : stateValid (radius p) univ τ)
    (hs : finiteEntropy τ) (r : RelativePair (Hilbert ℕ))
    (hrep : CoordinatePairRepresents p d τ r) :
    HasSum (diagonal (coordinateBasis ℕ) (entropyOp r.first))
      (SFLean.Full.Thermal.Energy.entropy τ) := by
  obtain ⟨_, _, hv, hc⟩ := hd.1 p.N hp.2.1 hd.2.2.2.2
    (fun _ => 0) zero_boundedField
  rw [represented_operator_eq p d τ hτ hv hc r hrep]
  apply weighted_entropy_hasSum hτ.1 hτ.2.1 (state_analysis_norm hv hc hτ)
  · intro k l hk hl hkl
    rw [analysis_inner _ (state_in_synthesis_range hv hc hτ hk)]
    exact hτ.2.2.2 k l hk hl hkl
  · exact SFLean.Full.W.THW016.hasSum_entropy
      (SFLean.Full.W.THW016.stateValid_spectral hτ) hs

end SFLean.Full.W.RESID215
