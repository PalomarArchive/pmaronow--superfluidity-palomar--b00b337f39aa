module

public import SFLean.W.RESID14.Encoding
public import SFLean.W.RESID14.Kernel

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID14
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.AFD29 SFLean.Full.Contrib.RESID14
open SFLean.Full.Entropy

theorem product_coordinates (g : Geometry) (J : ℕ) (j : Fin (J+1)) :
    ∃ (U : Scalar g j.val →ₗᵢ[ℂ] Hilbert ℕ)
      (V : Scalar g (J-j.val) →ₗᵢ[ℂ] Hilbert ℕ)
      (K : Scalar g J →ₗᵢ[ℂ] Hilbert (ℕ × ℕ)),
      ∀ a : ℕ × ℕ, ∀ᵐ X ∂colorConfigLaw g J j,
        K.toContinuousLinearMap.adjoint (coordinateBasis _ a)
          (joinConfig (Nat.le_of_lt_succ j.isLt) X.1 X.2) =
        coordinateFrame U a.1 X.1 * coordinateFrame V a.2 X.2 := by
  classical
  let := THW008.configLaw_sigmaFinite g j.val
  let := THW008.configLaw_sigmaFinite g (J-j.val)
  let := THW008.configLaw_sigmaFinite g J
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Scalar g j.val) := by dsimp [Scalar]; infer_instance
  have : SecondCountableTopology (Scalar g (J-j.val)) := by dsimp [Scalar]; infer_instance
  obtain ⟨I, a, _⟩ := exists_hilbertBasis ℂ (Scalar g j.val)
  obtain ⟨M, b, _⟩ := exists_hilbertBasis ℂ (Scalar g (J-j.val))
  let := THX006.hilbertBasis_index_countable a
  let := THX006.hilbertBasis_index_countable b
  obtain ⟨f, hf⟩ := exists_injective_nat I
  obtain ⟨h, hh⟩ := exists_injective_nat M
  let ff : I ↪ ℕ := ⟨f, hf⟩
  let hh' : M ↪ ℕ := ⟨h, hh⟩
  let U := basisEmbedding a ff
  let V := basisEmbedding b hh'
  let T := basisEmbedding (tensorBasis a b) (ff.prodMap hh')
  let e := (joinHomeomorph j).toMeasurableEquiv
  have he : MeasurePreserving e ((configLaw g j.val).prod (configLaw g (J-j.val)))
      (configLaw g J) :=
    THW008.joinConfig_measurePreserving g (Nat.le_of_lt_succ j.isLt)
  let S := pullbackEquiv e he
  let K : Scalar g J →ₗᵢ[ℂ] Hilbert (ℕ × ℕ) := T.comp S.toLinearIsometry
  refine ⟨U, V, K, ?_⟩
  intro q
  let u := U.toContinuousLinearMap.adjoint (coordinateBasis ℕ q.1)
  let v := V.toContinuousLinearMap.adjoint (coordinateBasis ℕ q.2)
  have ht : T.toContinuousLinearMap.adjoint (coordinateBasis _ q) = tensorVector u v :=
    basisEmbedding_product_adjoint a b ff hh' q.1 q.2
  have hs := pullbackEquiv_adjoint_coe e he
    (T.toContinuousLinearMap.adjoint (coordinateBasis _ q))
  have hc := tensorVector_coe u v
  change ∀ᵐ X ∂colorConfigLaw g J j,
    (T.toContinuousLinearMap ∘L
      (S : Scalar g J →L[ℂ] Lp ℂ 2 ((configLaw g j.val).prod (configLaw g (J-j.val))))).adjoint
      (coordinateBasis _ q)
      (e X) = u X.1 * v X.2
  rw [ContinuousLinearMap.adjoint_comp]
  filter_upwards [hs, hc] with X hX hY
  change (S : Scalar g J →L[ℂ] Lp ℂ 2
    ((configLaw g j.val).prod (configLaw g (J-j.val)))).adjoint (T.toContinuousLinearMap.adjoint
    (coordinateBasis _ q)) (e X) = _
  rw [hX, ht]
  exact hY

theorem ProductCoordinatesStatement_holds : ProductCoordinatesStatement := by
  intro g J
  classical
  choose U V K h using product_coordinates g J
  exact ⟨⟨U, V, K⟩, h⟩

end SFLean.Full.W.RESID14
