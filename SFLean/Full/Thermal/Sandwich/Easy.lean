module

public import SFLean.Full.Thermal.Sandwich.Comparison
public import SFLean.Full.Thermal.Sandwich.ColoredForms
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

@[expose] public section

/-! Small leaves closed during the architecture pass. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ComplexOrder
namespace SFLean.Full.Thermal.Sandwich

variable {H F I : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem normalizedCompressionIdentity : NormalizedCompressionIdentityStatement H F := by
  intro A B V U hA hV
  rw [hV, ContinuousLinearMap.adjoint_comp, hA.clm_adjoint_eq]
  rfl

theorem compressionPositiveCompact : CompressionPositiveCompactStatement H F := by
  intro T U hT hK
  refine ⟨?_, ?_⟩
  · simpa only [compression, ContinuousLinearMap.comp_assoc] using
      hT.adjoint_conj U.toContinuousLinearMap
  · exact (hK.comp_clm U.toContinuousLinearMap).clm_comp U.toContinuousLinearMap.adjoint

theorem powerTraceNonnegative (a : HilbertBasis I ℂ H) : PowerTraceNonnegativeStatement a := by
  intro T q _hT _hq _hf
  have hp : (CFC.rpow T q).IsPositive :=
    ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg
  exact tsum_nonneg (fun i => hp.re_inner_nonneg_right (a i))

theorem logDetIntegration : LogDetIntegrationStatement := by
  intro g δ C hδ hc hd
  have hdiff : DifferentiableOn ℝ g (Ioo 0 δ) := by
    intro s hs
    obtain ⟨d, hds, _⟩ := hd s hs
    exact hds.differentiableAt.differentiableWithinAt
  obtain ⟨s, hs, hder⟩ := exists_deriv_eq_slope g hδ hc hdiff
  obtain ⟨d, hds, hbound⟩ := hd s hs
  have hle : (g δ - g 0) / (δ - 0) ≤ C := by
    rw [← hder, hds.deriv]
    exact hbound
  have hle' := (div_le_iff₀ (by simpa using hδ)).mp hle
  nlinarith

theorem spectrumSelection (S : SandwichData H I) : SpectrumSelectionStatement S := by
  classical
  intro hvolume b x hx s
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (by simp)).symm
  let j : Fin s.card → I := fun i => (e i).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  have hb : Orthonormal ℂ (fun i => b (j i)) := b.orthonormal.comp j hj
  have h := hvolume s.card (fun i => b (j i)) (fun i => x (j i)) hb
    (fun i => hx.1 (j i)) (fun i => hx.2.2 (j i))
  have he : (∑ i : Fin s.card, Real.log (x (j i))) = ∑ i ∈ s, Real.log (x i) := by
    refine (e.sum_comp (fun i : s => Real.log (x i.val))).trans ?_
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach s (fun i => Real.log (x i))
  rwa [he] at h

omit [CompleteSpace H] in
theorem gramPositivity : GramPositivityStatement H := by
  intro k v hv
  exact Matrix.posDef_gram_of_linearIndependent hv

omit [CompleteSpace H] in
theorem positiveCompactBasis (a : HilbertBasis I ℂ H)
    (hdiagonal : CompactDiagonalizationStatement a) : PositiveCompactBasisStatement a := by
  intro T hT hK hinj
  obtain ⟨b, x, hx, hf⟩ := hdiagonal T hT hK
  refine ⟨b, x, ?_, hf, hx.2⟩
  intro i
  refine lt_of_le_of_ne (hx.1 i) ?_
  intro he
  have hb0 : b i = 0 := hinj (by simpa [← he] using hx.2 i)
  have hnorm := b.orthonormal.1 i
  rw [hb0, norm_zero] at hnorm
  norm_num at hnorm

variable {X : Type*} [MeasurableSpace X] {N C : ℕ}

theorem squaredColorNorm (B : ColorGeometry X N C) : SquaredColorNormStatement B := by
  classical
  intro hw x
  let w : Fin N → Option (Fin C) → ℝ := fun i o =>
    match o with | none => 1 | some n => B.weight n * B.cutoff n (x i) ^ 2
  have hamp : ∀ σ : Assignment N C, colorAmplitude B σ x ^ 2 = ∏ i, w i (σ i) := by
    intro σ
    rw [colorAmplitude, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    cases hσ : σ i with
    | none => simp [w]
    | some n => simp [w, mul_pow, Real.sq_sqrt (hw n)]
  have hsum : (∑ σ : Assignment N C, ∏ i, w i (σ i)) = ∏ i, colorWeight B (x i) := by
    simpa [w, colorWeight, Fintype.sum_option] using
      (Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Option (Fin C)))) w).symm
  calc
    (∑ σ : Assignment N C, colorAmplitude B σ x ^ 2) = ∑ σ : Assignment N C, ∏ i, w i (σ i) := by
      simp_rw [hamp]
    _ = ∏ i, colorWeight B (x i) := hsum
    _ = ∏ i, Real.exp (2 * colorLog B (x i)) :=
      Finset.prod_congr rfl (fun i _ => (scalarColorNormalization B hw (x i)).2.2.symm)
    _ = Real.exp (2 * totalColorLog B x) := by
      rw [← Real.exp_sum]
      congr 1
      simp only [totalColorLog, Finset.mul_sum]

end SFLean.Full.Thermal.Sandwich
