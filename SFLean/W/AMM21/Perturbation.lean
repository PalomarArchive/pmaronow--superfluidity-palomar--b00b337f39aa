module

public import SFLean.W.AMM21.FormEmbedding
public import SFLean.W.AMM21.FormChange
public import SFLean.W.AMM21.HeatStability

@[expose] public section

noncomputable section
open Set
open scoped BigOperators Topology

namespace SFLean.Full.W.AMM21
open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Bounded symmetric fields preserve the form domain and have a complete spectral model. -/
theorem bounded_symmetric_form_spectrum (K : Hamiltonian H I) (hK : HeatRegular K)
    (F : H →L[ℂ] H) (hF : F.IsSymmetric) :
    ∃ L : Hamiltonian H I, formDomain L = formDomain K ∧
      ∀ f ∈ formDomain K, ∀ g ∈ formDomain K,
        formPair L f g = formPair K f g - inner ℂ f (F g) := by
  obtain ⟨c, T, hTc, hTi, hTd, hTD, hTp⟩ := spectral_form_embedding K hK
  let Q := (‖F‖ : ℂ) • (1 : H →L[ℂ] H) - F
  obtain ⟨e, he⟩ := positive_form_change T Q (symmetric_norm_sub_positive F hF)
  let S := T.comp e.symm.toContinuousLinearMap
  have hrange : range S = range T := by
    ext f
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨e.symm u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨e u, by simp [S]⟩
  have hSd : DenseRange S := by
    change Dense (range S)
    rw [hrange]
    exact hTd
  obtain ⟨P, hPD, hPp⟩ := compact_form_resolution K.basis S
    (hTc.comp_clm _) (hTi.comp e.symm.injective) hSd
  have hPK : formDomain P = formDomain K := hPD.trans (hrange.trans hTD.symm)
  let L := shiftedHamiltonian P (-(c + ‖F‖))
  refine ⟨L, (shifted_domain P _).trans hPK, ?_⟩
  intro f hf g hg
  obtain ⟨u, rfl⟩ := hPD ▸ (hPK.symm ▸ hf)
  obtain ⟨v, rfl⟩ := hPD ▸ (hPK.symm ▸ hg)
  have hident := he (e.symm u) (e.symm v)
  rw [e.apply_symm_apply, e.apply_symm_apply, hTp (e.symm u) (e.symm v)] at hident
  change inner ℂ u v = formPair K (S u) (S v) +
    (c : ℂ) * inner ℂ (S u) (S v) + inner ℂ (S u) (Q (S v)) at hident
  simp only [Q, sub_apply, smul_apply,
    one_apply_eq_self, inner_sub_right, inner_smul_right] at hident
  rw [show formPair L (S u) (S v) = formPair P (S u) (S v) +
      ((-(c + ‖F‖) : ℝ) : ℂ) * inner ℂ (S u) (S v) from
    shifted_pair P _ _ _ (hPK.symm ▸ hf) (hPK.symm ▸ hg)]
  rw [hPp, hident]
  push_cast
  ring

theorem bounded_symmetric_spectrum (K : Hamiltonian H I) (hK : HeatRegular K)
    (F : H →L[ℂ] H) (hF : F.IsSymmetric) :
    ∃ L : Hamiltonian H I, HeatRegular L ∧ formDomain L = formDomain K ∧
      ∀ f ∈ formDomain K, ∀ g ∈ formDomain K,
        formPair L f g = formPair K f g - inner ℂ f (F g) := by
  obtain ⟨L, hD, hp⟩ := bounded_symmetric_form_spectrum K hK F hF
  refine ⟨L, heatRegular_of_form_lower K L hK ‖F‖ (fun _ hf => hD ▸ hf) ?_, hD, hp⟩
  intro f hf
  have hfK : f ∈ formDomain K := hD ▸ hf
  have he : formValue L f = formValue K f - (inner ℂ f (F f)).re := by
    exact congrArg Complex.re (hp f hfK f hfK)
  rw [he]
  have hb : (inner ℂ f (F f)).re ≤ ‖F‖ * ‖f‖ ^ 2 := by
    calc
      _ ≤ ‖inner ℂ f (F f)‖ := Complex.re_le_norm _
      _ ≤ ‖f‖ * ‖F f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖F‖ * ‖f‖) := mul_le_mul_of_nonneg_left (F.le_opNorm _) (norm_nonneg _)
      _ = _ := by ring
  linarith

theorem boundedPerturbationSpectrum (K : Hamiltonian H I)
    (A G : H →L[ℂ] H) (δ : ℝ) : BoundedPerturbationSpectrumStatement K A G δ := by
  intro hK _ hA hG
  obtain ⟨L, hL, hD, hp⟩ := bounded_symmetric_spectrum K hK
    (fieldOperator A G δ) (SDX016.fieldOperator_symmetric A G δ hA hG)
  exact ⟨L, hL, hD, hp⟩

end SFLean.Full.W.AMM21
