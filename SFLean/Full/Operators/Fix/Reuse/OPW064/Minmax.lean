module

public import SFLean.Full.Operators.Fix.Reuse.OPW064.SpectralBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators
open SFLean.Full.Operators

namespace SFLean.Full.Operators.Fix.Reuse.OPW064

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Fintype ι]

theorem exists_unit_tail (Q : Submodule ℂ (FormJet H ι))
    (hs : Set.InjOn (scalar (H := H) (ι := ι)) (Q : Set _))
    (E : Submodule ℂ (FormJet H ι)) [FiniteDimensional ℂ E]
    (hEQ : E ≤ Q) (k : ℕ) (hdim : Module.finrank ℂ E = k + 1)
    (u : ℕ → FormJet H ι) :
    ∃ v ∈ E, ‖scalar v‖ = 1 ∧ ∀ i < k, inner ℂ (scalar (u i)) (scalar v) = 0 := by
  let f : E →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi fun i =>
    (innerSL ℂ (scalar (u i))).toLinearMap.comp
      ((scalarMap (H := H) (ι := ι)).comp E.subtype)
  have hker : f.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp [hdim])
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hscalar : scalar (v : FormJet H ι) ≠ 0 := by
    intro hz
    have hzero : scalar (0 : FormJet H ι) = 0 :=
      map_zero (scalarMap (H := H) (ι := ι))
    have heq := hs (hEQ v.property) Q.zero_mem (hz.trans hzero.symm)
    exact hv0 (Subtype.ext heq)
  let t : ℂ := (‖scalar (v : FormJet H ι)‖⁻¹ : ℝ)
  refine ⟨t • (v : FormJet H ι), E.smul_mem t v.property, ?_, ?_⟩
  · rw [scalar_smul, norm_smul]
    simp [t, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hscalar]
  · intro i hi
    have hfi := congrFun (show f v = 0 from hv) (⟨i, hi⟩ : Fin k)
    change inner ℂ (scalar (u i)) (scalar (v : FormJet H ι)) = 0 at hfi
    rw [scalar_smul, inner_smul_right, hfi, mul_zero]

theorem head_trial_space (Q : Submodule ℂ (FormJet H ι))
    {q : FormJet H ι → ℝ} {b : FormJet H ι → FormJet H ι → ℂ}
    (hb : FormPairLaws (Q : Set _) b q) (u : ℕ → Q) (a : ℕ → ℝ)
    (ho : Orthonormal ℂ (fun i => scalar (u i : FormJet H ι)))
    (hm : Monotone a)
    (he : ∀ i (v : Q), b v (u i) =
      (a i : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (u i : FormJet H ι)))
    (k : ℕ) :
    ∃ E : Submodule ℂ (FormJet H ι), FiniteDimensional ℂ E ∧
      Module.finrank ℂ E = k + 1 ∧ E ≤ Q ∧
      ∀ v ∈ E, q v ≤ a k * ‖scalar v‖ ^ 2 := by
  let e : Fin (k + 1) → Q := fun i => u i
  let E := Submodule.span ℂ (range (fun i => (e i : FormJet H ι)))
  have ho' : Orthonormal ℂ (fun i => scalar (e i : FormJet H ι)) :=
    ho.comp Fin.val Fin.val_injective
  have hli : LinearIndependent ℂ (fun i => (e i : FormJet H ι)) := by
    apply LinearIndependent.of_comp (scalarMap (H := H) (ι := ι))
    exact ho'.linearIndependent
  have hfd : FiniteDimensional ℂ E :=
    FiniteDimensional.span_of_finite ℂ (finite_range _)
  refine ⟨E, hfd, ?_, ?_, ?_⟩
  · simpa only [E, Fintype.card_fin] using finrank_span_eq_card hli
  · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (e i).property)
  · intro v hv
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
    have he' : ∀ i (w : Q), b w (e i) =
        (a i : ℂ) * inner ℂ (scalar (w : FormJet H ι)) (scalar (e i : FormJet H ι)) :=
      fun i w => he i w
    have hw : (↑(∑ i, d i • e i) : FormJet H ι) = v := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using hd
    have hq := quadratic_combination Q hb e (fun i => a i) ho' he' d
    have hn := norm_combination Q e d ho'
    rw [hw] at hq hn
    rw [hq, hn, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (hm (Nat.le_of_lt_succ i.isLt)) (sq_nonneg _)

theorem MinmaxCharacterizationStatement_holds :
    SFLean.Full.Operators.MinmaxCharacterizationStatement (H := H) (ι := ι) := by
  intro D q b a u hclosed hb hu k
  obtain ⟨_, ⟨Q, hQ⟩, hs, c, A, B, _, _, hl⟩ := hclosed
  subst D
  obtain ⟨humem, ho, hcomplete, hm, he⟩ := hu
  let w : ℕ → Q := fun i => ⟨u i, humem i⟩
  have hc : ∀ v : Q, scalar (v : FormJet H ι) ∈
      (Submodule.span ℂ (range (fun i => scalar (w i : FormJet H ι)))).topologicalClosure := by
    intro v
    change scalar (v : FormJet H ι) ∈
      (Submodule.span ℂ (range (fun i => scalar (u i)))).topologicalClosure
    rw [hcomplete]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_image_of_mem scalar v.property))
  have he' : ∀ i (v : Q), b v (w i) =
      (a i : ℂ) * inner ℂ (scalar (v : FormJet H ι)) (scalar (w i : FormJet H ι)) :=
    fun i v => he i v v.property
  have hlower := eigenfamily_lower_on_tail Q hb w a ho hc hm he' c
    (fun v => (hl v v.property).1)
  obtain ⟨E, hfd, hdim, hEQ, hhead⟩ := head_trial_space Q hb w a ho hm he' k
  unfold minmax
  apply le_antisymm
  · refine le_trans (b := levelSup scalar q E) (sInf_le ⟨E, hfd, hdim, hEQ, rfl⟩) ?_
    unfold levelSup
    apply sSup_le
    rintro r ⟨v, hv, hn, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (by simpa only [hn, one_pow, mul_one] using hhead v hv)
  · apply le_sInf
    rintro r ⟨F, hF, hFdim, hFQ, rfl⟩
    letI := hF
    obtain ⟨v, hv, hn, htail⟩ := exists_unit_tail Q hs F hFQ k hFdim u
    have h := hlower k ⟨v, hFQ hv⟩ htail
    have hvbound : a k ≤ q v := by simpa only [hn, one_pow, mul_one] using h
    exact (EReal.coe_le_coe_iff.mpr hvbound).trans (le_sSup ⟨v, hv, hn, rfl⟩)

end SFLean.Full.Operators.Fix.Reuse.OPW064
