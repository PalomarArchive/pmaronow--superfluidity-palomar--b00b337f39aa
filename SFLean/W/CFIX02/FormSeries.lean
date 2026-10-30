module

public import SFLean.W.CFIX02.Embedding
public import SFLean.W.CFIX02.Series
public import SFLean.W.F2OP007.SpectralData

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.CFIX02

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι]

theorem form_family_eq_series (D : Submodule ℂ (Operators.FormJet H ι))
    (q : Operators.FormJet H ι → ℝ) (b : Operators.FormJet H ι → Operators.FormJet H ι → ℂ)
    (hb : Operators.FormPairLaws (D : Set (Operators.FormJet H ι)) b q)
    (z : ℕ → Operators.FormJet H ι) (E : ℕ → ℝ)
    (hzD : ∀ k, z k ∈ D) (ho : Orthonormal ℂ (fun k => Operators.scalar (z k)))
    (hspan : (Submodule.span ℂ (range (fun k => Operators.scalar (z k)))).topologicalClosure =
      Operators.physicalSpace (D : Set (Operators.FormJet H ι)))
    (heigen : ∀ k v, v ∈ D →
      b v (z k) = (E k : ℂ) * inner ℂ (Operators.scalar v) (Operators.scalar (z k)))
    (hlevels : Tendsto E atTop atTop)
    (P : ℝ → Operators.physicalSpace (D : Set (Operators.FormJet H ι)) →L[ℂ]
      Operators.physicalSpace (D : Set (Operators.FormJet H ι)))
    (M : ℝ) (hP : Contrib.HFKA05.HeatEvolutionStatement P M)
    (hcrit : ∀ f : Operators.physicalSpace (D : Set (Operators.FormJet H ι)),
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
        ‖f‖^2 - Real.exp (-M*t) * (inner ℂ f (P t f)).re ≤ C*t) →
      ∃ u ∈ D, Operators.scalar u = (f : H))
    (hderiv : ∀ u ∈ D, ∀ f : Operators.physicalSpace (D : Set (Operators.FormJet H ι)),
      Operators.scalar u = (f : H) →
      Tendsto (fun t : ℝ => t⁻¹ * (‖f‖^2 - (inner ℂ f (P t f)).re))
        (𝓝[>] 0) (𝓝 (q u)))
    (t : ℝ) (ht : 0 < t) (f : Operators.physicalSpace (D : Set (Operators.FormJet H ι))) :
    (P t f : H) = (∑' k, (Real.exp (-t*E k) : ℂ) • InnerProductSpace.rankOne ℂ
      (Operators.scalar (z k)) (Operators.scalar (z k))) (f : H) := by
  let K : Submodule ℂ H := Operators.physicalSpace (D : Set (Operators.FormJet H ι))
  have hK : IsClosed (K : Set H) :=
    Submodule.isClosed_topologicalClosure
      (Submodule.span ℂ (Operators.scalar '' (D : Set (Operators.FormJet H ι))))
  have hz (k : ℕ) : Operators.scalar (z k) ∈ K :=
    Submodule.le_topologicalClosure
      (Submodule.span ℂ (Operators.scalar '' (D : Set (Operators.FormJet H ι))))
      (Submodule.subset_span ⟨z k, hzD k, rfl⟩)
  have he (k : ℕ) : P t ⟨Operators.scalar (z k), hz k⟩ =
      (Real.exp (-t*E k) : ℂ) • (⟨Operators.scalar (z k), hz k⟩ : Operators.physicalSpace
        (D : Set (Operators.FormJet H ι))) := by
    have h := form_family_eigenvector D q b hb P M hP hcrit hderiv
      ⟨z k, hzD k⟩ (E k) (heigen k) (ho.norm_eq_one k) t ht.le
    rw [formEmbedding_mk D (z k) (hzD k) (hz k)] at h
    exact h
  have hsum : Summable (fun k => (Real.exp (-t*E k) : ℂ) •
      InnerProductSpace.rankOne ℂ (Operators.scalar (z k)) (Operators.scalar (z k))) := by
    apply F2OP007.diagonal_series_summable _ ho
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ht)).mpr hlevels)
    exact Complex.continuous_ofReal.tendsto 0 |>.comp h
  have hsymm (x y : Operators.physicalSpace (D : Set (Operators.FormJet H ι))) :
      inner ℂ (P t x) y = inner ℂ x (P t y) := by
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hP.2.2.2.1 t ht.le) x y
  exact family_eq_series (H := H) K hK (fun k => Operators.scalar (z k))
    hspan hz ho (fun k => Real.exp (-t*E k)) hsum (P t)
    hsymm he f

end SFLean.Full.W.CFIX02
