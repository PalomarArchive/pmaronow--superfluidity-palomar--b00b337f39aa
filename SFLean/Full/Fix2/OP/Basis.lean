module

public import SFLean.Full.Fix2.OP.Heat

@[expose] public section

/-! Hermitian weak equations are required when comparing two spectral choices. -/
noncomputable section
set_option autoImplicit false
open Set
open SFLean.Full.Operators
namespace SFLean.Full.Fix2.OP

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

def RankOneFamilyComparisonStatementV2 [CompleteSpace H] : Prop :=
  ∀ (K : Submodule ℂ H) (e f : ℕ → H) (levels : ℕ → ℝ),
    Orthonormal ℂ e → Orthonormal ℂ f →
    (Submodule.span ℂ (range e)).topologicalClosure = K →
    (Submodule.span ℂ (range f)).topologicalClosure = K →
    (∀ i j, levels i ≠ levels j → inner ℂ (e i) (f j) = 0) →
    ∀ t : ℝ, 0 < t → Summable (fun k => Real.exp (-t * levels k)) →
      (∑' k, (Real.exp (-t * levels k) : ℂ) • InnerProductSpace.rankOne ℂ (e k) (e k)) =
      ∑' k, (Real.exp (-t * levels k) : ℂ) • InnerProductSpace.rankOne ℂ (f k) (f k)

def HeatBasisIndependenceStatementV2 [CompleteSpace H] : Prop :=
  ∀ (D : Set (FormJet H ι)) q b u,
    FormPairLaws D b q → IsMinmaxEigenfamily D q b u →
    ∀ t, 0 < t → heatSum scalar D q t ≠ ⊤ →
      heatOperator D q b t = ∑' k : ℕ,
        (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
          InnerProductSpace.rankOne ℂ (scalar (u k)) (scalar (u k))

theorem weakEigenfamiliesOrthogonalV2 (D : Set (FormJet H ι)) q b (levels : ℕ → ℝ)
    (u v : ℕ → FormJet H ι) (hb : FormPairLaws D b q)
    (hu : IsEigenfamily D b levels u) (hv : IsEigenfamily D b levels v)
    (i j : ℕ) (hne : levels i ≠ levels j) : inner ℂ (scalar (u i)) (scalar (v j)) = 0 := by
  have hs := hb.2.1 (u i) (hu.1 i) (v j) (hv.1 j)
  rw [hv.2.2.2.2 j (u i) (hu.1 i), hu.2.2.2.2 i (v j) (hv.1 j),
    Complex.star_def, map_mul, Complex.conj_ofReal, inner_conj_symm] at hs
  have hn : (levels j : ℂ) - (levels i : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have hz : ((levels j : ℂ) - (levels i : ℂ)) * inner ℂ (scalar (u i)) (scalar (v j)) = 0 := by
    rw [sub_mul, hs, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left hn

theorem heatBasisIndependenceFromV2 [CompleteSpace H]
    (hcompare : RankOneFamilyComparisonStatementV2 (H := H)) :
    HeatBasisIndependenceStatementV2 (H := H) (ι := ι) := by
  intro D q b u hb hu t ht hf
  have hw := spectralJets_spec D q b ⟨u, hu⟩
  exact hcompare (physicalSpace D) (fun k => scalar (spectralJets D q b k))
    (fun k => scalar (u k)) (fun k => (minmax scalar D q k).toReal)
    hw.2.2.1 hu.2.2.1 hw.2.2.2.1 hu.2.2.2.1
    (weakEigenfamiliesOrthogonalV2 D q b _ _ _ hb hw.2 hu.2) t ht
    (Fix.Reuse.OPW046.heat_weights_summable D q hu.1 t hf)

end SFLean.Full.Fix2.OP
