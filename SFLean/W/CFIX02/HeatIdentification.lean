module

public import SFLean.W.CFIX02.FormSeries

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.CFIX02

variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Fintype ι]

theorem form_family_eq_heat (D : Submodule ℂ (Operators.FormJet H ι))
    (q : Operators.FormJet H ι → ℝ) (b : Operators.FormJet H ι → Operators.FormJet H ι → ℂ)
    (hb : Operators.FormPairLaws (D : Set (Operators.FormJet H ι)) b q)
    (hu : ∃ z, Operators.IsMinmaxEigenfamily (D : Set (Operators.FormJet H ι)) q b z)
    (hlevels : Tendsto (fun k => (Operators.minmax Operators.scalar
      (D : Set (Operators.FormJet H ι)) q k).toReal) atTop atTop)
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
    (P t f : H) = Operators.heatOperator (D : Set (Operators.FormJet H ι)) q b t (f : H) := by
  have hs := Operators.spectralJets_spec (D : Set (Operators.FormJet H ι)) q b hu
  exact form_family_eq_series D q b hb
    (Operators.spectralJets (D : Set (Operators.FormJet H ι)) q b)
    (fun k => (Operators.minmax Operators.scalar (D : Set (Operators.FormJet H ι)) q k).toReal)
    hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.2 hlevels P M hP hcrit hderiv t ht f

end SFLean.Full.W.CFIX02
