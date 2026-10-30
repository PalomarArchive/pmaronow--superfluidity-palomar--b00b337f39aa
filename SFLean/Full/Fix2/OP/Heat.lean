module

public import SFLean.Full.Fix2.OP.Representation

@[expose] public section

/-! Complete-space spectral sums and their heat and Gibbs assemblies. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open SFLean.Full.Operators
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Fix2.OP

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι]

def HeatRankOneSummabilityStatementV2 [CompleteSpace H] : Prop :=
  HeatRankOneSummabilityStatement (H := H) (ι := ι)

def HeatEvolutionStatementV2 [CompleteSpace H] : Prop :=
  HeatEvolutionStatement (H := H) (ι := ι)

def HeatSemigroupStatementV2 [CompleteSpace H] : Prop :=
  HeatSemigroupStatement (H := H) (ι := ι)

def GibbsDensityStateStatementV2 [CompleteSpace H] : Prop :=
  GibbsDensityStateStatement (H := H) (ι := ι)

def HeatSpectralActionStatementV2 [CompleteSpace H] : Prop :=
  HeatRankOneSummabilityStatementV2 (H := H) (ι := ι) →
    ∀ (D : Set (FormJet H ι)) q b, (∃ u, IsMinmaxEigenfamily D q b u) →
    ∀ t, 0 < t → heatSum scalar D q t ≠ ⊤ → ∀ k,
      heatOperator D q b t (scalar (spectralJets D q b k)) =
        (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
          scalar (spectralJets D q b k)

def PhysicalHeatAssemblyStatementV2 [CompleteSpace H] : Prop :=
  PhysicalHeatAssemblyStatement (H := H) (ι := ι)

def GibbsStateAssemblyStatementV2 [CompleteSpace H] : Prop :=
  GibbsStateAssemblyStatement (H := H) (ι := ι)

theorem heatRankOneSummabilityV2 [CompleteSpace H] :
    HeatRankOneSummabilityStatementV2 (H := H) (ι := ι) := by
  intro D q b hu t _ht hf
  have hs := spectralJets_spec D q b hu
  apply (Fix.Reuse.OPW040.summable_exp_minmax_of_heatSum_ne_top D q t hs.1 hf).of_norm_bounded
  intro k
  simp only [norm_smul, InnerProductSpace.norm_rankOne, hs.2.2.1.norm_eq_one k,
    mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), le_refl]

theorem heatSpectralActionFromV2 [CompleteSpace H] :
    HeatSpectralActionStatementV2 (H := H) (ι := ι) := by
  intro hsum D q b hu t ht hf k
  have hs := hsum D q b hu t ht hf
  have hon := (spectralJets_spec D q b hu).2.2.1
  classical
  rw [heatOperator, tsum_apply hs, tsum_eq_single k]
  · simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hon.norm_eq_one]
  · intro j hj
    simp [InnerProductSpace.rankOne_apply, hon.inner_eq_zero hj]

theorem heatEvolutionV2 [CompleteSpace H] :
    HeatEvolutionStatementV2 (H := H) (ι := ι) :=
  Fix.heatEvolution_v2 inferInstance

theorem heatSemigroupV2 [CompleteSpace H] :
    HeatSemigroupStatementV2 (H := H) (ι := ι) :=
  Fix.heatSemigroup_v2 inferInstance

theorem gibbsDensityStateV2 [CompleteSpace H] :
    GibbsDensityStateStatementV2 (H := H) (ι := ι) :=
  Fix.gibbsDensityState_v2 inferInstance

theorem physicalHeatAssemblyFromV2 [CompleteSpace H]
    (hevolution : HeatEvolutionStatementV2 (H := H) (ι := ι))
    (hsemigroup : HeatSemigroupStatementV2 (H := H) (ι := ι))
    (htrace : HeatTraceBasisStatement (H := H) (ι := ι)) :
    PhysicalHeatAssemblyStatementV2 (H := H) (ι := ι) := by
  intro D q b hclosed hpair hu hfinite hweighted
  obtain ⟨hadd, hzero⟩ := hsemigroup D q b hu hfinite
  exact ⟨hadd, hzero, hevolution D q b hclosed hpair hu hweighted,
    fun t ht => htrace D q b hu t ht (hfinite t ht)⟩

theorem physicalHeatAssemblyV2 [CompleteSpace H] :
    PhysicalHeatAssemblyStatementV2 (H := H) (ι := ι) :=
  physicalHeatAssemblyFromV2 heatEvolutionV2 heatSemigroupV2
    (Fix.heatTraceBasis_v2 inferInstance)

theorem gibbsStateAssemblyFromV2 [CompleteSpace H]
    (hdensity : GibbsDensityStateStatementV2 (H := H) (ι := ι))
    (hbasis : GibbsBasisIndependenceStatement (H := H) (ι := ι))
    (hbounded : GibbsOperatorSummabilityStatement (H := H) (ι := ι)) :
    GibbsStateAssemblyStatementV2 (H := H) (ι := ι) := by
  intro D q b T hu hpos hfinite
  exact ⟨hu, hpos, hfinite, (hdensity D q b T hu hpos hfinite).1,
    hbasis D q b T hu hpos hfinite, hbounded D q b T hu hpos hfinite⟩

theorem gibbsStateAssemblyV2 [CompleteSpace H] :
    GibbsStateAssemblyStatementV2 (H := H) (ι := ι) :=
  gibbsStateAssemblyFromV2 gibbsDensityStateV2 (Fix.gibbsBasisIndependence_v2 inferInstance)
    Fix.Reuse.OPW025.GibbsOperatorSummabilityStatement_holds

end SFLean.Full.Fix2.OP
