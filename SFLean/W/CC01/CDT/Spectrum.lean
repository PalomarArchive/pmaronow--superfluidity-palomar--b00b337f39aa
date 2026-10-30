module

public import SFLean.W.F2OP007.SpectralData
public import SFLean.W.MGX122.Spectrum
public import SFLean.Full.Fix2.OP.RankOne

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped Topology BigOperators

namespace SFLean.Full.W.CC01.CDT

theorem minmax_exists (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) :
    ∃ u, IsMinmaxEigenfamily (containerFormDomain N U a) kinetic kineticPair u :=
  Fix2.OP.minmaxSpectrumV2 _ _ _ (MGX122.kinetic_closed N U a) (kineticPairLaws _)
    (MGX122.kinetic_compact N U a hb)
    (Fix2.OP.infiniteFormDimensionV2.2 N hN U a hU ha hne)

theorem heat_series_summable (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t) :
    Summable (fun j : ℕ =>
      (Real.exp (-t * (minmax scalar (containerFormDomain N U a) kinetic j).toReal) : ℂ) •
        InnerProductSpace.rankOne ℂ
          (scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j))
          (scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j))) := by
  have hs := spectralJets_spec _ _ _ (minmax_exists N hN U a hU hb ha hne)
  apply F2OP007.diagonal_series_summable _ hs.2.2.1
  have hm := F2OP007.minmax_tendsto_atTop _ _ kineticPair
    (MGX122.kinetic_closed N U a) (kineticPairLaws _)
    (MGX122.kinetic_compact N U a hb)
    (Fix2.OP.infiniteFormDimensionV2.2 N hN U a hU ha hne)
  have he := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ht)).mpr hm)
  exact Complex.continuous_ofReal.tendsto 0 |>.comp he

theorem heat_spectral_action (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t) (j : ℕ) :
    heatOperator (containerFormDomain N U a) kinetic kineticPair t
      (scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j)) =
      (Real.exp (-t * (minmax scalar (containerFormDomain N U a) kinetic j).toReal) : ℂ) •
        scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j) := by
  classical
  have hs := heat_series_summable N hN U a hU hb ha hne t ht
  have hon := (spectralJets_spec _ _ _ (minmax_exists N hN U a hU hb ha hne)).2.2.1
  rw [heatOperator, tsum_apply hs, tsum_eq_single j]
  · simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hon.norm_eq_one]
  · intro k hk
    simp [InnerProductSpace.rankOne_apply, hon.inner_eq_zero hk]

theorem spectral_vector_mem (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (j : ℕ) :
    scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j) ∈
      containerSpace N U a := by
  have hs := spectralJets_spec _ _ _ (minmax_exists N hN U a hU hb ha hne)
  exact (Submodule.le_topologicalClosure _)
    (Submodule.subset_span ⟨_, hs.2.1 j, rfl⟩)

theorem heat_mem_space (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t)
    (f : ContainerL2 N) :
    heatOperator (containerFormDomain N U a) kinetic kineticPair t f ∈
      containerSpace N U a := by
  exact Fix2.OP.rankOneSeriesMem _ (Submodule.isClosed_topologicalClosure _)
    _ (spectral_vector_mem N hN U a hU hb ha hne) _
    (heat_series_summable N hN U a hU hb ha hne t ht) f

theorem heat_coefficient (N : ℕ) (hN : 0 < N) (U : Set R3) (a : ℝ)
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (ha : 0 < a)
    (hne : (containerAllowed N U a).Nonempty) (t : ℝ) (ht : 0 < t)
    (f : ContainerL2 N) (j : ℕ) :
    inner ℂ (scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j))
      (heatOperator (containerFormDomain N U a) kinetic kineticPair t f) =
      (Real.exp (-t * (minmax scalar (containerFormDomain N U a) kinetic j).toReal) : ℂ) *
        inner ℂ (scalar (spectralJets (containerFormDomain N U a) kinetic kineticPair j)) f := by
  exact Fix2.OP.rankOneSeriesCoefficient _
    (spectralJets_spec _ _ _ (minmax_exists N hN U a hU hb ha hne)).2.2.1 _
    (heat_series_summable N hN U a hU hb ha hne t ht) j f

end SFLean.Full.W.CC01.CDT
