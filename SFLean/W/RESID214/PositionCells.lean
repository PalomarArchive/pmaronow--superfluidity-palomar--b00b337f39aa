module

public import SFLean.W.RESID214.CellSums
public import SFLean.Full.Contrib.RESID214.CompanionPair

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators ENNReal Topology ComplexOrder

namespace SFLean.Full.W.RESID214
open SFLean.Full.Entropy SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL43 SFLean.Full.Contrib.RESID214
open SFLean.Full.W.ACAL43

/-- Cell densities, the prescribed coefficients, and the reference mixture need no kernel limit. -/
theorem position_cells (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    {G : Config p.N → ℝ} (hG : Measurable G)
    (k : ℕ) (a : Fin k → ℝ) (_ha : Function.Injective a) (_hcover : range a = range G)
    (D : Operator ℕ) (hD : Density (coordinateBasis ℕ) D) :
    ∃ T : Fin k → Operator ℕ,
      (∀ i, Density (coordinateBasis ℕ) (T i)) ∧
      PositionCellRepresents p d G a T ∧
      ∀ c : Fin k → ℝ, ∀ m n,
        inner ℂ (coordinateBasis ℕ m)
          (mixture (fun i => profileMass (equilibriumLaw p d) G a i * c i) T
            (coordinateBasis ℕ n)) =
          ∑ i, (c i : ℂ) *
            ((Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight m) : ℂ) *
             (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight n) : ℂ) *
             ∫ X in profileCell G a i,
               star ((d.eigenjet p.N (fun _ => 0) m).1 X) *
                 (d.eigenjet p.N (fun _ => 0) n).1 X ∂configLaw p.geometry p.N) := by
  classical
  let γ := gibbs p d p.N (fun _ => 0)
  have hγ := (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) zero_boundedField).2.1
  have hv := (hd.1 p.N hp.2.1 hd.2.2.2.2 (fun _ => 0) zero_boundedField).2.2.1
  let C := rootSynthesis hv γ.weight hγ.1 hγ.2.1
  let S (i : Fin k) := cellSandwich C (profileCell G a i) (profileCell_measurable hG a i)
  let q := profileMass (equilibriumLaw p d) G a
  have hprob : IsProbabilityMeasure (equilibriumLaw p d) := certified_equilibrium_probability p d hd
  let := hprob
  have hS (i : Fin k) : (S i).IsPositive := cellSandwich_positive _ _ _
  have hs (i : Fin k) : HasSum (SFLean.Full.Entropy.diagonal (coordinateBasis ℕ) (S i)) (q i) :=
    cellSandwich_hasSum γ hv hγ.1 hγ.2.1 _ (profileCell_measurable hG a i)
      (measure_ne_top (equilibriumLaw p d) _)
  let T (i : Fin k) := normalizedCell (S i) D (q i)
  refine ⟨T, fun i => normalizedCell_density (hS i) (hs i) hD, ?_, ?_⟩
  · intro i hi m n
    refine ⟨profileCell_matrix_integrable p d G a i m n, ?_⟩
    rw [show T i = normalizedCell (S i) D (q i) from rfl,
      normalizedCell_pair hi]
    exact congrArg (fun z : ℂ => z / (q i : ℂ))
      (cellSandwich_basis hv γ.weight hγ.1 hγ.2.1 _ _ m n)
  · intro c m n
    rw [mixture_normalizedCell S D q c hS hs (fun _ => ENNReal.toReal_nonneg)]
    simp only [sum_apply, inner_sum, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_apply, inner_smul_right, RCLike.ofReal_eq_complex_ofReal]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℂ => (c i : ℂ) * z)
      (cellSandwich_basis hv γ.weight hγ.1 hγ.2.1 _ _ m n)

/-- Scalar companion pairing supplies the tilted member of the common ensemble. -/
theorem PositionCellOperatorsStatement_of_pair
    (hpair : CompanionEigenPairStatement) : PositionCellOperatorsStatement := by
  intro p d hp hd hhalf G hG hsym k a ha hcover τ hτ hc r hr hrep
  classical
  obtain ⟨T, hT, hrepT, hsum⟩ := position_cells p d hp hd hG k a ha hcover r.second hr.2.1
  have hv := (hd.1 p.N hp.2.1 hd.2.2.2.2 (fun _ => 0) zero_boundedField).2.2.1
  have hγ := (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) zero_boundedField).2.1
  have hcov : range G ⊆ range a := hcover.symm.subset
  have hprob := certified_equilibrium_probability p d hd
  let := hprob
  let q := profileMass (equilibriumLaw p d) G a
  have hM : tiltMoment p d G = finiteMoment q a :=
    (finiteProfile_moment (equilibriumLaw p d) hG a ha hcov).2
  refine ⟨T, hT, hrepT, ?_, ?_⟩
  · apply operator_matrix_ext
    intro m n
    have hq : finiteTilt q a = fun i => q i * (Real.exp (2 * a i) / finiteMoment q a) := by
      funext i
      simp only [finiteTilt, mul_div_assoc]
    rw [hrep.1, hq, hsum]
    have hi := finiteProfile_weighted_integral hG a ha hcov
      (fun t => (Real.exp (2 * t) : ℂ))
      (SFLean.Full.W.THW007.scalar_pair_integrable
        (d.eigenjet p.N (fun _ => 0) m).1 (d.eigenjet p.N (fun _ => 0) n).1)
    rw [hpair p d hp hd hhalf G hG hsym
      (hcover ▸ finite_range a) τ hτ hc m n, hi.2, hM,
      Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.ofReal_div]
    ring
  · have hq : q = fun i => q i * 1 := by simp only [mul_one]
    apply operator_matrix_ext
    intro m n
    rw [hrep.2, certified_gibbs_pair p d hp hd]
    change _ = inner ℂ (coordinateBasis ℕ m) (mixture q T (coordinateBasis ℕ n))
    rw [hq, hsum]
    simp only [Complex.ofReal_one, one_mul]
    rw [← Finset.mul_sum, ← finiteProfile_integral hG a ha hcov
      (SFLean.Full.W.THW007.scalar_pair_integrable
        (d.eigenjet p.N (fun _ => 0) m).1 (d.eigenjet p.N (fun _ => 0) n).1),
      ← SFLean.Full.W.THW007.scalar_inner_integral]
    by_cases hmn : m = n
    · subst m
      rw [show (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight n) : ℂ) *
          (Real.sqrt ((gibbs p d p.N (fun _ => 0)).weight n) : ℂ) =
            ((gibbs p d p.N (fun _ => 0)).weight n : ℂ) by
        exact_mod_cast Real.mul_self_sqrt (hγ.1 n)]
    · rw [hv.inner_eq_zero hmn]
      simp only [mul_zero]

end SFLean.Full.W.RESID214
