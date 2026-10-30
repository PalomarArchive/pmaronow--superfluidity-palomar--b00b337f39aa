module

public import SFLean.W.RESID215.FormParseval
public import SFLean.W.RESID215.Entropy

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.RESID215
open SFLean.Full.Entropy
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.Contrib.ACAL43 SFLean.Full.W.ACAL43

theorem statePair_diagonal_hasSum {g : Geometry} {j : ℕ} {σ : State g j}
    (hσ : spectralStateValid σ) (u : Scalar g j) :
    HasSum (fun k => σ.weight k * ‖inner ℂ u (σ.vector k).1‖ ^ 2)
      (statePair σ u u).re := by
  rw [← SFLean.Full.W.THX002.stateOperator_pair hσ]
  exact SFLean.Full.W.THW009.weightedRank_diagonal_hasSum σ.weight _
    (SFLean.Full.W.THX002.stateOperator_summable hσ) u

theorem state_spectral_energy_hasSum {g : Geometry} {j : ℕ} {r : ℝ}
    {σ : State g j} (hσ : stateValid r univ σ) (hk : finiteKinetic σ)
    {v : ℕ → Jet g j} {e : ℕ → ℝ}
    (hv : Orthonormal ℂ (fun k => (v k).1))
    (he : ∀ k, weakEigenvector g r j (fun _ => 0) (e k) (v k))
    (hc : closure (Submodule.span ℂ (range (fun k => (v k).1))) =
      scalarCarrier g r j true) :
    HasSum (fun k => e k * (statePair σ (v k).1 (v k).1).re) (stateKinetic σ) := by
  have hrow (i : ℕ) : HasSum
      (fun k => σ.weight i * (e k * ‖inner ℂ (v k).1 (σ.vector i).1‖ ^ 2))
      (σ.weight i * kinetic (σ.vector i)) := by
    by_cases hi : 0 < σ.weight i
    · exact (kinetic_spectral_hasSum hv he hc _ (hσ.2.2.1 i hi).1).mul_left _
    · have hz : σ.weight i = 0 := le_antisymm (le_of_not_gt hi) (hσ.1 i)
      simp [hz]
  let f : ℕ × ℕ → ℝ := fun z =>
    σ.weight z.1 * (e z.2 * ‖inner ℂ (v z.2).1 (σ.vector z.1).1‖ ^ 2)
  have he0 (k : ℕ) : 0 ≤ e k := by
    rw [SFLean.Full.W.THX005.eigenvalue_eq_fieldEnergy (he k) (hv.norm_eq_one k),
      zero_fieldEnergy]
    exact kinetic_nonneg _
  have hf : Summable f := (summable_prod_of_nonneg
    (fun z => mul_nonneg (hσ.1 z.1) (mul_nonneg (he0 z.2) (sq_nonneg _)))).mpr
      ⟨fun i => (hrow i).summable,
        by simpa only [finiteKinetic, f, (hrow _).tsum_eq] using hk⟩
  have hcol (k : ℕ) : HasSum (fun i => f (i,k))
      (e k * (statePair σ (v k).1 (v k).1).re) := by
    convert (statePair_diagonal_hasSum
      (SFLean.Full.W.THW016.stateValid_spectral hσ) (v k).1).mul_left (e k) using 1
    funext i
    dsimp only [f]
    ring
  have hs : HasSum (fun k => ∑' i, f (i,k)) (stateKinetic σ) := by
    have hh := hf.prod_symm.prod.hasSum
    have ht : (∑' k, ∑' i, f (i,k)) = stateKinetic σ := by
      rw [hf.tsum_comm]
      exact tsum_congr fun i => (hrow i).tsum_eq
    exact ht ▸ hh
  simpa only [(hcol _).tsum_eq] using hs

theorem represented_energy_hasSum (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d)
    (τ : State p.geometry p.N) (hτ : stateValid (radius p) univ τ)
    (hk : finiteKinetic τ) (r : RelativePair (Hilbert ℕ))
    (hrep : CoordinatePairRepresents p d τ r) :
    HasSum (fun k =>
      (spectralLevel p.geometry (radius p) p.N (fun _ => 0) k).toReal *
        diagonal (coordinateBasis ℕ) r.first k) (stateKinetic τ) := by
  obtain ⟨_, he, hv, hc⟩ := hd.1 p.N hp.2.1 hd.2.2.2.2
    (fun _ => 0) zero_boundedField
  have hh := state_spectral_energy_hasSum hτ hk hv he hc
  simpa only [SFLean.Full.Entropy.diagonal, hrep.1] using hh

theorem CoordinateThermodynamicsStatement_holds :
    SFLean.Full.Contrib.ACAL43.CoordinateThermodynamicsStatement := by
  intro p d hp hd τ hτ hk hs r _hr hrep
  have hS := represented_entropy_hasSum p d hp hd τ hτ hs r hrep
  have hE := represented_energy_hasSum p d hp hd τ hτ hk r hrep
  exact ⟨hS.summable, hS.tsum_eq, hE.summable, hE.tsum_eq⟩

end SFLean.Full.W.RESID215
