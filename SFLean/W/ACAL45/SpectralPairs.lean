module

public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.THX002.KernelPair
public import SFLean.W.ENW015.FlaggedSpectralLift
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace SFLean.Full.W.ACAL45
open SFLean.Full.Thermal.Energy

theorem hilbertBasis_countable_of_separable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [TopologicalSpace.SeparableSpace E] {I : Type*} (b : HilbertBasis I ℂ E) :
    Countable I := by
  have hb : Pairwise (fun i j => Disjoint
      (Metric.ball (b i) (1 / 2)) (Metric.ball (b j) (1 / 2))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hd : dist (b i) (b j) < 1 := by
      have hi : dist (b i) x < 1 / 2 := by simpa [dist_comm] using hxi
      have hj : dist x (b j) < 1 / 2 := hxj
      linarith [dist_triangle (b i) x (b j)]
    rw [dist_eq_norm] at hd
    have hs := norm_sub_sq (𝕜 := ℂ) (b i) (b j)
    rw [b.orthonormal.norm_eq_one, b.orthonormal.norm_eq_one,
      b.orthonormal.inner_eq_zero hij] at hs
    norm_num at hs
    nlinarith [norm_nonneg (b i - b j)]
  exact hb.countable_of_isOpen_disjoint (fun _ => Metric.isOpen_ball)
    (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)

theorem nat_hilbertBasis_of_orthonormal
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] (v : ℕ → E) (hv : Orthonormal ℂ v) :
    Nonempty (HilbertBasis ℕ ℂ E) := by
  classical
  obtain ⟨I, b, _⟩ := exists_hilbertBasis ℂ E
  have : Countable I := hilbertBasis_countable_of_separable b
  have : Infinite I := by
    apply not_finite_iff_infinite.mp
    intro hI
    let := Fintype.ofFinite I
    let : FiniteDimensional ℂ E := b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
    have : Finite ℕ := hv.linearIndependent.finite
    exact not_finite ℕ
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℕ ≃ I))
  exact ⟨HilbertBasis.mk (b.orthonormal.comp e e.injective) (by
    rw [e.surjective.range_comp, b.dense_span])⟩

theorem certified_nat_hilbertBasis (p : Parameters) (d : ThermalData p.geometry)
    (hp : parametersValid p) (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d) :
    Nonempty (HilbertBasis ℕ ℂ (Scalar p.geometry p.N)) := by
  have hW : boundedField (fun _ : Point => 0) := by
    refine ⟨measurable_const, 0, le_rfl, ?_⟩
    simp
  obtain ⟨_, _, hv, _⟩ := hd.1 p.N hp.2.1 hd.2.2.2.2 (fun _ => 0) hW
  let : SigmaFinite (configLaw p.geometry p.N) := THX002.configLaw_sigmaFinite _ _
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (Scalar p.geometry p.N) := by
    dsimp [Scalar]
    infer_instance
  exact nat_hilbertBasis_of_orthonormal _ hv

theorem state_relativePair_exists {g : Geometry} {j : ℕ}
    (a : HilbertBasis ℕ ℂ (Scalar g j)) (σ ρ : State g j)
    (hσ : spectralStateValid σ) (hρ : spectralStateValid ρ) :
    ∃ r : SFLean.Full.Entropy.RelativePair (Scalar g j),
      r.Valid a ∧ r.first = THX002.stateOperator σ ∧ r.second = THX002.stateOperator ρ := by
  have hs := THX002.stateOperator_density hσ a
  have ht := THX002.stateOperator_density hρ a
  obtain ⟨b, w, hw⟩ := ENW015.exists_nat_spectral a _ hs
  obtain ⟨c, z, hz⟩ := ENW015.exists_nat_spectral a _ ht
  exact ⟨⟨THX002.stateOperator σ, THX002.stateOperator ρ, b, c, w, z⟩,
    ⟨hs, ht, hw, hz⟩, rfl, rfl⟩

end SFLean.Full.W.ACAL45
