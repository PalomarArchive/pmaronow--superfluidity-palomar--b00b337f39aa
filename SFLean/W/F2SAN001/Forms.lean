module

public import SFLean.W.F2SAN001.Core
public import SFLean.Full.Operators.Foundation
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators Topology

namespace SFLean.Full.W.F2SAN001
open SFLean.Full.Fix2.SAND SFLean.Full.Thermal.Sandwich

variable {X : Type} [MeasurableSpace X] {N C d : ℕ}
variable (B : ColorGeometry X N C)

def sectorJetKinetic (c₁ : ℝ) (σ : Assignment N C) (u : SectorJet (d := d) B σ) : ℝ :=
  ∑ i, kineticCoefficient c₁ σ i * ∑ j, ‖u (some (i,j))‖ ^ 2

def sectorJetValue (c₁ : ℝ) (σ : Assignment N C) (u : SectorJet (d := d) B σ) : ℝ :=
  sectorJetKinetic B c₁ σ u + sectorGap B σ * ‖u none‖ ^ 2

def sectorJetPair (c₁ : ℝ) (σ : Assignment N C)
    (u v : SectorJet (d := d) B σ) : ℂ :=
  (∑ i, (kineticCoefficient c₁ σ i : ℂ) *
    ∑ j, inner ℂ (u (some (i,j))) (v (some (i,j)))) +
    (sectorGap B σ : ℂ) * inner ℂ (u none) (v none)

theorem kineticCoefficient_bounds (c₁ : ℝ) (hc : 1 ≤ c₁) (σ : Assignment N C)
    (i : Fin N) : 1 ≤ kineticCoefficient c₁ σ i ∧ kineticCoefficient c₁ σ i ≤ c₁ := by
  cases h : σ i <;> simp [kineticCoefficient, h, hc]

theorem sectorJet_norm_sq (σ : Assignment N C) (u : SectorJet (d := d) B σ) :
    ‖u‖ ^ 2 = ‖u none‖ ^ 2 + ∑ i : Fin N, ∑ j : Fin d, ‖u (some (i,j))‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option, Fintype.sum_prod_type]

theorem sectorJetKinetic_bounds (c₁ : ℝ) (hc : 1 ≤ c₁) (σ : Assignment N C)
    (u : SectorJet (d := d) B σ) :
    (∑ i : Fin N, ∑ j : Fin d, ‖u (some (i,j))‖ ^ 2) ≤ sectorJetKinetic B c₁ σ u ∧
    sectorJetKinetic B c₁ σ u ≤ c₁ * ∑ i : Fin N, ∑ j : Fin d, ‖u (some (i,j))‖ ^ 2 := by
  have hn (i : Fin N) : 0 ≤ ∑ j : Fin d, ‖u (some (i,j))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · apply Finset.sum_le_sum
    intro i _
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (kineticCoefficient_bounds c₁ hc σ i).1 (hn i)
  · unfold sectorJetKinetic
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (kineticCoefficient_bounds c₁ hc σ i).2 (hn i)

theorem sectorJet_shift_eq (c₁ : ℝ) (σ : Assignment N C)
    (u : SectorJet (d := d) B σ) :
    sectorJetValue B c₁ σ u + (1 - sectorGap B σ) * ‖u none‖ ^ 2 =
      sectorJetKinetic B c₁ σ u + ‖u none‖ ^ 2 := by
  unfold sectorJetValue
  ring

theorem sectorJet_shift_bounds (c₁ : ℝ) (hc : 1 ≤ c₁) (σ : Assignment N C)
    (u : SectorJet (d := d) B σ) :
    0 ≤ sectorJetValue B c₁ σ u + (1 - sectorGap B σ) * ‖u none‖ ^ 2 ∧
    ‖u‖ ^ 2 ≤ sectorJetValue B c₁ σ u + (1 - sectorGap B σ) * ‖u none‖ ^ 2 ∧
    sectorJetValue B c₁ σ u + (1 - sectorGap B σ) * ‖u none‖ ^ 2 ≤ c₁ * ‖u‖ ^ 2 := by
  rw [sectorJet_shift_eq]
  obtain ⟨hlo, hup⟩ := sectorJetKinetic_bounds B c₁ hc σ u
  have hn : 0 ≤ ∑ i : Fin N, ∑ j : Fin d, ‖u (some (i,j))‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖u none‖)
  have he := sectorJet_norm_sq B σ u
  constructor
  · linarith [sq_nonneg ‖u none‖]
  · constructor <;> nlinarith

theorem sectorJetPair_self (c₁ : ℝ) (σ : Assignment N C)
    (u : SectorJet (d := d) B σ) :
    sectorJetPair B c₁ σ u u = (sectorJetValue B c₁ σ u : ℂ) := by
  simp only [sectorJetPair, sectorJetValue, sectorJetKinetic, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem sectorJetPair_conj (c₁ : ℝ) (σ : Assignment N C)
    (u v : SectorJet (d := d) B σ) :
    sectorJetPair B c₁ σ u v = star (sectorJetPair B c₁ σ v u) := by
  simp [sectorJetPair, inner_conj_symm]

theorem sectorJetPair_add_right (c₁ : ℝ) (σ : Assignment N C)
    (u v w : SectorJet (d := d) B σ) :
    sectorJetPair B c₁ σ u (v + w) =
      sectorJetPair B c₁ σ u v + sectorJetPair B c₁ σ u w := by
  simp only [sectorJetPair, PiLp.add_apply, inner_add_right,
    Finset.sum_add_distrib, mul_add]
  ring

theorem sectorJetPair_smul_right (c₁ : ℝ) (σ : Assignment N C) (c : ℂ)
    (u v : SectorJet (d := d) B σ) :
    sectorJetPair B c₁ σ u (c • v) = c * sectorJetPair B c₁ σ u v := by
  simp only [sectorJetPair, PiLp.smul_apply, inner_smul_right,
    mul_add, Finset.mul_sum, mul_left_comm]

theorem sectorJetPair_assembled (c₁ : ℝ) (σ : Assignment N C)
    (grad : SectorSpace B σ → (Fin N × Fin d) → SectorSpace B σ)
    (f g : SectorSpace B σ) :
    sectorJetPair B c₁ σ (assembledJet B σ f (grad f)) (assembledJet B σ g (grad g)) =
      sectorKineticPair B c₁ σ grad f g := rfl

theorem sectorJetPair_laws (c₁ : ℝ) (σ : Assignment N C)
    (S : Set (SectorJet (d := d) B σ)) :
    SFLean.Full.Operators.FormPairLaws S (sectorJetPair B c₁ σ) (sectorJetValue B c₁ σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u _
    exact sectorJetPair_self B c₁ σ u
  · intro u _ v _
    exact sectorJetPair_conj B c₁ σ u v
  · intro u _ v _ w _
    exact sectorJetPair_add_right B c₁ σ u v w
  · intro c u _ v _
    exact sectorJetPair_smul_right B c₁ σ c u v

theorem sectorClosedForm_of_injective [MetricSpace X] (R : FlatCharts X d)
    (c₁ : ℝ) (hc : 1 ≤ c₁) (σ : Assignment N C)
    (hi : Set.InjOn (fun u : SectorJet (d := d) B σ => u none)
      (closure (sectorSmoothCore B R σ))) :
    SFLean.Full.Operators.IsClosedForm (closure (sectorSmoothCore B R σ))
      (sectorJetValue B c₁ σ) := by
  refine ⟨isClosed_closure, ⟨sectorClosedJets B R σ, sectorClosedJets_carrier B R σ⟩,
    hi, 1 - sectorGap B σ, 1, c₁, zero_lt_one, lt_of_lt_of_le zero_lt_one hc, ?_⟩
  intro u _
  simpa only [SFLean.Full.Operators.scalar, one_mul] using sectorJet_shift_bounds B c₁ hc σ u

end SFLean.Full.W.F2SAN001
