module

public import SFLean.Full.Contrib.CFD23.Model

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD23
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib
open SFLean.Full.Contrib.CFD23

def coordinateDomain (q : SUPC.Job) (r : ℝ) (j : ℕ) :
    Set (BHYP.Euclidean (Direction j)) :=
  (SFLean.Full.W.DEDUP01.configAmbient j).symm ⁻¹'
    allowed (CFD.energy q).geometry r j univ

def coordinateField (j : ℕ) (W : Point → ℝ) : BHYP.Euclidean (Direction j) → ℝ :=
  fun Z => -particleSum W ((SFLean.Full.W.DEDUP01.configAmbient j).symm Z)

theorem coordinateDomain_open (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) : IsOpen (coordinateDomain q r j) :=
  (SFLean.Full.W.THW018.allowed_isOpen _ hp.1 r j).preimage
    (SFLean.Full.W.DEDUP01.configAmbient j).symm.continuous

theorem coordinateField_measurable (j : ℕ) (W : Point → ℝ) (hW : boundedField W) :
    Measurable (coordinateField j W) := by
  unfold coordinateField particleSum
  apply Measurable.neg
  exact Finset.measurable_sum _ fun i _ => hW.1.comp (by fun_prop)

theorem coordinateField_bound (j : ℕ) (W : Point → ℝ) (M : ℝ)
    (hM : ∀ x, 0 ≤ W x ∧ W x ≤ M) (Z : BHYP.Euclidean (Direction j)) :
    |coordinateField j W Z| ≤ (j : ℝ) * M := by
  have h0 : 0 ≤ particleSum W ((SFLean.Full.W.DEDUP01.configAmbient j).symm Z) :=
    Finset.sum_nonneg fun i _ => (hM _).1
  rw [coordinateField, abs_neg, abs_of_nonneg h0]
  exact (Finset.sum_le_sum (fun (i : Fin j) _ => (hM _).2)).trans_eq (by simp)

/-- H-FK applies on the literal flattened labelled configuration domain. -/
theorem coordinateKernel_energy (h : BHYP.FeynmanKacStatement)
    (q : SUPC.Job) (hp : parametersValid (CFD.energy q))
    (r : ℝ) (j : ℕ) (W : Point → ℝ) (hW : boundedField W) :
    ∃ M : ℝ, 0 ≤ M ∧ BHYP.KernelEnergyStatement
      (BHYP.euclideanLaw (Direction j))
      (BHYP.euclideanFormDomain (Direction j) (coordinateDomain q r j))
      (BHYP.scalarForm (BHYP.euclideanLaw (Direction j)) (fun _ => 1) (coordinateField j W))
      (BHYP.euclideanKernel (Direction j) (fun _ => 1)
        (coordinateDomain q r j) (coordinateField j W)) M := by
  obtain ⟨M, hM0, hM⟩ := hW.2
  refine ⟨(j : ℝ)*M, mul_nonneg (Nat.cast_nonneg _) hM0, ?_⟩
  exact h.1 (Direction j) (fun _ => 1) (fun _ => zero_lt_one)
    (coordinateDomain q r j) (coordinateDomain_open q hp r j)
    (coordinateField j W) (coordinateField_measurable j W hW)
    ((j : ℝ)*M) (mul_nonneg (Nat.cast_nonneg _) hM0) (coordinateField_bound j W M hM)

theorem containerFieldKernel_eq (q : SUPC.Job) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (t : ℝ) (ht : 0 < t) (X Y : Config j) :
    (containerFieldKernel q).labelled r j W t X Y =
      (BHYP.euclideanKernel (Direction j) (fun _ => 1)
        (coordinateDomain q r j) (coordinateField j W) ⟨t, ht⟩
        (SFLean.Full.W.DEDUP01.configAmbient j X)
        (SFLean.Full.W.DEDUP01.configAmbient j Y)).re := by
  simp only [containerFieldKernel, ht, ↓reduceDIte]
  rfl

theorem containerFieldKernel_nonneg (q : SUPC.Job) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (t : ℝ) (X Y : Config j) :
    0 ≤ (containerFieldKernel q).labelled r j W t X Y := by
  dsimp only [containerFieldKernel]
  split_ifs with ht
  · change 0 ≤ BHYP.gaussianDensity (Direction j) (fun _ => 1) ⟨t, ht⟩ _ _ * _
    apply mul_nonneg
    · apply Finset.prod_nonneg
      intro p _
      apply mul_nonneg
      · exact Real.rpow_nonneg (by positivity) _
      · exact (Real.exp_pos _).le
    · apply integral_nonneg
      intro noise
      dsimp only [BHYP.pathWeight]
      split_ifs <;> positivity
  · exact le_rfl

theorem splitKernel_nonneg (q : SUPC.Job) (r : ℝ) (j : ℕ)
    (W : Point → ℝ) (t : ℝ) (X Y : Config j) :
    0 ≤ splitKernel (CFD.energy q).geometry (containerFieldKernel q) r j W t X Y :=
  integral_nonneg fun Z => mul_nonneg
    (containerFieldKernel_nonneg q r j W (t/2) X Z)
    (containerFieldKernel_nonneg q r j W (t/2) Z Y)

end SFLean.Full.W.CFD23
