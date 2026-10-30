module

public import SFLean.W.ACAL43.Classical
public import SFLean.Full.Contrib.ACAL.Quantum
public import SFLean.W.THW023.StateLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal

namespace SFLean.Full.W.ACAL43
open SFLean.Full.Entropy
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def profileCell {α : Type*} {k : ℕ} (G : α → ℝ) (a : Fin k → ℝ)
    (i : Fin k) : Set α := {x | G x = a i}

def profileMass {α : Type*} [MeasurableSpace α] {k : ℕ}
    (μ : Measure α) (G : α → ℝ) (a : Fin k → ℝ) (i : Fin k) : ℝ :=
  (μ (profileCell G a i)).toReal

theorem finiteProfile_values {α : Type*} (G : α → ℝ) (hf : (range G).Finite) :
    ∃ k : ℕ, ∃ a : Fin k → ℝ, Function.Injective a ∧ range a = range G := by
  let := hf.fintype
  let e := (Fintype.equivFin (range G)).symm
  refine ⟨Fintype.card (range G), fun i => (e i).val,
    Subtype.val_injective.comp e.injective, ?_⟩
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    exact (e i).property
  · intro hy
    obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
    exact ⟨i, congrArg Subtype.val hi⟩

theorem profileCell_measurable {α : Type*} [MeasurableSpace α] {k : ℕ}
    {G : α → ℝ} (hG : Measurable G) (a : Fin k → ℝ) (i : Fin k) :
    MeasurableSet (profileCell G a i) := measurableSet_eq_fun hG measurable_const

theorem profileCell_symmetric {N k : ℕ} {G : Config N → ℝ}
    (hG : symmetricReal N G) (a : Fin k → ℝ) (i : Fin k)
    (π : Equiv.Perm (Fin N)) (X : Config N) :
    (fun j => X (π j)) ∈ profileCell G a i ↔ X ∈ profileCell G a i := by
  change G (fun j => X (π j)) = a i ↔ G X = a i
  rw [hG π X]

theorem profileCell_matrix_integrable (p : Parameters) (d : ThermalData p.geometry)
    {k : ℕ} (G : Config p.N → ℝ) (a : Fin k → ℝ) (i : Fin k) (m n : ℕ) :
    Integrable (fun X => star ((d.eigenjet p.N (fun _ => 0) m).1 X) *
      (d.eigenjet p.N (fun _ => 0) n).1 X)
      ((configLaw p.geometry p.N).restrict (profileCell G a i)) := by
  have hi : Integrable (fun X => inner ℂ
      ((d.eigenjet p.N (fun _ => 0) m).1 X) ((d.eigenjet p.N (fun _ => 0) n).1 X))
      ((configLaw p.geometry p.N).restrict (profileCell G a i)) :=
    (L2.integrable_inner (d.eigenjet p.N (fun _ => 0) m).1
      (d.eigenjet p.N (fun _ => 0) n).1).mono_measure Measure.restrict_le_self
  simpa only [RCLike.inner_apply, starRingEnd_apply, mul_comm] using hi

theorem integral_finiteProfile {α : Type*} [MeasurableSpace α] {k : ℕ}
    (μ : Measure α) [IsFiniteMeasure μ] {G : α → ℝ} (hG : Measurable G)
    (a : Fin k → ℝ) (ha : Function.Injective a) (hcover : range G ⊆ range a)
    (H : ℝ → ℝ) :
    Integrable (fun x => H (G x)) μ ∧
      (∫ x, H (G x) ∂μ) = ∑ i, profileMass μ G a i * H (a i) := by
  have hc (i : Fin k) : MeasurableSet (profileCell G a i) :=
    profileCell_measurable hG a i
  have hi (i : Fin k) : Integrable ((profileCell G a i).indicator
      (fun _ : α => H (a i))) μ := (integrable_const _).indicator (hc i)
  have heq : (fun x => H (G x)) =
      fun x => ∑ i, (profileCell G a i).indicator (fun _ : α => H (a i)) x := by
    funext x
    obtain ⟨i, hix⟩ := hcover ⟨x, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp [profileCell, hix]
    · intro j _ hji
      have hjx : G x ≠ a j := by
        intro hj
        exact hji (ha (hj.symm.trans hix.symm))
      simp [profileCell, hjx]
    · simp
  constructor
  · rw [heq]
    exact integrable_finsetSum _ (fun i _ => hi i)
  · rw [heq, integral_finsetSum _ (fun i _ => hi i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_indicator (hc i), integral_const]
    simp [profileMass, Measure.real, smul_eq_mul]

theorem profileMass_probability {α : Type*} [MeasurableSpace α] {k : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] {G : α → ℝ} (hG : Measurable G)
    (a : Fin k → ℝ) (ha : Function.Injective a) (hcover : range G ⊆ range a) :
    ProbabilityWeights (profileMass μ G a) := by
  refine ⟨fun _ => ENNReal.toReal_nonneg, ?_⟩
  have h := (integral_finiteProfile μ hG a ha hcover (fun _ => 1)).2
  simpa only [mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul]
    using h.symm

theorem finiteProfile_moment {α : Type*} [MeasurableSpace α] {k : ℕ}
    (μ : Measure α) [IsFiniteMeasure μ] {G : α → ℝ} (hG : Measurable G)
    (a : Fin k → ℝ) (ha : Function.Injective a) (hcover : range G ⊆ range a) :
    Integrable (fun x => Real.exp (2 * G x)) μ ∧
      (∫ x, Real.exp (2 * G x) ∂μ) = finiteMoment (profileMass μ G a) a :=
  integral_finiteProfile μ hG a ha hcover (fun t => Real.exp (2 * t))

theorem finiteProfile_cost {α : Type*} [MeasurableSpace α] {k : ℕ}
    (μ : Measure α) [IsProbabilityMeasure μ] {G : α → ℝ} (hG : Measurable G)
    (a : Fin k → ℝ) (ha : Function.Injective a) (hcover : range G ⊆ range a) :
    finiteCost (profileMass μ G a) a =
      2 * ((∫ x, G x * Real.exp (2 * G x) ∂μ) /
        (∫ x, Real.exp (2 * G x) ∂μ)) -
          Real.log (∫ x, Real.exp (2 * G x) ∂μ) := by
  have hm := (finiteProfile_moment μ hG a ha hcover).2
  have hw := (integral_finiteProfile μ hG a ha hcover
    (fun t => t * Real.exp (2 * t))).2
  rw [hm, hw]
  unfold finiteCost finiteTilt
  congr 1
  congr 1
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem certified_equilibrium_probability (p : Parameters) (d : ThermalData p.geometry)
    (hd : SFLean.Full.Fix2.THM1.GibbsCertificationStatementV2 p d) :
    IsProbabilityMeasure (equilibriumLaw p d) := by
  have hzero : boundedField (fun _ : Point => 0) :=
    ⟨measurable_const, 0, le_rfl, by simp⟩
  exact (SFLean.Full.W.THW023.StateLawStatement_holds _ _ _ _ _
    (hd.2.2.1 p.N hd.2.2.2.2 (fun _ => 0) hzero).2.1).1

end SFLean.Full.W.ACAL43
