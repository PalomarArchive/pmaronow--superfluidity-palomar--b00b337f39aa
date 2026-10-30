module

public import SFLean.W.UFK19O.WeightDictionary
public import SFLean.W.UFK12S.PathSplit
public import SFLean.W.UFK19S.KernelComparison
public import SFLean.W.UFK07S.Close

@[expose] public section

/-! Mixed bridge comparison: the weighted kernel at time s+t against the convolution of the
weighted kernel at time s with the zero-field kernel at time t. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK19O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

omit [DecidableEq ι] in
/-- Pathwise comparison of the full weight with the weight that keeps the field only on the
first piece. -/
theorem weightF_split_bounds (G : Set (Periodic ι L))
    (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hbound : ∀ x, |V x| ≤ M)
    (s t : Duration) (p : C(Time, ι → ℝ)) :
    weightF L G V (addDuration s t) p ≤ ENNReal.ofReal (Real.exp (M*t.val)) *
        splitF s t (weightF L G V s) (weightF L G (fun _ => 0) t) p ∧
      splitF s t (weightF L G V s) (weightF L G (fun _ => 0) t) p ≤
        ENNReal.ofReal (Real.exp (M*t.val)) * weightF L G V (addDuration s t) p := by
  have hsplit := UFK12S.pathWeight_split G V hV M hbound s t (projPath L p)
  set a := pathWeight G V s (fun u => projPath L p (prefixTime s t u)) with ha
  set q : Time → Periodic ι L := fun u => projPath L p (suffixTime s t u) with hq
  have hqm : Measurable q := by
    rw [hq]
    exact ((projPath L p).continuous.comp (by unfold suffixTime; fun_prop)).measurable
  have hsand := UFK19S.pathWeight_sandwich G V M hbound t q
    (HFKA.timePotential_integrable V hV M hbound q hqm)
  have ha0 : 0 ≤ a := HFKA.pathWeight_nonneg G V s _
  have hb0 : 0 ≤ pathWeight G (fun _ => 0) t q := HFKA.pathWeight_nonneg _ _ t _
  have hfull : weightF L G V (addDuration s t) p =
      ENNReal.ofReal (a * pathWeight G V t q) := by
    unfold weightF
    rw [hsplit]
  have hmix : splitF s t (weightF L G V s) (weightF L G (fun _ => 0) t) p =
      ENNReal.ofReal (a * pathWeight G (fun _ => 0) t q) := by
    unfold splitF weightF
    rw [ENNReal.ofReal_mul ha0]
    rfl
  have he : 0 ≤ Real.exp (M*t.val) := Real.exp_nonneg _
  have hee : Real.exp (M*t.val) * Real.exp (-M*t.val) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hfull, hmix, ← ENNReal.ofReal_mul he, ← ENNReal.ofReal_mul he]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    calc
      a * pathWeight G V t q ≤ a * (Real.exp (M*t.val) * pathWeight G (fun _ => 0) t q) :=
        mul_le_mul_of_nonneg_left hsand.2 ha0
      _ = _ := by ring
  · apply ENNReal.ofReal_le_ofReal
    have h1 : pathWeight G (fun _ => 0) t q ≤ Real.exp (M*t.val) * pathWeight G V t q := by
      have h2 := mul_le_mul_of_nonneg_left hsand.1 he
      rw [← mul_assoc, hee, one_mul] at h2
      exact h2
    calc
      a * pathWeight G (fun _ => 0) t q ≤ a * (Real.exp (M*t.val) * pathWeight G V t q) :=
        mul_le_mul_of_nonneg_left h1 ha0
      _ = _ := by ring

variable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Periodic ι L)) (hG : IsOpen G)
  (V : Periodic ι L → ℝ) (hV : Measurable V) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, |V x| ≤ M)

/-- The mixed periodic convolution mass. -/
def mixedMass (s t : Duration) (x y : Periodic ι L) : ℝ≥0∞ :=
  ∫⁻ z, periodicMass ι L κ G V s x z * periodicMass ι L κ G (fun _ => 0) t z y ∂periodicLaw ι L

include hκ hG hV hbound in
theorem periodicMass_mixed_bounds (s t : Duration) (x y : Periodic ι L) :
    periodicMass ι L κ G V (addDuration s t) x y ≤
        ENNReal.ofReal (Real.exp (M*t.val)) * mixedMass κ G V s t x y ∧
      mixedMass κ G V s t x y ≤
        ENNReal.ofReal (Real.exp (M*t.val)) * periodicMass ι L κ G V (addDuration s t) x y := by
  have hzb : ∀ x : Periodic ι L, |(fun _ : Periodic ι L => (0 : ℝ)) x| ≤ 0 := by intro _; simp
  have hconv : mixedMass κ G V s t x y =
      latticeM L κ (splitF s t (weightF L G V s) (weightF L G (fun _ => 0) t)) (addDuration s t)
        (periodicRepresentative ι L x) (periodicRepresentative ι L y) :=
    periodicMass_split_convolution κ hκ G hG V hV M hbound (fun _ => 0) measurable_const 0 hzb
      s t x y
  have hfull := periodicMass_eq_latticeM κ hκ G hG V hV M hbound (addDuration s t) x y
  have hm₁ := measurable_weightF G hG V hV M hbound (addDuration s t)
  have hm₂ := measurable_splitF s t (measurable_weightF G hG V hV M hbound s)
    (measurable_weightF G hG (fun _ => 0) measurable_const 0 hzb t)
  rw [hconv, hfull]
  exact ⟨latticeM_mono κ hm₂ _ (fun p => (weightF_split_bounds G V hV M hbound s t p).1) _ _ _,
    latticeM_mono κ hm₁ _ (fun p => (weightF_split_bounds G V hV M hbound s t p).2) _ _ _⟩

include hκ hG hV hbound in
theorem mixedMass_le_zero (s t : Duration) (x y : Periodic ι L) :
    mixedMass κ G V s t x y ≤ ENNReal.ofReal (Real.exp (M*s.val)) *
      periodicMass ι L κ G (fun _ => 0) (addDuration s t) x y := by
  have hconv := UFK07S.PeriodicZeroMassConvolutionStatement_holds ι L κ hκ G hG s t x y
  change _ ≤ _ * periodicMass ι L κ G (fun _ => 0) ⟨s.val+t.val, add_pos s.property t.property⟩ x y
  rw [hconv, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold mixedMass
  apply lintegral_mono
  intro z
  dsimp only
  rw [← mul_assoc]
  gcongr
  exact (UFK19S.periodicMass_sandwich ι L κ hκ G hG V hV M hbound s x z).2

end SFLean.Full.W.UFK19O
