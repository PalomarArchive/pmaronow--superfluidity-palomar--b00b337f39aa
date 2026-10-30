module

public import SFLean.W.THW071.ColorFactors
public import SFLean.W.THW061.ColorEnergy

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD27
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071

def choice (m : Masks) (b : Bool) (x : Point) : ℝ :=
  if b then m.inside x else m.outside x

def choiceDerivative (m : Masks) (b : Bool) (c : Fin 3) (x : Point) : ℝ :=
  if b then fderiv ℝ m.inside x (Pi.single c 1)
  else fderiv ℝ m.outside x (Pi.single c 1)

def colorDerivative {J : ℕ} (m : Masks) (s : Finset (Fin J))
    (p : Direction J) (X : Config J) : ℝ :=
  (∏ i ∈ Finset.univ.erase p.1, choice m (decide (i ∈ s)) (X i)) *
    choiceDerivative m (decide (p.1 ∈ s)) p.2 (X p.1)

def subsetChoices (I : Type*) [Fintype I] [DecidableEq I] :
    Finset I ≃ (I → Bool) where
  toFun s i := decide (i ∈ s)
  invFun b := Finset.univ.filter (fun i => b i = true)
  left_inv s := by ext; simp
  right_inv b := by funext i; simp

theorem choice_abs_le_one {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (b : Bool) (x : Point) : |choice m b x| ≤ 1 := by
  have h := hm.2.2.2.1 x
  cases b <;> simp only [choice, Bool.false_eq_true, ↓reduceIte]
  · exact (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (m.inside x)])
  · exact (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (m.outside x)])

theorem choiceDerivative_bound (m : Masks) (L : NNReal)
    (hi : LipschitzWith L m.inside) (ho : LipschitzWith L m.outside)
    (b : Bool) (c : Fin 3) (x : Point) : |choiceDerivative m b c x| ≤ L := by
  have hb (f : Point → ℝ) (hf : LipschitzWith L f) :
      |fderiv ℝ f x (Pi.single c 1)| ≤ L := by
    calc
      _ ≤ ‖fderiv ℝ f x‖ * ‖Pi.single c (1 : ℝ)‖ := (fderiv ℝ f x).le_opNorm _
      _ = ‖fderiv ℝ f x‖ := by simp [Pi.norm_single]
      _ ≤ L := norm_fderiv_le_of_lipschitz ℝ hf
  cases b <;> exact hb _ (by assumption)

theorem colorDerivative_bound {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (L : NNReal)
    (hi : LipschitzWith L m.inside) (ho : LipschitzWith L m.outside)
    {J : ℕ} (s : Finset (Fin J)) (p : Direction J) (X : Config J) :
    |colorDerivative m s p X| ≤ L := by
  rw [colorDerivative, abs_mul, Finset.abs_prod]
  have hp : (∏ i ∈ Finset.univ.erase p.1,
      |choice m (decide (i ∈ s)) (X i)|) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ => choice_abs_le_one hm _ _)
  simpa using mul_le_mul hp (choiceDerivative_bound m L hi ho _ _ _)
    (abs_nonneg _) zero_le_one

theorem colorDerivative_measurable {J : ℕ} (m : Masks) (s : Finset (Fin J))
    (p : Direction J) (hm : ∃ L : NNReal,
      LipschitzWith L m.inside ∧ LipschitzWith L m.outside) :
    Measurable (colorDerivative m s p) := by
  obtain ⟨L, hi, ho⟩ := hm
  unfold colorDerivative choice choiceDerivative
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro i _
    split_ifs
    · exact hi.continuous.measurable.comp (measurable_pi_apply i)
    · exact ho.continuous.measurable.comp (measurable_pi_apply i)
  · split_ifs <;> exact (measurable_fderiv_apply_const ℝ _ _).comp (measurable_pi_apply _)

theorem colorDerivative_memLp {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) (p : Direction J) :
    MemLp (fun X => (colorDerivative m s p X : ℂ)) ∞ (configLaw g J) := by
  obtain ⟨L, hi, ho⟩ := hm.1
  apply memLp_top_of_bound
    (colorDerivative_measurable m s p hm.1).complex_ofReal.aestronglyMeasurable L
  filter_upwards [] with X
  simpa only [Complex.norm_real, Real.norm_eq_abs] using
    colorDerivative_bound hm L hi ho s p X

def colorDerivativeScalar {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) (p : Direction J) :
    Scalar g J →L[ℂ] Scalar g J :=
  OAI.L2Multiplier.clm _ (colorDerivative_memLp hm s p)

def colorJet {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) :
    Jet g J →L[ℂ] Jet g J :=
  ((colorMultiplier hm s).comp (.fst ℂ _ _)).prod (.pi fun p =>
    (colorMultiplier hm s).comp ((ContinuousLinearMap.proj p).comp (.snd ℂ _ _)) +
    (colorDerivativeScalar hm s p).comp (.fst ℂ _ _))

theorem colorDerivativeScalar_coe {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J)) (p : Direction J)
    (u : Scalar g J) :
    colorDerivativeScalar hm s p u =ᵐ[configLaw g J]
      fun X => (colorDerivative m s p X : ℂ) * u X :=
  OAI.L2Multiplier.coe_clm _ _ u

theorem colorJet_snd_coe {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J))
    (u : Jet g J) (p : Direction J) :
    (colorJet hm s u).2 p =ᵐ[configLaw g J] fun X =>
      (colorFactor m s X : ℂ) * u.2 p X + (colorDerivative m s p X : ℂ) * u.1 X := by
  filter_upwards [colorMultiplier_coe hm s (u.2 p),
    colorDerivativeScalar_coe hm s p u.1,
    Lp.coeFn_add (colorMultiplier hm s (u.2 p)) (colorDerivativeScalar hm s p u.1)]
      with X h1 h2 h3
  exact h3.trans (congrArg₂ (· + ·) h1 h2)

theorem colorDerivative_partition {J : ℕ} (m : Masks)
    (hp : ∀ x, m.inside x ^ 2 + m.outside x ^ 2 = 1)
    (p : Direction J) (X : Config J) :
    (∑ s : Finset (Fin J), colorDerivative m s p X ^ 2) =
      (fderiv ℝ m.inside (X p.1) (Pi.single p.2 1)) ^ 2 +
      (fderiv ℝ m.outside (X p.1) (Pi.single p.2 1)) ^ 2 := by
  have he := Fintype.sum_equiv (subsetChoices (Fin J))
    (fun s => colorDerivative m s p X ^ 2)
    (fun b => (∏ i ∈ Finset.univ.erase p.1, choice m (b i) (X i) ^ 2) *
      choiceDerivative m (b p.1) p.2 (X p.1) ^ 2)
    (fun s => by simp only [colorDerivative, mul_pow, Finset.prod_pow]; rfl)
  rw [he]
  have h := OAI.HardSphere.binary_product_sum
    (fun i b => choice m b (X i) ^ 2)
    (fun b => choiceDerivative m b p.2 (X p.1) ^ 2) p.1
    (fun i => hp (X i))
  exact h

theorem colorDerivative_cancel {J : ℕ} (m : Masks)
    (hp : ∀ x, m.inside x ^ 2 + m.outside x ^ 2 = 1)
    (p : Direction J) (X : Config J)
    (hi : DifferentiableAt ℝ m.inside (X p.1))
    (ho : DifferentiableAt ℝ m.outside (X p.1)) :
    (∑ s : Finset (Fin J), colorFactor m s X * colorDerivative m s p X) = 0 := by
  have hprod (s : Finset (Fin J)) :
      colorFactor m s X * colorDerivative m s p X =
        (∏ i ∈ Finset.univ.erase p.1, choice m (decide (i ∈ s)) (X i) ^ 2) *
        (choice m (decide (p.1 ∈ s)) (X p.1) *
          choiceDerivative m (decide (p.1 ∈ s)) p.2 (X p.1)) := by
    have hf : colorFactor m s X = ∏ i, choice m (decide (i ∈ s)) (X i) := by
      simp [colorFactor, choice]
    rw [hf, ← Finset.prod_erase_mul _ _ (Finset.mem_univ p.1),
      colorDerivative, Finset.prod_pow]
    ring
  simp_rw [hprod]
  have he := Fintype.sum_equiv (subsetChoices (Fin J))
    (fun s : Finset (Fin J) =>
      (∏ i ∈ Finset.univ.erase p.1, choice m (decide (i ∈ s)) (X i) ^ 2) *
        (choice m (decide (p.1 ∈ s)) (X p.1) *
          choiceDerivative m (decide (p.1 ∈ s)) p.2 (X p.1)))
    (fun b => (∏ i ∈ Finset.univ.erase p.1, choice m (b i) (X i) ^ 2) *
      (choice m (b p.1) (X p.1) * choiceDerivative m (b p.1) p.2 (X p.1)))
    (fun _ => rfl)
  rw [he]
  rw [OAI.HardSphere.binary_product_sum
    (fun i b => choice m b (X i) ^ 2)
    (fun b => choice m b (X p.1) * choiceDerivative m b p.2 (X p.1))
    p.1 (fun i => hp (X i))]
  exact THW061.mask_derivative_cancel m hp (X p.1) (Pi.single p.2 1) hi ho

end SFLean.Full.W.AFD27
