module

public import SFLean.W.UFK19O.CoverSplit
public import SFLean.W.UFK07S.Periodization

@[expose] public section

/-! Lattice sums of cover masses for functionals of the projected path, and their
convolution after summing every endpoint lift. Generalizes UFK07S periodization. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK19O
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths SFLean.Full.W.UFK07S

variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : Operators.Length}

/-- The functional only sees the projected periodic path. -/
def ProjInvariant (L : Operators.Length) (F : C(Time, ι → ℝ) → ℝ≥0∞) : Prop :=
  ∀ p q : C(Time, ι → ℝ), (∀ u, periodicProject ι L (p u) = periodicProject ι L (q u)) →
    F p = F q

theorem coverM_shift (κ : ι → ℝ) {F : C(Time, ι → ℝ) → ℝ≥0∞} (hF : ProjInvariant L F)
    (t : Duration) (x y : ι → ℝ) (k : ι → ℤ) :
    coverM κ F t (liftEndpoint ι L x k) (liftEndpoint ι L y k) = coverM κ F t x y := by
  have hd : coverDensity κ t (liftEndpoint ι L x k) (liftEndpoint ι L y k) =
      coverDensity κ t x y := by
    have he (i : ι) : liftEndpoint ι L y k i-liftEndpoint ι L x k i = y i-x i := by
      unfold liftEndpoint
      ring
    simp only [coverDensity, scalarDensity, he]
  unfold coverM
  rw [hd]
  congr 1
  unfold coverE
  apply lintegral_congr
  intro b
  apply hF
  intro u
  have hp : rawPath κ t (liftEndpoint ι L x k) (liftEndpoint ι L y k) b u =
      liftEndpoint ι L (rawPath κ t x y b u) k := by
    funext i
    change x i+L.val*(k i : ℝ)+u.val*(y i+L.val*(k i : ℝ)-(x i+L.val*(k i : ℝ))) +
      Real.sqrt (2*κ i*t.val)*b i u = x i+u.val*(y i-x i)+Real.sqrt (2*κ i*t.val)*b i u+L.val*(k i : ℝ)
    ring
  rw [hp, project_lift]

/-- Sum over every endpoint lift of the cover mass. -/
def latticeM (L : Operators.Length) (κ : ι → ℝ) (F : C(Time, ι → ℝ) → ℝ≥0∞)
    (t : Duration) (x y : ι → ℝ) : ℝ≥0∞ :=
  ∑' k : ι → ℤ, coverM κ F t x (liftEndpoint ι L y k)

attribute [local irreducible] coverM coverE latticeM

omit [DecidableEq ι] in
theorem measurable_latticeM (κ : ι → ℝ) {F : C(Time, ι → ℝ) → ℝ≥0∞} (hF : Measurable F)
    (t : Duration) : Measurable (fun p : (ι → ℝ) × (ι → ℝ) => latticeM L κ F t p.1 p.2) := by
  unfold latticeM
  apply Measurable.tsum
  intro k
  exact (measurable_coverM κ hF t).comp
    (show Measurable (fun p : (ι → ℝ) × (ι → ℝ) => (p.1,liftEndpoint ι L p.2 k)) from
      measurable_fst.prodMk (by unfold liftEndpoint; fun_prop))

theorem latticeM_left_shift (κ : ι → ℝ) {F : C(Time, ι → ℝ) → ℝ≥0∞} (hF : ProjInvariant L F)
    (t : Duration) (x y : ι → ℝ) (l : ι → ℤ) :
    latticeM L κ F t (liftEndpoint ι L x l) y = latticeM L κ F t x y := by
  unfold latticeM
  calc
    _ = ∑' k : ι → ℤ, coverM κ F t (liftEndpoint ι L x l) (liftEndpoint ι L y (k+l)) :=
      ((Equiv.addRight l).tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [← liftEndpoint_add, coverM_shift κ hF]

omit [DecidableEq ι] in
theorem latticeM_mono (κ : ι → ℝ) {F F' : C(Time, ι → ℝ) → ℝ≥0∞} (hF' : Measurable F')
    (c : ℝ≥0∞) (h : ∀ p, F p ≤ c * F' p) (t : Duration) (x y : ι → ℝ) :
    latticeM L κ F t x y ≤ c * latticeM L κ F' t x y := by
  unfold latticeM
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  unfold coverM coverE
  calc
    _ ≤ ENNReal.ofReal (coverDensity κ t x (liftEndpoint ι L y k)) *
        ∫⁻ b, c * F' (rawPath κ t x (liftEndpoint ι L y k) b) ∂bridgeFamilyLaw ι :=
      by gcongr with b; exact h _
    _ = _ := by
      rw [lintegral_const_mul _ (measurable_raw_functional κ hF' t _ _)]
      ring

theorem latticeM_convolution (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    {F₁ F₂ : C(Time, ι → ℝ) → ℝ≥0∞} (hF₁ : Measurable F₁) (hF₂ : Measurable F₂)
    (hI₂ : ProjInvariant L F₂) (s t : Duration) (x y : ι → ℝ) :
    latticeM L κ (splitF s t F₁ F₂) (addDuration s t) x y =
      ∫⁻ z, latticeM L κ F₁ s x z * latticeM L κ F₂ t z y ∂cellLaw ι L := by
  have hm₁ := measurable_coverM κ hF₁ s
  have hm₂ := measurable_coverM κ hF₂ t
  have hl := measurable_latticeM (L := L) κ hF₂ t
  have hrow : Measurable (fun z : ι → ℝ =>
      coverM κ F₁ s x z * latticeM L κ F₂ t z y) :=
    (hm₁.comp (show Measurable (fun z : ι → ℝ => (x,z)) from
      measurable_const.prodMk measurable_id)).mul
      (hl.comp (show Measurable (fun z : ι → ℝ => (z,y)) from
        measurable_id.prodMk measurable_const))
  have hterm (k : ι → ℤ) : Measurable (fun z : ι → ℝ =>
      coverM κ F₁ s x z * coverM κ F₂ t z (liftEndpoint ι L y k)) :=
    (hm₁.comp (show Measurable (fun z : ι → ℝ => (x,z)) from
      measurable_const.prodMk measurable_id)).mul
      (hm₂.comp (show Measurable (fun z : ι → ℝ => (z,liftEndpoint ι L y k)) from
        measurable_id.prodMk measurable_const))
  have hcellterm (k : ι → ℤ) : Measurable (fun z : ι → ℝ =>
      coverM κ F₁ s x (liftEndpoint ι L z k) * latticeM L κ F₂ t z y) :=
    (hm₁.comp (show Measurable (fun z : ι → ℝ => (x,liftEndpoint ι L z k)) from
      measurable_const.prodMk (by unfold liftEndpoint; fun_prop))).mul
      (hl.comp (show Measurable (fun z : ι → ℝ => (z,y)) from
        measurable_id.prodMk measurable_const))
  calc
    _ = ∑' k : ι → ℤ, ∫⁻ z, coverM κ F₁ s x z *
        coverM κ F₂ t z (liftEndpoint ι L y k) ∂coverLaw ι := by
      unfold latticeM
      simp_rw [coverM_convolution κ hκ hF₁ hF₂]
    _ = ∫⁻ z, ∑' k : ι → ℤ, coverM κ F₁ s x z *
        coverM κ F₂ t z (liftEndpoint ι L y k) ∂coverLaw ι :=
      (lintegral_tsum fun k => (hterm k).aemeasurable).symm
    _ = ∫⁻ z, coverM κ F₁ s x z * latticeM L κ F₂ t z y ∂coverLaw ι := by
      simp only [latticeM, ENNReal.tsum_mul_left]
    _ = ∑' k : ι → ℤ, ∫⁻ z, coverM κ F₁ s x (liftEndpoint ι L z k) *
        latticeM L κ F₂ t (liftEndpoint ι L z k) y ∂cellLaw ι L :=
      lintegral_cover_tiling ι L _ hrow
    _ = ∑' k : ι → ℤ, ∫⁻ z, coverM κ F₁ s x (liftEndpoint ι L z k) *
        latticeM L κ F₂ t z y ∂cellLaw ι L := by
      simp_rw [latticeM_left_shift κ hI₂]
    _ = ∫⁻ z, ∑' k : ι → ℤ, coverM κ F₁ s x (liftEndpoint ι L z k) *
        latticeM L κ F₂ t z y ∂cellLaw ι L :=
      (lintegral_tsum fun k => (hcellterm k).aemeasurable).symm
    _ = _ := by simp only [latticeM, ENNReal.tsum_mul_right]

end SFLean.Full.W.UFK19O
