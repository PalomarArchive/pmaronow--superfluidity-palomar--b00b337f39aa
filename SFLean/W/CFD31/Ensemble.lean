module

public import SFLean.W.DEDUP16.Slices
public import SFLean.W.THW023.StateLaw
public import SFLean.W.THW072.SectorWeights

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD31
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.DEDUP16 SFLean.Full.W.THW071

def sectorSlice {g : Geometry} {J a b : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (σ : State g J) (j : Fin (J+1))
    (F : Config a × Config b → Config J) (ι : Fin a → Fin J) :
    ℕ × Config b → Jet g a := colorSliceEnsemble hm σ j 1 F ι

theorem sectorSlice_memLp {g : Geometry} {J a b : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {σ : State g J} (hσ : spectralStateValid σ)
    (hk : finiteKinetic σ) (j : Fin (J+1))
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) : MemLp (sectorSlice hm σ j F ι) 2
      (Measure.count.prod (configLaw g b)) :=
  colorSliceEnsemble_memLp hm hσ hk j 1 hF ι

theorem sectorSlice_stronglyMeasurable {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) (σ : State g J) (j : Fin (J+1))
    {F : Config a × Config b → Config J} (hF : Measurable F) (ι : Fin a → Fin J) :
    StronglyMeasurable (sectorSlice hm σ j F ι) :=
  colorSliceEnsemble_stronglyMeasurable hm σ j 1 hF ι

theorem sectorSlice_eq {g : Geometry} {J a b : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (σ : State g J) (j : Fin (J+1))
    (F : Config a × Config b → Config J) (ι : Fin a → Fin J) (z : ℕ × Config b) :
    sectorSlice hm σ j F ι z = (Real.sqrt (Nat.choose J j.val : ℝ) : ℂ) •
      (Real.sqrt (σ.weight z.1) : ℂ) • coordinateJetSlice F ι
        (AFD27.colorJet hm (firstLabels J j.val) (σ.vector z.1)) z.2 := by
  simpa only [sectorSlice, div_one] using colorSliceEnsemble_eq hm σ j 1 F ι z

theorem sectorSlice_scalar_norm_sq {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) (σ : State g J)
    (hw : ∀ n, 0 ≤ σ.weight n) (j : Fin (J+1))
    (F : Config a × Config b → Config J) (ι : Fin a → Fin J) (z : ℕ × Config b) :
    ‖(sectorSlice hm σ j F ι z).1‖ ^ 2 =
      (Nat.choose J j.val : ℝ) * (σ.weight z.1 *
        ‖coordinateSlice F (colorMultiplier hm (firstLabels J j.val) (σ.vector z.1).1)
          z.2‖ ^ 2) := by
  rw [sectorSlice_eq]
  simp only [Prod.smul_fst, coordinateJetSlice, norm_smul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (hw _)]
  rfl

theorem sectorSlice_scalar_integral {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) {r : ℝ} {σ : State g J}
    (hσ : stateValid r univ σ) (hk : finiteKinetic σ) (j : Fin (J+1))
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) :
    (∫ z, ‖(sectorSlice hm σ j F ι z).1‖ ^ 2
      ∂Measure.count.prod (configLaw g b)) =
        (Nat.choose J j.val : ℝ) * expect σ (fun X => sectorFactor m j.val X ^ 2) := by
  let := THW008.configLaw_sigmaFinite g b
  have hv := sectorSlice_memLp hm (THX006.stateValid_spectral hσ) hk j hF ι
  rw [THX006.integral_count_prod
    ((memLp_two_iff_integrable_sq_norm hv.fst.aestronglyMeasurable).mp hv.fst)]
  simp_rw [sectorSlice_scalar_norm_sq hm σ hσ.1, integral_const_mul,
    coordinateSlice_integral_norm_sq hF]
  rw [tsum_mul_left]
  congr 1
  have he := (THW023.StateLawStatement_holds g r J univ σ hσ).2
    (fun X => sectorFactor m j.val X ^ 2)
    ((THW072.sectorFactor_continuous hm j.val).measurable.pow_const 2)
    ⟨1, fun X => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact THW072.sectorFactor_sq_le_one hm _ X⟩
  simpa only [colorMultiplier_norm_sq, colorFactor_firstLabels] using he.2.symm

theorem coordinateJetSlice_integral_kinetic {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) (u : Jet g J) :
    (∫ Z, kinetic (coordinateJetSlice F ι u Z) ∂configLaw g b) =
      ∑ p : Direction a, ‖u.2 (ι p.1,p.2)‖ ^ 2 := by
  simp only [kinetic, coordinateJetSlice]
  rw [integral_finsetSum _ fun p _ => coordinateSlice_integrable_norm_sq hF _]
  simp_rw [coordinateSlice_integral_norm_sq hF]

theorem sectorSlice_integral_kinetic {g : Geometry} {J a b : ℕ} {O : Set Point}
    {m : Masks} (hm : masksValid g O m) {σ : State g J}
    (hσ : spectralStateValid σ) (hk : finiteKinetic σ) (j : Fin (J+1))
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) :
    (∫ z, kinetic (sectorSlice hm σ j F ι z)
      ∂Measure.count.prod (configLaw g b)) = (Nat.choose J j.val : ℝ) *
        ∑' n, σ.weight n * ∑ p : Direction a,
          ‖(AFD27.colorJet hm (firstLabels J j.val) (σ.vector n)).2 (ι p.1,p.2)‖ ^ 2 := by
  let := THW008.configLaw_sigmaFinite g b
  have hv := sectorSlice_memLp hm hσ hk j hF ι
  have hi : Integrable (fun z => kinetic (sectorSlice hm σ j F ι z))
      (Measure.count.prod (configLaw g b)) :=
    integrable_finsetSum _ fun p _ =>
      (memLp_two_iff_integrable_sq_norm (hv.snd.eval p).aestronglyMeasurable).mp
        (hv.snd.eval p)
  rw [THX006.integral_count_prod hi]
  simp_rw [sectorSlice_eq, THX006.kinetic_smul, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (hσ.1 _),
    integral_const_mul, coordinateJetSlice_integral_kinetic hF]
  rw [tsum_mul_left]

theorem kinetic_coordinate_split {g : Geometry} {J : ℕ}
    (j : Fin (J+1)) (u : Jet g J) :
    (∑ p : Direction j.val, ‖u.2 (insideIndex j p.1,p.2)‖ ^ 2) +
      (∑ p : Direction (J-j.val), ‖u.2 (outsideIndex j p.1,p.2)‖ ^ 2) = kinetic u := by
  simp only [kinetic, Fintype.sum_prod_type]
  rw [← (finCongr (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))).sum_comp
    (fun i => ∑ c : Fin 3, ‖u.2 (i,c)‖ ^ 2), Fin.sum_univ_add]
  congr 1

end SFLean.Full.W.CFD31
