module

public import SFLean.W.UFK16O.SplitScale
public import SFLean.W.HFKA05.Forms

@[expose] public section

/-! The kernel pairing of a two-step insertion is the matrix element of the compressed
multiplier between two zero-potential evolutions. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK16O

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The insertion integrand on (start, end) × middle. -/
def insTriple (κ : ι → ℝ) (G : Set (Euclidean ι)) (V : Euclidean ι → ℝ) (a b : Duration)
    (f g : EuclideanL2 ι) (q : (Euclidean ι × Euclidean ι) × Euclidean ι) : ℂ :=
  star ((f : Euclidean ι → ℂ) q.1.1) * zk κ G a q.1.1 q.2 * (V q.2 : ℂ) *
    zk κ G b q.2 q.1.2 * (g : Euclidean ι → ℂ) q.1.2

theorem insTriple_measurable (κ : ι → ℝ) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (a b : Duration) (f g : EuclideanL2 ι) :
    Measurable (insTriple κ G V a b f g) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  unfold insTriple
  exact ((((continuous_star.measurable.comp (hf.comp (measurable_fst.comp measurable_fst))).mul
    ((zk_measurable κ hG a).comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd))).mul
    (Complex.measurable_ofReal.comp (hV.comp measurable_snd))).mul
    ((zk_measurable κ hG b).comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst)))).mul
    (hg.comp (measurable_snd.comp measurable_fst))

/-- One-sided Gaussian smoothing of the modulus of a vector. -/
def smoothNorm (κ : ι → ℝ) (τ : Duration) (f : EuclideanL2 ι) (z : Euclidean ι) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (gaussianDensity ι κ τ z x) * ‖(f : Euclidean ι → ℂ) x‖ₑ ∂euclideanLaw ι

theorem smoothNorm_measurable (κ : ι → ℝ) (τ : Duration) (f : EuclideanL2 ι) :
    Measurable (smoothNorm κ τ f) := by
  let : SigmaFinite (euclideanLaw ι) := euclideanLaw_sigmaFinite
  exact ((measurable_gauss κ τ).mul
    ((Lp.stronglyMeasurable f).measurable.enorm.comp measurable_snd)).lintegral_prod_right'

theorem smoothNorm_sq_lt_top (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (τ : Duration)
    (f : EuclideanL2 ι) : ∫⁻ z, smoothNorm κ τ f z ^ (2 : ℝ) ∂euclideanLaw ι < ⊤ := by
  simpa only [smoothNorm, ENNReal.rpow_two] using gauss_smooth_l2_lt_top κ hκ τ f

theorem smoothNorm_prod_lt_top (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (a b : Duration)
    (f g : EuclideanL2 ι) :
    ∫⁻ z, smoothNorm κ a f z * smoothNorm κ b g z ∂euclideanLaw ι < ⊤ := by
  calc
    _ ≤ (∫⁻ z, smoothNorm κ a f z ^ (2 : ℝ) ∂euclideanLaw ι) ^ (1 / (2 : ℝ)) *
        (∫⁻ z, smoothNorm κ b g z ^ (2 : ℝ) ∂euclideanLaw ι) ^ (1 / (2 : ℝ)) :=
      ENNReal.lintegral_mul_le_Lp_mul_Lq (euclideanLaw ι) Real.HolderConjugate.two_two
        (smoothNorm_measurable κ a f).aemeasurable (smoothNorm_measurable κ b g).aemeasurable
    _ < ⊤ := ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (smoothNorm_sq_lt_top κ hκ a f).ne)
        (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (smoothNorm_sq_lt_top κ hκ b g).ne)

/-- The pointwise majorant of the insertion integrand. -/
def tripleBound (κ : ι → ℝ) (M : ℝ) (a b : Duration) (f g : EuclideanL2 ι)
    (q : (Euclidean ι × Euclidean ι) × Euclidean ι) : ℝ≥0∞ :=
  (ENNReal.ofReal (gaussianDensity ι κ a q.2 q.1.1) * ‖(f : Euclidean ι → ℂ) q.1.1‖ₑ) *
    (ENNReal.ofReal M * (ENNReal.ofReal (gaussianDensity ι κ b q.2 q.1.2) *
      ‖(g : Euclidean ι → ℂ) q.1.2‖ₑ))

theorem tripleBound_measurable (κ : ι → ℝ) (M : ℝ) (a b : Duration) (f g : EuclideanL2 ι) :
    Measurable (tripleBound κ M a b f g) := by
  have hf := (Lp.stronglyMeasurable f).measurable.enorm
  have hg := (Lp.stronglyMeasurable g).measurable.enorm
  unfold tripleBound
  exact (((measurable_gauss κ a).comp (measurable_snd.prodMk
      (measurable_fst.comp measurable_fst))).mul (hf.comp (measurable_fst.comp measurable_fst))).mul
    (measurable_const.mul (((measurable_gauss κ b).comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst))).mul (hg.comp (measurable_snd.comp measurable_fst))))

theorem tripleBound_lintegral (κ : ι → ℝ) (M : ℝ) (a b : Duration) (f g : EuclideanL2 ι) :
    ∫⁻ q, tripleBound κ M a b f g q
      ∂(((euclideanLaw ι).prod (euclideanLaw ι)).prod (euclideanLaw ι)) =
      ∫⁻ z, smoothNorm κ a f z * (ENNReal.ofReal M * smoothNorm κ b g z) ∂euclideanLaw ι := by
  let : SigmaFinite (euclideanLaw ι) := euclideanLaw_sigmaFinite
  have hf := (Lp.stronglyMeasurable f).measurable.enorm
  have hg := (Lp.stronglyMeasurable g).measurable.enorm
  rw [lintegral_prod_symm _ (tripleBound_measurable κ M a b f g).aemeasurable]
  apply lintegral_congr
  intro z
  have h1 : AEMeasurable (fun x : Euclidean ι =>
      ENNReal.ofReal (gaussianDensity ι κ a z x) * ‖(f : Euclidean ι → ℂ) x‖ₑ)
      (euclideanLaw ι) := ((measurable_gauss_left κ a z).mul hf).aemeasurable
  have h2 : AEMeasurable (fun y : Euclidean ι => ENNReal.ofReal M *
      (ENNReal.ofReal (gaussianDensity ι κ b z y) * ‖(g : Euclidean ι → ℂ) y‖ₑ))
      (euclideanLaw ι) := (measurable_const.mul ((measurable_gauss_left κ b z).mul hg)).aemeasurable
  have h := lintegral_prod_mul h1 h2
  change ∫⁻ p, (ENNReal.ofReal (gaussianDensity ι κ a z p.1) *
      ‖(f : Euclidean ι → ℂ) p.1‖ₑ) * (ENNReal.ofReal M *
      (ENNReal.ofReal (gaussianDensity ι κ b z p.2) * ‖(g : Euclidean ι → ℂ) p.2‖ₑ))
      ∂((euclideanLaw ι).prod (euclideanLaw ι)) = _
  have hm : Measurable (fun y => ENNReal.ofReal (gaussianDensity ι κ b z y) *
      ‖(g : Euclidean ι → ℂ) y‖ₑ) := (measurable_gauss_left κ b z).mul hg
  rw [h, lintegral_const_mul _ hm]
  rfl

theorem insTriple_integrable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) {G : Set (Euclidean ι)}
    (hG : IsOpen G) (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ z, |V z| ≤ M)
    (a b : Duration) (f g : EuclideanL2 ι) :
    Integrable (insTriple κ G V a b f g)
      (((euclideanLaw ι).prod (euclideanLaw ι)).prod (euclideanLaw ι)) := by
  let : SigmaFinite (euclideanLaw ι) := euclideanLaw_sigmaFinite
  refine ⟨(insTriple_measurable κ hG V hV a b f g).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hbound : ∀ q, ‖insTriple κ G V a b f g q‖ₑ ≤ tripleBound κ M a b f g q := by
    intro q
    have h0 : ‖star ((f : Euclidean ι → ℂ) q.1.1)‖ₑ = ‖(f : Euclidean ι → ℂ) q.1.1‖ₑ := by
      rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_star]
    have h1 : ‖zk κ G a q.1.1 q.2‖ₑ ≤ ENNReal.ofReal (gaussianDensity ι κ a q.2 q.1.1) := by
      rw [← ofReal_norm_eq_enorm, gaussianDensity_symm]
      exact ENNReal.ofReal_le_ofReal (zk_norm_le κ hκ hG a _ _)
    have h2 : ‖((V q.2 : ℝ) : ℂ)‖ₑ ≤ ENNReal.ofReal M := by
      rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hb _)
    have h3 : ‖zk κ G b q.2 q.1.2‖ₑ ≤ ENNReal.ofReal (gaussianDensity ι κ b q.2 q.1.2) := by
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (zk_norm_le κ hκ hG b _ _)
    simp only [insTriple, tripleBound, enorm_mul, h0]
    calc
      _ ≤ ‖(f : Euclidean ι → ℂ) q.1.1‖ₑ * ENNReal.ofReal (gaussianDensity ι κ a q.2 q.1.1) *
          ENNReal.ofReal M * ENNReal.ofReal (gaussianDensity ι κ b q.2 q.1.2) *
          ‖(g : Euclidean ι → ℂ) q.1.2‖ₑ := by gcongr
      _ = _ := by ring
  calc
    _ ≤ ∫⁻ q, tripleBound κ M a b f g q
        ∂(((euclideanLaw ι).prod (euclideanLaw ι)).prod (euclideanLaw ι)) := lintegral_mono hbound
    _ = _ := tripleBound_lintegral κ M a b f g
    _ = ENNReal.ofReal M * ∫⁻ z, smoothNorm κ a f z * smoothNorm κ b g z ∂euclideanLaw ι := by
      have hm : Measurable (fun z => smoothNorm κ a f z * smoothNorm κ b g z) :=
        (smoothNorm_measurable κ a f).mul (smoothNorm_measurable κ b g)
      rw [← lintegral_const_mul _ hm]
      apply lintegral_congr
      intro z
      ring
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (smoothNorm_prod_lt_top κ hκ a b f g)

theorem zk_star (κ : ι → ℝ) (G : Set (Euclidean ι)) (τ : Duration) (x y : Euclidean ι) :
    star (zk κ G τ x y) = zk κ G τ x y := by
  rw [zk_eq_ofReal κ G τ x y, Complex.star_def, Complex.conj_ofReal]

/-- One middle slice of the insertion integrand factors through the two kernel actions. -/
theorem insTriple_slice (κ : ι → ℝ) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (a b : Duration) (f g : EuclideanL2 ι) (z : Euclidean ι) :
    ∫ p, insTriple κ G V a b f g (p, z) ∂((euclideanLaw ι).prod (euclideanLaw ι)) =
      star (∫ x, zk κ G a z x * (f : Euclidean ι → ℂ) x ∂euclideanLaw ι) *
        ((V z : ℂ) * ∫ y, zk κ G b z y * (g : Euclidean ι → ℂ) y ∂euclideanLaw ι) := by
  let : SigmaFinite (euclideanLaw ι) := euclideanLaw_sigmaFinite
  have he : (fun p : Euclidean ι × Euclidean ι => insTriple κ G V a b f g (p, z)) =
      fun p => (star ((f : Euclidean ι → ℂ) p.1) * zk κ G a p.1 z) *
        ((V z : ℂ) * (zk κ G b z p.2 * (g : Euclidean ι → ℂ) p.2)) := by
    funext p
    simp only [insTriple]
    ring
  rw [he, integral_prod_mul (fun x => star ((f : Euclidean ι → ℂ) x) * zk κ G a x z)
    (fun y => (V z : ℂ) * (zk κ G b z y * (g : Euclidean ι → ℂ) y)), integral_const_mul]
  congr 1
  rw [Complex.star_def, ← integral_conj]
  congr 1
  funext x
  rw [map_mul, ← Complex.star_def, zk_star, zk_symm κ hG a x z]
  ring

/-- The two-step insertion pairing equals the represented operator matrix element. -/
theorem pairing_split (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) {G : Set (Euclidean ι)} (hG : IsOpen G)
    (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ) (hb : ∀ z, |V z| ≤ M)
    (P₀ : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G))
    (hpair : SFLean.Full.Contrib.HFKA05.KernelPairingStatement (euclideanLaw ι)
      (euclideanFormDomain ι G) (euclideanKernel ι κ G (fun _ => 0)) P₀)
    (a b : Duration) (hsa : IsSelfAdjoint (P₀ a.val))
    (f g : Operators.physicalSpace (euclideanFormDomain ι G)) :
    ∫ p, star ((f : EuclideanL2 ι) p.1) *
        (((∫ z, (zk κ G a p.1 z).re * V z * (zk κ G b z p.2).re ∂euclideanLaw ι : ℝ)) : ℂ) *
        (g : EuclideanL2 ι) p.2 ∂((euclideanLaw ι).prod (euclideanLaw ι)) =
      inner ℂ f (P₀ a.val (W.HFKA05.compressedPotential (euclideanLaw ι) V hV M hb
        (euclideanFormDomain ι G) (P₀ b.val g))) := by
  let : SigmaFinite (euclideanLaw ι) := euclideanLaw_sigmaFinite
  set F : EuclideanL2 ι := (f : EuclideanL2 ι)
  set Gv : EuclideanL2 ι := (g : EuclideanL2 ι)
  have hint := insTriple_integrable κ hκ hG V hV M hb a b F Gv
  -- the inner middle integral as an integral of the triple integrand
  have hrow : ∀ p : Euclidean ι × Euclidean ι, star (F p.1) *
      (((∫ z, (zk κ G a p.1 z).re * V z * (zk κ G b z p.2).re ∂euclideanLaw ι : ℝ)) : ℂ) * Gv p.2 =
      ∫ z, insTriple κ G V a b F Gv (p, z) ∂euclideanLaw ι := by
    intro p
    rw [← integral_complex_ofReal, ← integral_const_mul, ← integral_mul_const]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    simp only [insTriple]
    conv_rhs => rw [zk_eq_ofReal κ G a p.1 z, zk_eq_ofReal κ G b z p.2]
    push_cast
    ring
  simp_rw [hrow]
  rw [integral_integral_swap (f := fun p z => insTriple κ G V a b F Gv (p, z)) hint]
  have hslice : ∀ z, ∫ p, insTriple κ G V a b F Gv (p, z) ∂((euclideanLaw ι).prod (euclideanLaw ι)) =
      star (∫ x, zk κ G a z x * F x ∂euclideanLaw ι) * ((V z : ℂ) * ∫ y, zk κ G b z y * Gv y ∂euclideanLaw ι) :=
    insTriple_slice κ hG V a b F Gv
  simp_rw [hslice]
  have haf := zk_action_ae κ hκ hG P₀ hpair a f
  have hbg := zk_action_ae κ hκ hG P₀ hpair b g
  have hcongr : (fun z => star (∫ x, zk κ G a z x * F x ∂euclideanLaw ι) *
      ((V z : ℂ) * ∫ y, zk κ G b z y * Gv y ∂euclideanLaw ι)) =ᵐ[euclideanLaw ι]
      fun z => (V z : ℂ) * inner ℂ ((P₀ a.val f : EuclideanL2 ι) z)
        ((P₀ b.val g : EuclideanL2 ι) z) := by
    filter_upwards [haf, hbg] with z hz1 hz2
    rw [← hz1, ← hz2, RCLike.inner_apply, Complex.star_def]
    ring
  rw [integral_congr_ae hcongr, ← SFLean.Full.W.THW020.boundedMultiplier_inner
    (euclideanLaw ι) V hV M hb]
  have hsym : inner ℂ f (P₀ a.val (W.HFKA05.compressedPotential (euclideanLaw ι) V hV M hb
        (euclideanFormDomain ι G) (P₀ b.val g))) =
      inner ℂ (P₀ a.val f) (W.HFKA05.compressedPotential (euclideanLaw ι) V hV M hb
        (euclideanFormDomain ι G) (P₀ b.val g)) := (hsa.isSymmetric _ _).symm
  rw [hsym]
  simp only [W.HFKA05.compressedPotential, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

end SFLean.Full.W.UFK16O
