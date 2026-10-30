module

public import SFLean.W.UFK12S.All
public import SFLean.W.UFK11S.Pairing
public import SFLean.W.UFK15S.Gaussian
public import SFLean.W.HFKA02.Carrier

@[expose] public section

/-! The literal field-kernel action is an L2 vector of the closed scalar carrier.
Rows are absolutely integrable by Gaussian domination. The action is identified with
an operator realization of the kernel pairing (proved in `UFK11S`) by testing against
indicators of finite-measure subsets of `G`. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK13O.Comp
open SFLean.Full.Contrib.BHYP SFLean.Full.Contrib.UFK12S SFLean.Full.Defs.Paths

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem fieldKernel_zero_left (κ : ι → ℝ) (G : Set (Euclidean ι))
    (V : Euclidean ι → ℝ) (t : Duration) (x y : Euclidean ι) (hx : x ∉ G) :
    euclideanKernel ι κ G V t x y = 0 := by
  have he (ω : ι → Noise) : bridgePoint ι κ t x y ω (0 : Time) = x := by
    ext i
    simp [bridgePoint, OAIBridge.bridge_correspondence.1,
      OAI.HardSphere.Wiener.bridge_at_zero]
  have hw (ω : ι → Noise) : pathWeight G V t (bridgePoint ι κ t x y ω) = 0 := by
    unfold pathWeight
    split_ifs with h
    · exact absurd (he ω ▸ h (0 : Time)) hx
    · rfl
  simp only [euclideanKernel, hw, integral_zero, mul_zero, Complex.ofReal_zero]

omit [DecidableEq ι] in
theorem gaussianDensity_le_const (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (t : Duration)
    (x y : Euclidean ι) :
    gaussianDensity ι κ t x y ≤ ∏ i, Real.rpow (4 * Real.pi * κ i * t.val) (-1 / 2 : ℝ) := by
  have ht := t.property.le
  have hbase (i : ι) : 0 ≤ 4 * Real.pi * κ i * t.val := by
    have hk := (hκ i).le
    positivity
  dsimp only [gaussianDensity]
  apply Finset.prod_le_prod₀
  · intro i _
    exact mul_nonneg (Real.rpow_nonneg (hbase i) _) (Real.exp_nonneg _)
  · intro i _
    apply mul_le_of_le_one_right (Real.rpow_nonneg (hbase i) _)
    apply Real.exp_le_one_iff.mpr
    have hk := (hκ i).le
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem row_integrable (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (G : Set (Euclidean ι))
    (hG : IsOpen G) (V : Euclidean ι → ℝ) (hV : Measurable V) (M : ℝ)
    (hbound : ∀ x, |V x| ≤ M) (t : Duration) (f : EuclideanL2 ι) (x : Euclidean ι) :
    Integrable (fun y => euclideanKernel ι κ G V t x y * f y) (euclideanLaw ι) := by
  set A := ∏ i, Real.rpow (4 * Real.pi * κ i * t.val) (-1 / 2 : ℝ)
  set E := Real.exp (M * t.val)
  have hE : 0 ≤ E := Real.exp_nonneg _
  let a : Euclidean ι → ℝ := fun y => gaussianDensity ι κ t x y
  have ha0 (y : Euclidean ι) : 0 ≤ a y := HFKA.gaussianDensity_nonneg ι κ hκ t x y
  have haA (y : Euclidean ι) : a y ≤ A := gaussianDensity_le_const κ hκ t x y
  have hai : Integrable a (euclideanLaw ι) := by
    apply Integrable.of_integral_ne_zero
    rw [UFK15S.gaussianDensity_integral κ hκ t x]
    exact one_ne_zero
  have hf2 : Integrable (fun y => ‖f y‖ ^ 2) (euclideanLaw ι) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)
  have hmeas : AEStronglyMeasurable (fun y => euclideanKernel ι κ G V t x y * f y)
      (euclideanLaw ι) :=
    ((UFK11S.fieldKernel_measurable κ G hG V hV M hbound t).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)
  refine Integrable.mono' ((hai.const_mul (E * A)).add (hf2.const_mul E)) hmeas ?_
  refine Eventually.of_forall fun y => ?_
  have hK := UFK11S.fieldKernel_norm_le_gaussian κ hκ G hG V hV M hbound t x y
  have hb : a y * ‖f y‖ ≤ A * a y + ‖f y‖ ^ 2 := by
    nlinarith [sq_nonneg (a y - ‖f y‖), mul_le_mul_of_nonneg_left (haA y) (ha0 y),
      norm_nonneg (f y), ha0 y]
  rw [norm_mul]
  calc
    ‖euclideanKernel ι κ G V t x y‖ * ‖f y‖ ≤ (E * a y) * ‖f y‖ :=
      mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    _ = E * (a y * ‖f y‖) := by ring
    _ ≤ E * (A * a y + ‖f y‖ ^ 2) := mul_le_mul_of_nonneg_left hb hE
    _ = E * A * a y + E * ‖f y‖ ^ 2 := by ring

/-- Equality almost everywhere from equal integrals over finite subsets of `G`, for two
functions vanishing off `G`. -/
theorem ae_eq_of_supported {X : Type} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {G : Set X} (hG : MeasurableSet G) {F h : X → ℂ}
    (hF : ∀ᵐ x ∂μ, x ∉ G → F x = 0) (hh : ∀ x, x ∉ G → h x = 0)
    (hFi : ∀ s, MeasurableSet s → μ s < ⊤ → IntegrableOn F s μ)
    (key : ∀ S, MeasurableSet S → μ S < ⊤ → S ⊆ G →
      IntegrableOn h S μ ∧ ∫ x in S, F x ∂μ = ∫ x in S, h x ∂μ) : F =ᵐ[μ] h := by
  have hS (s : Set X) (hs : MeasurableSet s) (hμs : μ s < ⊤) :
      MeasurableSet (s ∩ G) ∧ μ (s ∩ G) < ⊤ ∧ s ∩ G ⊆ G :=
    ⟨hs.inter hG, (measure_mono inter_subset_left).trans_lt hμs, inter_subset_right⟩
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite hFi
  · intro s hs hμs
    obtain ⟨h1, h2, h3⟩ := hS s hs hμs
    exact (key _ h1 h2 h3).1.of_forall_sdiff_eq_zero hs
      (fun x hx => hh x (fun hxG => hx.2 ⟨hx.1, hxG⟩))
  · intro s hs hμs
    obtain ⟨h1, h2, h3⟩ := hS s hs hμs
    rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hs.nullMeasurableSet inter_subset_left
        (by filter_upwards [hF] with x hx hxs using hx (fun hxG => hxs.2 ⟨hxs.1, hxG⟩)),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hs inter_subset_left
        (fun x hx => hh x (fun hxG => hx.2 ⟨hx.1, hxG⟩))]
    exact (key _ h1 h2 h3).2

theorem pairing_action_ae (κ : ι → ℝ) (G : Set (Euclidean ι))
    (hG : IsOpen G) (V : Euclidean ι → ℝ)
    (P : ℝ → Operators.physicalSpace (euclideanFormDomain ι G) →L[ℂ]
      Operators.physicalSpace (euclideanFormDomain ι G))
    (hpair : SFLean.Full.Contrib.HFKA05.KernelPairingStatement (euclideanLaw ι)
      (euclideanFormDomain ι G) (euclideanKernel ι κ G V) P)
    (t : Duration) (f : Operators.physicalSpace (euclideanFormDomain ι G)) :
    (fun x => (P t.val f : EuclideanL2 ι) x) =ᵐ[euclideanLaw ι]
      fun x => ∫ y, euclideanKernel ι κ G V t x y * (f : EuclideanL2 ι) y
        ∂euclideanLaw ι := by
  let μ := euclideanLaw ι
  let : SigmaFinite μ := by unfold μ euclideanLaw; infer_instance
  have hGm : MeasurableSet G := hG.measurableSet
  apply ae_eq_of_supported hGm
  · exact (HFKA02.space_eq_supported hG).le (P t.val f).2
  · intro x hx
    simp only [fieldKernel_zero_left κ G V t x _ hx, zero_mul, integral_zero]
  · intro s hs hμs
    let : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs.ne
    exact MemLp.integrable (by norm_num) ((Lp.memLp (P t.val f : EuclideanL2 ι)).restrict s)
  · intro S hS hμS hSG
    let e : EuclideanL2 ι := indicatorConstLp 2 hS hμS.ne (1 : ℂ)
    have he : e ∈ Operators.physicalSpace (euclideanFormDomain ι G) := by
      apply (HFKA02.space_eq_supported hG).ge
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hμS.ne)
        (c := (1 : ℂ))] with x hx hxG
      rw [hx, indicator_of_notMem (fun h => hxG (hSG h))]
    let g : Operators.physicalSpace (euclideanFormDomain ι G) := ⟨e, he⟩
    obtain ⟨hint, hinner⟩ := hpair t.val t.property f g
    have hrow : (fun x => ∫ y, kernelPair μ (euclideanKernel ι κ G V ⟨t.val, t.property⟩)
        f g (x, y) ∂μ) =ᵐ[μ] S.indicator (fun x => ∫ y, euclideanKernel ι κ G V t x y *
          (f : EuclideanL2 ι) y ∂μ) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hμS.ne)
        (c := (1 : ℂ))] with x hx
      have hx' : (g : EuclideanL2 ι) x = S.indicator (fun _ => (1 : ℂ)) x := hx
      simp only [kernelPair]
      simp_rw [mul_assoc]
      rw [integral_const_mul, hx']
      by_cases hxS : x ∈ S
      · simp [hxS]
      · simp [hxS]
    refine ⟨?_, ?_⟩
    · have hi := hint.integral_prod_left
      rw [integrable_congr hrow] at hi
      exact (integrable_indicator_iff hS).1 hi
    · have h1 : inner ℂ g (P t.val f) = ∫ x in S, (P t.val f : EuclideanL2 ι) x ∂μ :=
        L2.inner_indicatorConstLp_one hS hμS.ne (P t.val f : EuclideanL2 ι)
      rw [← h1, hinner, integral_prod _ hint, integral_congr_ae hrow, integral_indicator hS]

theorem EuclideanFieldActionCarrierStatement_holds : EuclideanFieldActionCarrierStatement := by
  intro ι _ _ κ hκ G hG hzero V hV M hM hbound t f
  refine ⟨fun x => row_integrable κ hκ G hG V hV M hbound t f x, ?_⟩
  obtain ⟨P, hpair, -⟩ := UFK11S.EuclideanFieldPairingStatement_holds ι κ hκ G hG hzero
    V hV M hM hbound
  have hae := pairing_action_ae κ G hG V P hpair t f
  have hf := (Lp.memLp (P t.val f : EuclideanL2 ι)).ae_eq hae
  refine ⟨hf, ?_⟩
  have he : hf.toLp _ = (P t.val f : EuclideanL2 ι) := by
    rw [← MemLp.toLp_congr (Lp.memLp (P t.val f : EuclideanL2 ι)) hf hae, Lp.toLp_coeFn]
  rw [he]
  exact (P t.val f).2

end SFLean.Full.W.UFK13O.Comp
