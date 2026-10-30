module

public import SFLean.Full.Slabs.Refinements
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Finite semigroup chains and the cyclic cut-density identity, eq:id-cut-density. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW044
open SFLean.Full.Defs.Paths

variable {A : Type*} [MeasurableSpace A]

def chainProduct {n : ℕ} (K : Duration → A × A → ℝ≥0∞)
    (s : Fin (n + 1) → Duration) (Y Z : A) (c : Fin n → A) : ℝ≥0∞ :=
  ∏ i, K (s i) (Fin.cons (α := fun _ => A) Y c i, Fin.snoc (α := fun _ => A) c Z i)

def totalDuration {n : ℕ} (s : Fin (n + 1) → Duration) : Duration :=
  ⟨∑ i, (s i).val, Finset.sum_pos (fun i _ => (s i).property) Finset.univ_nonempty⟩

theorem totalDuration_zero (s : Fin 1 → Duration) : totalDuration s = s 0 := by
  apply Subtype.ext
  simp [totalDuration]

theorem totalDuration_succ {n : ℕ} (s : Fin (n + 2) → Duration) :
    totalDuration s = addDuration (s 0) (totalDuration (fun i => s i.succ)) := by
  apply Subtype.ext
  simp [totalDuration, addDuration, Fin.sum_univ_succ]

theorem chainProduct_measurable {n : ℕ} (K : Duration → A × A → ℝ≥0∞)
    (hK : ∀ s, Measurable (K s)) (s : Fin (n + 1) → Duration) (Y Z : A) :
    Measurable (chainProduct K s Y Z) := by
  unfold chainProduct
  apply Finset.measurable_prod
  intro i _
  apply (hK (s i)).comp
  apply Measurable.prodMk
  · cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
  · cases i using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc] <;> fun_prop

omit [MeasurableSpace A] in
theorem chainProduct_cons {n : ℕ} (K : Duration → A × A → ℝ≥0∞)
    (s : Fin (n + 2) → Duration) (Y U Z : A) (c : Fin n → A) :
    chainProduct K s Y Z (Fin.cons U c) =
      K (s 0) (Y,U) * chainProduct K (fun i => s i.succ) U Z c := by
  simp only [chainProduct, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    ← Fin.cons_snoc_eq_snoc_cons]

theorem lintegral_pi_cons {n : ℕ} (μ : Measure A) [SigmaFinite μ]
    (f : (Fin (n + 1) → A) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ c, f c ∂Measure.pi (fun _ => μ)) =
      ∫⁻ Y, ∫⁻ c, f (Fin.cons Y c) ∂Measure.pi (fun _ => μ) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) 0
  have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← he.lintegral_comp_emb e.symm.measurableEmbedding f]
  simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero'] using
    (lintegral_prod (μ := μ) (ν := Measure.pi (fun _ : Fin n => μ))
      (f := fun p => f (e.symm p)) (hf.comp e.symm.measurable).aemeasurable)

theorem chain_integral (μ : Measure A) [SigmaFinite μ] (D : Set A)
    (hD : ∀ᵐ Y ∂μ, Y ∈ D) (K : Duration → A × A → ℝ≥0∞)
    (hK : ∀ s, Measurable (K s))
    (hcomp : ∀ (s t : Duration) (Y Z : A), Y ∈ D → Z ∈ D →
      (∫⁻ U, K s (Y,U) * K t (U,Z) ∂μ) = K (addDuration s t) (Y,Z)) :
    ∀ (n : ℕ) (s : Fin (n + 1) → Duration) (Y Z : A), Y ∈ D → Z ∈ D →
      (∫⁻ c, chainProduct K s Y Z c ∂Measure.pi (fun _ => μ)) =
        K (totalDuration s) (Y,Z) := by
  intro n
  induction n with
  | zero =>
    intro s Y Z _ _
    simp [chainProduct, totalDuration_zero, Fin.snoc_zero]
  | succ n ih =>
    intro s Y Z hY hZ
    rw [lintegral_pi_cons μ _ (chainProduct_measurable K hK s Y Z)]
    simp_rw [chainProduct_cons]
    calc
      _ = ∫⁻ U, K (s 0) (Y,U) *
          (∫⁻ c, chainProduct K (fun i => s i.succ) U Z c ∂Measure.pi (fun _ => μ)) ∂μ := by
        apply lintegral_congr
        intro U
        exact lintegral_const_mul _ (chainProduct_measurable K hK _ _ _)
      _ = ∫⁻ U, K (s 0) (Y,U) * K (totalDuration (fun i => s i.succ)) (U,Z) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hD] with U hU
        rw [ih _ _ _ hU hZ]
      _ = K (totalDuration s) (Y,Z) := by
        rw [hcomp _ _ _ _ hY hZ, totalDuration_succ]

omit [MeasurableSpace A] in
theorem snoc_tail_next {n : ℕ} (c : Fin (n + 1) → A) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ => A) (Fin.tail c) (c 0) i = c (SFLean.Full.Slabs.nextIndex i) := by
  cases i using Fin.lastCases with
  | last => simp [SFLean.Full.Slabs.nextIndex]
  | cast i =>
    simp only [Fin.snoc_castSucc, Fin.tail]
    congr 1
    apply Fin.ext
    simp [SFLean.Full.Slabs.nextIndex, Nat.mod_eq_of_lt (Nat.succ_lt_succ i.isLt)]

def cyclicProduct {n : ℕ} (K : Duration → A × A → ℝ≥0∞)
    (s : Fin (n + 1) → Duration) (c : Fin (n + 1) → A) : ℝ≥0∞ :=
  ∏ i, K (s i) (c i, c (SFLean.Full.Slabs.nextIndex i))

theorem cyclicProduct_measurable {n : ℕ} (K : Duration → A × A → ℝ≥0∞)
    (hK : ∀ s, Measurable (K s)) (s : Fin (n + 1) → Duration) :
    Measurable (cyclicProduct K s) := by
  unfold cyclicProduct
  apply Finset.measurable_prod
  intro i _
  exact (hK (s i)).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply _))

omit [MeasurableSpace A] in
theorem cyclicProduct_eq_chain {n : ℕ} (K : Duration → A × A → ℝ≥0∞)
    (s : Fin (n + 1) → Duration) (c : Fin (n + 1) → A) :
    cyclicProduct K s c = chainProduct K s (c 0) (c 0) (Fin.tail c) := by
  simp [cyclicProduct, chainProduct, snoc_tail_next]

theorem cyclic_integral (μ : Measure A) [SigmaFinite μ] (D : Set A)
    (hD : ∀ᵐ Y ∂μ, Y ∈ D) (K : Duration → A × A → ℝ≥0∞)
    (hK : ∀ s, Measurable (K s))
    (hcomp : ∀ (s t : Duration) (Y Z : A), Y ∈ D → Z ∈ D →
      (∫⁻ U, K s (Y,U) * K t (U,Z) ∂μ) = K (addDuration s t) (Y,Z))
    (n : ℕ) (s : Fin (n + 1) → Duration) :
    (∫⁻ c, cyclicProduct K s c ∂Measure.pi (fun _ => μ)) =
      ∫⁻ Y, K (totalDuration s) (Y,Y) ∂μ := by
  rw [lintegral_pi_cons μ _ (cyclicProduct_measurable K hK s)]
  apply lintegral_congr_ae
  filter_upwards [hD] with Y hY
  simp only [cyclicProduct_eq_chain, Fin.cons_zero, Fin.tail_cons]
  exact chain_integral μ D hD K hK hcomp n s Y Y hY hY

theorem cyclic_integral_total (μ : Measure A) [SigmaFinite μ] (D : Set A)
    (hD : ∀ᵐ Y ∂μ, Y ∈ D) (K : Duration → A × A → ℝ≥0∞)
    (hK : ∀ s, Measurable (K s))
    (hcomp : ∀ (s t : Duration) (Y Z : A), Y ∈ D → Z ∈ D →
      (∫⁻ U, K s (Y,U) * K t (U,Z) ∂μ) = K (addDuration s t) (Y,Z))
    (J : ℕ) (hJ : 0 < J) (s : Fin J → Duration) (β : Duration)
    (hsum : ∑ i, (s i).val = β.val) :
    (∫⁻ c, ∏ i, K (s i) (c i, c (SFLean.Full.Slabs.nextIndex i))
      ∂Measure.pi (fun _ : Fin J => μ)) = ∫⁻ Y, K β (Y,Y) ∂μ := by
  cases J with
  | zero => omega
  | succ n =>
    have ht : totalDuration s = β := Subtype.ext hsum
    simpa only [cyclicProduct, ht] using cyclic_integral μ D hD K hK hcomp n s

theorem startLaw_finite (N : ℕ) (L : Length) : IsFiniteMeasure (startLaw N L) := by
  let B : Set R3 := WithLp.toLp 2 '' (Set.univ.pi (fun _ : Fin 3 => Icc (0 : ℝ) L.val))
  have hB : IsCompact B := (isCompact_univ_pi (fun _ => isCompact_Icc)).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ))
  have hBN : IsCompact (Set.univ.pi (fun _ : Fin N => B)) :=
    isCompact_univ_pi (fun _ => hB)
  have hsub : fundamentalCube N L ⊆ Set.univ.pi (fun _ : Fin N => B) := by
    intro X hX i _
    refine ⟨WithLp.ofLp (X i), ?_, by simp⟩
    intro c _
    exact ⟨(hX i c).1, (hX i c).2.le⟩
  let : IsFiniteMeasureOnCompacts (configurationLebesgue N) := by
    dsimp [configurationLebesgue, euclideanLebesgue]
    infer_instance
  apply isFiniteMeasure_restrict.mpr
  exact (measure_mono hsub |>.trans_lt hBN.measure_lt_top).ne

theorem torus_cut_sigmaFinite (N : ℕ) (L : Length) (a : ℝ) :
    SigmaFinite (SFLean.Full.Slabs.cutMeasure (SFLean.Full.Slabs.torusGas N L a)) := by
  let : IsFiniteMeasure (startLaw N L) := startLaw_finite N L
  dsimp [SFLean.Full.Slabs.cutMeasure, SFLean.Full.Slabs.torusGas, torusLebesgue]
  infer_instance

theorem container_cut_sigmaFinite (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3) :
    SigmaFinite (SFLean.Full.Slabs.cutMeasure (SFLean.Full.Slabs.containerGas N L a Ω x₀)) := by
  let : SigmaFinite (configurationLebesgue N) := by
    dsimp [configurationLebesgue, euclideanLebesgue]
    infer_instance
  dsimp [SFLean.Full.Slabs.cutMeasure, SFLean.Full.Slabs.containerGas]
  infer_instance

open SFLean.Full.Slabs

theorem cut_density_of_semigroup {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) [SigmaFinite (cutMeasure G)] (hsched : ScheduleStatement)
    (hD : MeasurableSet G.configurations) (hK : ∀ s, Measurable (kernelMass G s))
    (hcomp : ∀ (s t : Duration) (Y Z), Y ∈ G.configurations → Z ∈ G.configurations →
      (∫⁻ U, kernelMass G s (Y,U) * kernelMass G t (U,Z) ∂cutMeasure G) =
        kernelMass G (addDuration s t) (Y,Z))
    (htrace : ∀ β : Duration, (∫⁻ Y, kernelMass G β (Y,Y) ∂cutMeasure G) = G.Z β)
    (hZ : ∀ β : Duration, G.Z β ≠ 0 ∧ G.Z β ≠ ⊤)
    (β δ : Duration) (hδ : δ.val ≤ β.val) :
    Measurable (cutDensity G β δ) ∧ ∫⁻ c, cutDensity G β δ c ∂cutBase G β δ = 1 := by
  have hprod : Measurable (fun c : Cuts N X β δ =>
      ∏ j, kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c)) := by
    apply Finset.measurable_prod
    intro j _
    exact (hK _).comp ((measurable_pi_apply j).prodMk (measurable_pi_apply (nextIndex j)))
  refine ⟨hprod.const_mul _, ?_⟩
  have hJ : 0 < slabCount β δ := by
    have hfull := (hsched β δ hδ).1
    dsimp [slabCount]
    omega
  have hsum := (hsched β δ hδ).2.2.2.1
  have hmem : ∀ᵐ Y ∂cutMeasure G, Y ∈ G.configurations := ae_restrict_mem hD
  have hint := cyclic_integral_total (cutMeasure G) G.configurations hmem
    (kernelMass G) hK hcomp (slabCount β δ) hJ (slabDuration β δ) β hsum
  change (∫⁻ c, (G.Z β)⁻¹ *
    (∏ j, kernelMass G (slabDuration β δ j) (adjacentCuts β δ j c)) ∂cutBase G β δ) = 1
  rw [lintegral_const_mul _ hprod]
  change (G.Z β)⁻¹ * (∫⁻ c, ∏ j,
    kernelMass G (slabDuration β δ j) (c j, c (nextIndex j))
      ∂Measure.pi (fun _ => cutMeasure G)) = 1
  rw [hint, htrace, ENNReal.inv_mul_cancel (hZ β).1 (hZ β).2]

theorem CyclicIntegralNodeStatement_holds : SFLean.Full.Slabs.CyclicIntegralNodeStatement := by
  intro hsched hmeas _ hcomp htrace hnormal
  constructor
  · intro N L a hstanding
    let : SigmaFinite (cutMeasure (torusGas N L a)) := torus_cut_sigmaFinite N L a
    have hm := hmeas.1 N L a hstanding
    exact cut_density_of_semigroup (torusGas N L a) hsched hm.1
      (fun s => (hm.2.2 s).2) (hcomp.1 N L a hstanding) (htrace.1 N L a hstanding)
      (fun β => ⟨(hnormal.1 N L a hstanding β).1, (hnormal.1 N L a hstanding β).2.1⟩)
  · intro N L a Ω x₀ hstanding
    let : SigmaFinite (cutMeasure (containerGas N L a Ω x₀)) :=
      container_cut_sigmaFinite N L a Ω x₀
    have hm := hmeas.2 N L a Ω x₀ hstanding
    exact cut_density_of_semigroup (containerGas N L a Ω x₀) hsched hm.1
      (fun s => (hm.2.2 s).2) (hcomp.2 N L a Ω x₀ hstanding) (htrace.2 N L a Ω x₀ hstanding)
      (fun β => ⟨(hnormal.2 N L a Ω x₀ hstanding β).1,
        (hnormal.2 N L a Ω x₀ hstanding β).2.1⟩)

end SFLean.Full.W.SLW044
