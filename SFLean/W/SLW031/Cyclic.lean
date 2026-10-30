module

public import SFLean.W.SLW031.RawMass
public import SFLean.Full.Slabs.Elementary
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW031
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {A : Type*} [MeasurableSpace A]

theorem lintegral_pi_cons {n : ℕ} (μ : Measure A) [SigmaFinite μ]
    (f : (Fin (n+1) → A) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ c, f c ∂Measure.pi (fun _ => μ)) =
      ∫⁻ x, ∫⁻ c, f (Fin.cons x c) ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => A) 0
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).symm
  rw [← h.lintegral_comp_emb e.symm.measurableEmbedding f]
  change (∫⁻ p : A × (Fin n → A), f (e.symm p) ∂μ.prod (Measure.pi (fun _ => μ))) = _
  rw [lintegral_prod (fun p : A × (Fin n → A) => f (e.symm p))
    (hf.comp e.symm.measurable).aemeasurable]
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]

def durationSum {n : ℕ} (s : Fin (n+1) → Duration) : Duration :=
  ⟨∑ i, (s i).val, Finset.sum_pos (fun i _ => (s i).property) Finset.univ_nonempty⟩

theorem durationSum_cons {n : ℕ} (t : Duration) (s : Fin (n+1) → Duration) :
    durationSum (Fin.cons t s) = addDuration t (durationSum s) := by
  apply Subtype.ext
  simp [durationSum, addDuration, Fin.sum_univ_succ]

/-- The product over a chain with two retained endpoints and n intermediate cuts. -/
def chainWeight (K : Duration → A → A → ℝ≥0∞) {n : ℕ}
    (s : Fin (n+1) → Duration) (x y : A) (c : Fin n → A) : ℝ≥0∞ :=
  ∏ i, K (s i) (Fin.cons (α := fun _ => A) x c i) (Fin.snoc (α := fun _ => A) c y i)

theorem chainWeight_cons (K : Duration → A → A → ℝ≥0∞) {n : ℕ}
    (t : Duration) (s : Fin (n+1) → Duration) (x z y : A) (c : Fin n → A) :
    chainWeight K (Fin.cons t s) x y (Fin.cons z c) =
      K t x z * chainWeight K s z y c := by
  unfold chainWeight
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem measurable_chainWeight (K : Duration → A → A → ℝ≥0∞)
    (hm : ∀ t, Measurable (Function.uncurry (K t))) {n : ℕ}
    (s : Fin (n+1) → Duration) :
    Measurable (fun p : (A × A) × (Fin n → A) => chainWeight K s p.1.1 p.1.2 p.2) := by
  unfold chainWeight
  apply Finset.measurable_prod
  intro i _
  apply (hm (s i)).comp (f := fun p : (A × A) × (Fin n → A) =>
    (Fin.cons (α := fun _ => A) p.1.1 p.2 i, Fin.snoc (α := fun _ => A) p.2 p.1.2 i))
  apply Measurable.prodMk
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using measurable_fst.fst
    · simpa only [Fin.cons_succ, Function.comp_def] using
        (measurable_pi_apply j).comp measurable_snd
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using measurable_fst.snd
    · simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (measurable_pi_apply j).comp measurable_snd

theorem chainWeight_integral (μ : Measure A) [SigmaFinite μ] (D : Set A)
    (hsupport : ∀ᵐ x ∂μ, x ∈ D) (K : Duration → A → A → ℝ≥0∞)
    (hm : ∀ t, Measurable (Function.uncurry (K t)))
    (hcomp : ∀ (t u : Duration) (x y), x ∈ D → y ∈ D →
      (∫⁻ z, K t x z * K u z y ∂μ) = K (addDuration t u) x y)
    {n : ℕ} (s : Fin (n+1) → Duration) (x y : A) (hx : x ∈ D) (hy : y ∈ D) :
    (∫⁻ c, chainWeight K s x y c ∂Measure.pi (fun _ : Fin n => μ)) =
      K (durationSum s) x y := by
  induction n generalizing x y with
  | zero =>
    have hs : durationSum s = s 0 := by apply Subtype.ext; simp [durationSum]
    simp [chainWeight, hs, Fin.snoc_zero]
  | succ n ih =>
    have he : s = Fin.cons (s 0) (fun i => s i.succ) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [he, durationSum_cons]
    have hf : Measurable (chainWeight K (Fin.cons (s 0) (fun i => s i.succ)) x y) :=
      (measurable_chainWeight K hm _).comp
        ((measurable_const.prodMk measurable_const).prodMk measurable_id)
    rw [lintegral_pi_cons μ _ hf]
    simp_rw [chainWeight_cons]
    trans ∫⁻ z, K (s 0) x z * K (durationSum (fun i => s i.succ)) z y ∂μ
    · apply lintegral_congr_ae
      filter_upwards [hsupport] with z hz
      have ht : Measurable (chainWeight K (fun i => s i.succ) z y) :=
        (measurable_chainWeight K hm _).comp
          ((measurable_const.prodMk measurable_const).prodMk measurable_id)
      rw [lintegral_const_mul _ ht, ih _ z y hz hy]
    · exact hcomp _ _ x y hx hy

theorem chainWeight_cycle (K : Duration → A → A → ℝ≥0∞) {n : ℕ}
    (s : Fin (n+1) → Duration) (c : Fin (n+1) → A) :
    chainWeight K s (c 0) (c 0) (fun i => c i.succ) =
      ∏ i, K (s i) (c i) (c (nextIndex i)) := by
  unfold chainWeight
  apply Finset.prod_congr rfl
  intro i _
  congr 1
  · refine Fin.cases ?_ (fun j => ?_) i <;> simp
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [nextIndex]
    · rw [Fin.snoc_castSucc]
      congr 1
      apply Fin.ext
      simp [nextIndex, Nat.mod_eq_of_lt (show j.val + 1 < n+1 by omega)]

/-- Tonelli and repeated composition turn a closed chain into one diagonal kernel. -/
theorem cyclic_integral (μ : Measure A) [SigmaFinite μ] (D : Set A)
    (hsupport : ∀ᵐ x ∂μ, x ∈ D) (K : Duration → A → A → ℝ≥0∞)
    (hm : ∀ t, Measurable (Function.uncurry (K t)))
    (hcomp : ∀ (t u : Duration) (x y), x ∈ D → y ∈ D →
      (∫⁻ z, K t x z * K u z y ∂μ) = K (addDuration t u) x y)
    {n : ℕ} (s : Fin (n+1) → Duration) :
    (∫⁻ c, ∏ i, K (s i) (c i) (c (nextIndex i))
      ∂Measure.pi (fun _ : Fin (n+1) => μ)) =
        ∫⁻ x, K (durationSum s) x x ∂μ := by
  have hf : Measurable (fun c : Fin (n+1) → A =>
      ∏ i, K (s i) (c i) (c (nextIndex i))) :=
    Finset.measurable_prod _ fun i _ =>
      (hm (s i)).comp (f := fun c : Fin (n+1) → A => (c i, c (nextIndex i)))
        ((measurable_pi_apply i).prodMk (measurable_pi_apply (nextIndex i)))
  rw [lintegral_pi_cons μ _ hf]
  apply lintegral_congr_ae
  filter_upwards [hsupport] with x hx
  have he (c : Fin n → A) :
      (∏ i, K (s i) (Fin.cons (α := fun _ => A) x c i)
        (Fin.cons (α := fun _ => A) x c (nextIndex i))) =
        chainWeight K s x x c := by
    simpa only [Fin.cons_zero, Fin.cons_succ] using
      (chainWeight_cycle K s (Fin.cons x c)).symm
  simp_rw [he]
  exact chainWeight_integral μ D hsupport K hm hcomp s x x hx hx

theorem cyclic_integral_total (μ : Measure A) [SigmaFinite μ] (D : Set A)
    (hsupport : ∀ᵐ x ∂μ, x ∈ D) (K : Duration → A → A → ℝ≥0∞)
    (hm : ∀ t, Measurable (Function.uncurry (K t)))
    (hcomp : ∀ (t u : Duration) (x y), x ∈ D → y ∈ D →
      (∫⁻ z, K t x z * K u z y ∂μ) = K (addDuration t u) x y)
    {J : ℕ} (hJ : 0 < J) (s : Fin J → Duration) (β : Duration)
    (hsum : (∑ i, (s i).val) = β.val) :
    (∫⁻ c, ∏ i, K (s i) (c i) (c (nextIndex i))
      ∂Measure.pi (fun _ : Fin J => μ)) = ∫⁻ x, K β x x ∂μ := by
  cases J with
  | zero => omega
  | succ n =>
    have he : durationSum s = β := Subtype.ext hsum
    rw [cyclic_integral μ D hsupport K hm hcomp s, he]

theorem cutDensity_integral_of {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (G : Gas N X) [SigmaFinite (cutMeasure G)] (hD : MeasurableSet G.configurations)
    (hm : ∀ t : Duration, Measurable (kernelMass G t))
    (hcomp : ∀ (t u : Duration) (x y), x ∈ G.configurations → y ∈ G.configurations →
      (∫⁻ z, kernelMass G t (x,z) * kernelMass G u (z,y) ∂cutMeasure G) =
        kernelMass G (addDuration t u) (x,y))
    (htrace : ∀ t : Duration, (∫⁻ x, kernelMass G t (x,x) ∂cutMeasure G) = G.Z t)
    (β δ : Duration) (hle : δ.val ≤ β.val) (hzero : G.Z β ≠ 0) (hfinite : G.Z β ≠ ⊤) :
    Measurable (cutDensity G β δ) ∧ (∫⁻ c, cutDensity G β δ c ∂cutBase G β δ) = 1 := by
  refine ⟨measurable_cutDensity G β δ hm, ?_⟩
  have hn := (schedule β δ hle).1
  have hJ : 0 < slabCount β δ := by unfold slabCount; omega
  have hs := (schedule β δ hle).2.2.2.1
  have he := cyclic_integral_total (cutMeasure G) G.configurations
    (ae_restrict_mem hD) (fun t x y => kernelMass G t (x,y)) hm hcomp
    hJ (slabDuration β δ) β hs
  rw [htrace] at he
  have hp : Measurable (fun c : Cuts N X β δ =>
      ∏ j, kernelMass G (slabDuration β δ j) (c j, c (nextIndex j))) :=
    Finset.measurable_prod _ fun j _ =>
      (hm (slabDuration β δ j)).comp ((measurable_pi_apply j).prodMk
        (measurable_pi_apply (nextIndex j)))
  unfold cutDensity cutBase adjacentCuts
  rw [lintegral_const_mul _ hp, he, ENNReal.inv_mul_cancel hzero hfinite]

end SFLean.Full.W.SLW031
