module

public import SFLean.W.F2SAN005.BridgeProducts

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.F2SAN005

theorem lintegral_fin_prod (N : ℕ) {X : Type*}
    [MeasurableSpace X] (μ : Fin N → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : Fin N → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w, ∏ i, f i (w i) ∂Measure.pi μ) = ∏ i, ∫⁻ w, f i w ∂μ i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk,
      Fin.cons_zero, Fin.cons_succ, cast_eq]
    have hm : Measurable (fun w : Fin N → X => ∏ i, f i.succ (w i)) :=
      Finset.measurable_prod _ (fun i _ => (hf i.succ).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable,
      ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ)]

theorem lintegral_pi_prod {ι X : Type*} [Fintype ι]
    [MeasurableSpace X] (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)]
    (f : ι → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w, ∏ i, f i (w i) ∂Measure.pi μ) = ∏ i, ∫⁻ w, f i w ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_prod _ _ _ (fun i => hf (e i))

theorem masked_pi_factor {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (p : ι → Prop) [DecidablePred p] (μ : ι → Measure X) [∀ i, SigmaFinite (μ i)]
    (A : Set ({i // p i} → X)) (hA : MeasurableSet A)
    (f : (i : {i // ¬p i}) → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w, A.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => w i) *
        ∏ i : {i // ¬p i}, f i (w i) ∂Measure.pi μ) =
      (Measure.pi (fun i : {i // p i} => μ i)) A *
        ∏ i : {i // ¬p i}, ∫⁻ w, f i w ∂μ i := by
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X) p
  have hE := measurePreserving_piEquivPiSubtypeProd μ p
  let F (v : ({i // p i} → X) × ({i // ¬p i} → X)) : ℝ≥0∞ :=
    A.indicator (fun _ => 1) v.1 * ∏ i, f i (v.2 i)
  have he := MeasurePreserving.lintegral_map_equiv F E hE
  change (∫⁻ w, F (E w) ∂Measure.pi μ) = _
  rw [← he]
  have hm : Measurable (fun w : {i // ¬p i} → X => ∏ i, f i (w i)) :=
    Finset.measurable_prod _ (fun i _ => (hf i).comp (measurable_pi_apply i))
  rw [show F = (fun v => A.indicator (fun _ => 1) v.1 * ∏ i, f i (v.2 i)) from rfl,
    lintegral_prod_mul (measurable_const.indicator hA).aemeasurable hm.aemeasurable,
    lintegral_indicator hA, lintegral_const, lintegral_pi_prod _ _ hf]
  simp

theorem masked_pi_compare {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (p : ι → Prop) [DecidablePred p] (μ ν : ι → Measure X)
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (A : Set ({i // p i} → X)) (hA : MeasurableSet A)
    (f g : (i : {i // ¬p i}) → X → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ i, Measurable (g i))
    (c : {i // ¬p i} → ℝ≥0∞) (heq : ∀ i : {i // p i}, μ i = ν i)
    (hb : ∀ i : {i // ¬p i}, (∫⁻ w, f i w ∂μ i) ≤ c i * ∫⁻ w, g i w ∂ν i) :
    (∫⁻ w, A.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => w i) *
        ∏ i : {i // ¬p i}, f i (w i) ∂Measure.pi μ) ≤
      (∏ i, c i) * ∫⁻ w, A.indicator (fun _ => (1 : ℝ≥0∞)) (fun i => w i) *
        ∏ i : {i // ¬p i}, g i (w i) ∂Measure.pi ν := by
  rw [masked_pi_factor p μ A hA f hf, masked_pi_factor p ν A hA g hg]
  have hμ : Measure.pi (fun i : {i // p i} => μ i) =
      Measure.pi (fun i : {i // p i} => ν i) := congrArg Measure.pi (funext heq)
  rw [hμ]
  calc
    _ ≤ (Measure.pi (fun i : {i // p i} => ν i)) A *
        ∏ i : {i // ¬p i}, c i * ∫⁻ w, g i w ∂ν i :=
      mul_le_mul_right (Finset.prod_le_prod (fun i _ => hb i)) _
    _ = _ := by rw [Finset.prod_mul_distrib]; ac_rfl

end SFLean.Full.W.F2SAN005
