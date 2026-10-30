module

public import SFLean.W.SLW050.Chain
public import SFLean.W.SLW050.MeasureFamilies
public import SFLean.W.PATH012.Splitting

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false

namespace SFLean.Full.W.SLX007
open SFLean.Full.Defs.Paths SFLean.Full.Slabs
open SFLean.Full.W.SLW050

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def foldSlabs (G : Gas N X) :
    {n : ℕ} → (Fin (n+1) → Duration) → (Fin (n+1) → Slab N X) → Slab N X
  | 0, _, p => p 0
  | n+1, t, p => binaryCat G (t 0) (chainDuration (fun i => t i.succ))
      (p 0) (foldSlabs G (fun i => t i.succ) (fun i => p i.succ))

def chainProduct (G : Gas N X) {n : ℕ} (t : Fin (n+1) → Duration)
    (x : Fin n → Config N X) (Y Z : Config N X) : Measure (Fin (n+1) → Slab N X) :=
  Measure.pi fun i => rawSlab G (t i)
    ((Fin.cons Y x : Fin (n+1) → Config N X) i,
      (Fin.snoc x Z : Fin (n+1) → Config N X) i)

theorem measurable_foldSlabs (G : Gas N X)
    (hb : ∀ s t, Measurable (fun p : Slab N X × Slab N X => binaryCat G s t p.1 p.2))
    {n : ℕ} (t : Fin (n+1) → Duration) : Measurable (foldSlabs G t) := by
  induction n with
  | zero => exact measurable_pi_apply 0
  | succ n ih =>
    change Measurable (fun p : Fin (n+2) → Slab N X =>
      binaryCat G (t 0) (chainDuration (fun i => t i.succ)) (p 0)
        (foldSlabs G (fun i => t i.succ) (fun i => p i.succ)))
    have ht : Measurable (fun p : Fin (n+2) → Slab N X => fun i : Fin (n+1) => p i.succ) :=
      Measurable.of_eval fun i => measurable_pi_apply i.succ
    have hr := (ih (fun i => t i.succ)).comp ht
    exact (hb (t 0) (chainDuration (fun i => t i.succ))).comp
      ((measurable_pi_apply (0 : Fin (n+2))).prodMk hr)

theorem measurable_chainProduct (G : Gas N X)
    (hm : ∀ s, Measurable (rawSlab G s))
    (hf : ∀ s c, IsFiniteMeasure (rawSlab G s c))
    {n : ℕ} (t : Fin (n+1) → Duration) (Y Z : Config N X) :
    Measurable (fun x => chainProduct G t x Y Z) := by
  letI : ∀ (i : Fin (n+1)) (x : Fin n → Config N X), IsFiniteMeasure (rawSlab G (t i)
      ((Fin.cons Y x : Fin (n+1) → Config N X) i,
        (Fin.snoc x Z : Fin (n+1) → Config N X) i)) :=
    fun i x => hf _ _
  apply measurable_finite_pi
  intro i
  apply (hm _).comp
  apply Measurable.prodMk
  · exact (measurable_pi_apply i).comp (measurable_cons Y)
  · apply (measurable_pi_apply i).comp
    apply Measurable.of_eval
    intro j
    exact Fin.lastCases (by simpa using (measurable_const : Measurable (fun _ : Fin n → Config N X => Z)))
      (fun k => by simpa using measurable_pi_apply k) j

theorem lintegral_pi_cons {B : Type} [MeasurableSpace B] {n : ℕ}
    (μ : Fin (n+1) → Measure B) [∀ i, SigmaFinite (μ i)]
    (f : (Fin (n+1) → B) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p ∂Measure.pi μ) =
      ∫⁻ a, ∫⁻ p, f (Fin.cons a p) ∂Measure.pi (fun i => μ i.succ) ∂μ 0 := by
  have hp := (measurePreserving_piFinSuccAbove μ 0).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => B) 0)
  rw [← hp.lintegral_comp hf]
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Function.comp_apply, cast_eq,
    Fin.zero_succAbove] using
    (lintegral_prod _ (hf.comp hp.measurable).aemeasurable)

theorem chainProduct_cons_integral (G : Gas N X)
    (hf : ∀ s c, IsFiniteMeasure (rawSlab G s c)) {n : ℕ}
    (t : Fin (n+2) → Duration) (x : Fin n → Config N X) (Y U Z : Config N X)
    (f : (Fin (n+2) → Slab N X) → ℝ≥0∞) (hm : Measurable f) :
    (∫⁻ p, f p ∂chainProduct G t (Fin.cons U x) Y Z) =
      ∫⁻ d, ∫⁻ p, f (Fin.cons d p)
        ∂chainProduct G (fun i => t i.succ) x U Z ∂rawSlab G (t 0) (Y,U) := by
  letI : ∀ s c, IsFiniteMeasure (rawSlab G s c) := hf
  rw [chainProduct, lintegral_pi_cons _ _ hm]
  simp only [Fin.cons_zero, Fin.snoc_apply_zero, Fin.cons_succ, snoc_succ]
  rfl

theorem measurable_chain_test (G : Gas N X)
    (hm : ∀ s, Measurable (rawSlab G s))
    (hf : ∀ s c, IsFiniteMeasure (rawSlab G s c))
    (hb : ∀ s t, Measurable (fun p : Slab N X × Slab N X => binaryCat G s t p.1 p.2))
    {n : ℕ} (t : Fin (n+1) → Duration) (Y Z : Config N X)
    (f : Slab N X → ℝ≥0∞) (hF : Measurable f) :
    Measurable (fun x => ∫⁻ p, f (foldSlabs G t p) ∂chainProduct G t x Y Z) :=
  (Measure.measurable_lintegral (hF.comp (measurable_foldSlabs G hb t))).comp
    (measurable_chainProduct G hm hf t Y Z)

theorem measurable_parametric_chain_test (G : Gas N X)
    (hm : ∀ s, Measurable (rawSlab G s))
    (hf : ∀ s c, IsFiniteMeasure (rawSlab G s c))
    {n : ℕ} (t : Fin (n+1) → Duration) (Y Z : Config N X)
    (H : Slab N X × (Fin (n+1) → Slab N X) → ℝ≥0∞) (hH : Measurable H) :
    Measurable (fun z : (Fin n → Config N X) × Slab N X =>
      ∫⁻ p, H (z.2,p) ∂chainProduct G t z.1 Y Z) := by
  letI : ∀ s c, IsFiniteMeasure (rawSlab G s c) := hf
  letI : ∀ z : (Fin n → Config N X) × Slab N X,
      IsFiniteMeasure (chainProduct G t z.1 Y Z) := fun _ => by
    unfold chainProduct
    infer_instance
  have hj := measurable_pair_finite (fun z : (Fin n → Config N X) × Slab N X =>
      chainProduct G t z.1 Y Z)
    ((measurable_chainProduct G hm hf t Y Z).comp measurable_fst)
    (fun z => z.2) measurable_snd
  have h := (Measure.measurable_lintegral hH).comp hj
  change Measurable (fun z : (Fin n → Config N X) × Slab N X =>
    ∫⁻ q, H q ∂(chainProduct G t z.1 Y Z).map (Prod.mk z.2)) at h
  simpa only [lintegral_map hH measurable_prodMk_left] using h

theorem chain_integral (G : Gas N X)
    (hm : ∀ s, Measurable (rawSlab G s))
    (hf : ∀ s c, IsFiniteMeasure (rawSlab G s c))
    (hb : ∀ s t, Measurable (fun p : Slab N X × Slab N X => binaryCat G s t p.1 p.2))
    [SigmaFinite (cutMeasure G)]
    (hD : ∀ᵐ Y ∂cutMeasure G, Y ∈ G.configurations)
    (hc : ∀ (s t : Duration) Y Z, Y ∈ G.configurations → Z ∈ G.configurations →
      (cutMeasure G).bind (fun U =>
        ((rawSlab G s (Y,U)).prod (rawSlab G t (U,Z))).map
          (fun p => binaryCat G s t p.1 p.2)) = rawSlab G (addDuration s t) (Y,Z))
    {n : ℕ} (t : Fin (n+1) → Duration) (Y Z : Config N X)
    (hY : Y ∈ G.configurations) (hZ : Z ∈ G.configurations)
    (f : Slab N X → ℝ≥0∞) (hF : Measurable f) :
    (∫⁻ x, ∫⁻ p, f (foldSlabs G t p) ∂chainProduct G t x Y Z
      ∂Measure.pi (fun _ : Fin n => cutMeasure G)) =
        ∫⁻ d, f d ∂rawSlab G (chainDuration t) (Y,Z) := by
  letI : ∀ s c, IsFiniteMeasure (rawSlab G s c) := hf
  induction n generalizing Y Z f with
  | zero =>
    simp only [lintegral_unique, Measure.pi_univ, Fin.prod_univ_zero, mul_one]
    have he : chainProduct G t default Y Z =
        Measure.pi (fun _ : Fin 1 => rawSlab G (t 0) (Y,Z)) := by
      unfold chainProduct
      congr 1
      funext i
      have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      simp only [Fin.cons_zero, Fin.snoc_zero]
    rw [he]
    exact (measurePreserving_piUnique
      (fun _ : Fin 1 => rawSlab G (t 0) (Y,Z))).lintegral_comp hF
  | succ n ih =>
    let r : Fin (n+1) → Duration := fun i => t i.succ
    let T := chainDuration r
    let H : Slab N X × (Fin (n+1) → Slab N X) → ℝ≥0∞ :=
      fun z => f (binaryCat G (t 0) T z.1 (foldSlabs G r z.2))
    have hH : Measurable H := hF.comp ((hb _ _).comp
      (measurable_fst.prodMk ((measurable_foldSlabs G hb r).comp measurable_snd)))
    rw [lintegral_fin_cons (cutMeasure G) _ (measurable_chain_test G hm hf hb t Y Z f hF)]
    calc
      _ = ∫⁻ U, ∫⁻ x, ∫⁻ d, ∫⁻ p, H (d,p)
          ∂chainProduct G r x U Z ∂rawSlab G (t 0) (Y,U)
          ∂Measure.pi (fun _ : Fin n => cutMeasure G) ∂cutMeasure G := by
        apply lintegral_congr
        intro U
        apply lintegral_congr
        intro x
        simpa only [foldSlabs, Fin.cons_zero, Fin.cons_succ] using
          chainProduct_cons_integral G hf t x Y U Z (fun p => f (foldSlabs G t p))
            (hF.comp (measurable_foldSlabs G hb t))
      _ = ∫⁻ U, ∫⁻ d, ∫⁻ x, ∫⁻ p, H (d,p) ∂chainProduct G r x U Z
          ∂Measure.pi (fun _ : Fin n => cutMeasure G)
          ∂rawSlab G (t 0) (Y,U) ∂cutMeasure G := by
        apply lintegral_congr
        intro U
        exact lintegral_lintegral_swap
          (measurable_parametric_chain_test G hm hf r U Z H hH).aemeasurable
      _ = ∫⁻ U, ∫⁻ d, ∫⁻ e, f (binaryCat G (t 0) T d e)
          ∂rawSlab G T (U,Z) ∂rawSlab G (t 0) (Y,U) ∂cutMeasure G := by
        apply lintegral_congr_ae
        filter_upwards [hD] with U hU
        apply lintegral_congr
        intro d
        exact ih r U Z hU hZ (fun e => f (binaryCat G (t 0) T d e))
          (hF.comp ((hb _ _).comp (measurable_const.prodMk measurable_id)))
      _ = ∫⁻ d, f d ∂rawSlab G (chainDuration t) (Y,Z) := by
        have hprod := PATH012.measurable_family_prod
          ((hm (t 0)).comp (measurable_const.prodMk measurable_id))
          ((hm T).comp (measurable_id.prodMk measurable_const))
          (fun U => hf (t 0) (Y,U)) (fun U => hf T (U,Z))
        have hmap := (Measure.measurable_map _ (hb (t 0) T)).comp hprod
        change Measurable (fun U =>
          ((rawSlab G (t 0) (Y,U)).prod (rawSlab G T (U,Z))).map
            (fun p => binaryCat G (t 0) T p.1 p.2)) at hmap
        rw [show chainDuration t = addDuration (t 0) T from rfl,
          ← hc (t 0) T Y Z hY hZ, Measure.lintegral_bind hmap.aemeasurable hF.aemeasurable]
        apply lintegral_congr
        intro U
        rw [lintegral_map hF (hb (t 0) T)]
        exact (lintegral_prod _ (hF.comp (hb (t 0) T)).aemeasurable).symm

end SFLean.Full.W.SLX007
