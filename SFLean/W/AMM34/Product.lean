module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM34

theorem lintegral_fin_dep_prod (N : ℕ) {X : Fin N → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] (f : ∀ i, X i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w, ∏ i, f i (w i) ∂Measure.pi μ) = ∏ i, ∫⁻ w, f i w ∂μ i := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [← h.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk]
    simp_rw [Fin.prod_univ_succAbove (n := N) _ 0, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    have hm : Measurable (fun w : ∀ i : Fin N, X ((0 : Fin (N+1)).succAbove i) =>
        ∏ i, f ((0 : Fin (N+1)).succAbove i) (w i)) :=
      Finset.measurable_prod _ (fun i _ =>
        (hf ((0 : Fin (N+1)).succAbove i)).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable,
      ih (fun i => μ ((0 : Fin (N+1)).succAbove i))
        (fun i => f ((0 : Fin (N+1)).succAbove i))
        (fun i => hf ((0 : Fin (N+1)).succAbove i))]

theorem lintegral_dep_prod {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, SigmaFinite (μ i)] (f : ∀ i, X i → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ w, ∏ i, f i (w i) ∂Measure.pi μ) = ∏ i, ∫⁻ w, f i w ∂μ i := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact lintegral_fin_dep_prod _ _ _ (fun i => hf (e i))

theorem measurePreserving_uncurry {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {X : (i : ι) → κ i → Type*}
    [∀ i j, MeasurableSpace (X i j)] (μ : ∀ i j, Measure (X i j))
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry X).symm
      (Measure.pi fun i => Measure.pi (μ i))
      (Measure.pi fun p : Sigma κ => μ p.1 p.2) := by
  refine ⟨(MeasurableEquiv.piCurry X).symm.measurable, ?_⟩
  apply (Measure.pi_eq fun s hs => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have he : (MeasurableEquiv.piCurry X).symm ⁻¹' univ.pi s =
      univ.pi (fun i => univ.pi (fun j => s ⟨i, j⟩)) := by
    ext w
    simp [Set.mem_pi, MeasurableEquiv.coe_piCurry_symm, Sigma.forall, Sigma.uncurry]
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  simp_rw [Measure.pi_pi]

theorem lintegral_fiber_prod {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (b : ι → κ)
    (f : (j : κ) → ({i // b i = j} → E) → ℝ≥0∞)
    (hf : ∀ j, Measurable (f j)) :
    (∫⁻ w, ∏ j, f j (fun i => w i.val) ∂Measure.pi (fun _ : ι => μ)) =
      ∏ j, ∫⁻ w, f j w ∂Measure.pi (fun _ : {i // b i = j} => μ) := by
  let e := Equiv.sigmaFiberEquiv b
  let C := MeasurableEquiv.piCurry (fun (j : κ) (_ : {i // b i = j}) => E)
  have hC := measurePreserving_uncurry
    (fun (j : κ) (_ : {i // b i = j}) => μ)
  have hE := measurePreserving_piCongrLeft (fun _ : ι => μ) e
  have h := hE.comp hC
  rw [← h.lintegral_comp_emb
    (C.symm.trans (MeasurableEquiv.piCongrLeft (fun _ : ι => E) e)).measurableEmbedding]
  have he (w : (j : κ) → {i // b i = j} → E) (j : κ) :
      (fun i : {i // b i = j} =>
        ((MeasurableEquiv.piCongrLeft (fun _ : ι => E) e) (C.symm w)) i.val) = w j := by
    funext i
    rcases i with ⟨i, hi⟩
    subst j
    rfl
  refine (lintegral_congr (fun w => Finset.prod_congr rfl
    (fun j _ => congrArg (f j) (he w j)))).trans ?_
  exact lintegral_dep_prod _ _ hf

end SFLean.Full.W.AMM34
