module

public import SFLean.Full.Slabs.Refinements
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false

namespace SFLean.Full.W.SLW050

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {A : Type} [MeasurableSpace A]

theorem measurable_cons {n : ℕ} (Y : A) :
    Measurable (@Fin.cons n (fun _ => A) Y) := by
  apply measurable_pi_iff.mpr
  intro i
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_const : Measurable (fun _ : Fin n → A => Y))
  · simpa only [Fin.cons_succ] using measurable_pi_apply k

theorem lintegral_fin_cons (μ : Measure A) [SigmaFinite μ] {n : ℕ}
    (f : (Fin (n + 1) → A) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂Measure.pi (fun _ => μ)) =
      ∫⁻ a, ∫⁻ x, f (Fin.cons a x) ∂Measure.pi (fun _ => μ) ∂μ := by
  have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => A) 0)
  rw [← hp.lintegral_comp hf]
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Equiv.coe_fn_mk, Fin.insertNth_zero, Function.comp_apply, cast_eq] using
    (lintegral_prod _ (hf.comp hp.measurable).aemeasurable)

def chainWeight (K : Duration → A × A → ℝ≥0∞) :
    {n : ℕ} → (Fin (n + 1) → Duration) → (Fin n → A) → A → A → ℝ≥0∞
  | 0, t, _, Y, Z => K (t 0) (Y, Z)
  | n + 1, t, x, Y, Z =>
      K (t 0) (Y, x 0) * chainWeight K (fun i => t i.succ) (fun i => x i.succ) (x 0) Z

def chainDuration : {n : ℕ} → (Fin (n + 1) → Duration) → Duration
  | 0, t => t 0
  | n + 1, t => addDuration (t 0) (chainDuration (fun i => t i.succ))

theorem chainDuration_val {n : ℕ} (t : Fin (n + 1) → Duration) :
    (chainDuration t).val = ∑ i, (t i).val := by
  induction n with
  | zero => simp [chainDuration]
  | succ n ih => simp only [chainDuration, addDuration, Fin.sum_univ_succ, ih]

theorem measurable_chainWeight (K : Duration → A × A → ℝ≥0∞)
    (hK : ∀ s, Measurable (K s)) {n : ℕ} (t : Fin (n + 1) → Duration) :
    Measurable (fun p : A × (Fin n → A) × A => chainWeight K t p.2.1 p.1 p.2.2) := by
  induction n with
  | zero => exact (hK _).comp (measurable_fst.prodMk measurable_snd.snd)
  | succ n ih =>
      exact ((hK _).comp (measurable_fst.prodMk
        ((measurable_pi_apply 0).comp measurable_snd.fst))).mul
        ((ih (fun i => t i.succ)).comp
          (((measurable_pi_apply 0).comp measurable_snd.fst).prodMk
            ((measurable_pi_iff.mpr fun i : Fin n =>
              (measurable_pi_apply i.succ).comp measurable_snd.fst).prodMk measurable_snd.snd)))

theorem chain_integral (μ : Measure A) [SigmaFinite μ] (D : Set A)
    (hD : ∀ᵐ x ∂μ, x ∈ D) (K : Duration → A × A → ℝ≥0∞)
    (hK : ∀ s, Measurable (K s))
    (hcomp : ∀ (s t : Duration) Y Z, Y ∈ D → Z ∈ D →
      (∫⁻ U, K s (Y, U) * K t (U, Z) ∂μ) = K (addDuration s t) (Y, Z))
    {n : ℕ} (t : Fin (n + 1) → Duration) (Y Z : A) (hY : Y ∈ D) (hZ : Z ∈ D) :
    (∫⁻ x, chainWeight K t x Y Z ∂Measure.pi (fun _ => μ)) =
      K (chainDuration t) (Y, Z) := by
  induction n generalizing Y Z with
  | zero => simp [chainWeight, chainDuration]
  | succ n ih =>
      rw [lintegral_fin_cons μ (fun x => chainWeight K t x Y Z)
        ((measurable_chainWeight K hK t).comp
          (measurable_const.prodMk (measurable_id.prodMk measurable_const)))]
      simp only [chainWeight, Fin.cons_zero, Fin.cons_succ]
      calc
        _ = ∫⁻ U, K (t 0) (Y, U) *
            (∫⁻ x, chainWeight K (fun i => t i.succ) x U Z ∂Measure.pi (fun _ => μ)) ∂μ := by
          apply lintegral_congr
          intro U
          exact lintegral_const_mul _ ((measurable_chainWeight K hK _).comp
            (measurable_const.prodMk (measurable_id.prodMk measurable_const)))
        _ = ∫⁻ U, K (t 0) (Y, U) * K (chainDuration (fun i => t i.succ)) (U, Z) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hD] with U hU
          rw [ih _ U Z hU hZ]
        _ = _ := hcomp _ _ _ _ hY hZ

theorem snoc_succ {n : ℕ} (x : Fin (n + 1) → A) (Z : A) (i : Fin (n + 1)) :
    (Fin.snoc x Z : Fin (n + 2) → A) i.succ =
      (Fin.snoc (fun k : Fin n => x k.succ) Z : Fin (n + 1) → A) i := by
  rw [← Fin.cons_self_tail x, ← Fin.cons_snoc_eq_snoc_cons]
  simp only [Fin.cons_succ]

theorem chainWeight_prod (K : Duration → A × A → ℝ≥0∞) {n : ℕ}
    (t : Fin (n + 1) → Duration) (x : Fin n → A) (Y Z : A) :
    chainWeight K t x Y Z =
      ∏ i, K (t i) ((Fin.cons Y x : Fin (n + 1) → A) i,
        (Fin.snoc x Z : Fin (n + 1) → A) i) := by
  induction n generalizing Y with
  | zero => simp [chainWeight, Fin.snoc_zero]
  | succ n ih =>
      rw [chainWeight, Fin.prod_univ_succ, ih]
      simp only [Fin.cons_zero, Fin.snoc_apply_zero, Fin.cons_succ, snoc_succ]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      congr 2
      exact congrFun (Fin.cons_self_tail x) i

theorem nextIndex_add {J : ℕ} [NeZero J] (i : Fin J) :
    nextIndex i = i + (1 : Fin J) := by
  apply Fin.ext
  simp [nextIndex, Fin.add_def, Nat.add_mod]

def markedWeight (K : Duration → A × A → ℝ≥0∞) {J : ℕ}
    (t : Fin J → Duration) (H : A × A → ℝ≥0∞) (j : Fin J) (c : Fin J → A) : ℝ≥0∞ :=
  ∏ i, if i = j then H (c i, c (nextIndex i)) else K (t i) (c i, c (nextIndex i))

theorem measurable_markedWeight (K : Duration → A × A → ℝ≥0∞)
    (hK : ∀ s, Measurable (K s)) {J : ℕ} (t : Fin J → Duration)
    (H : A × A → ℝ≥0∞) (hH : Measurable H) (j : Fin J) :
    Measurable (markedWeight K t H j) := by
  apply Finset.measurable_prod
  intro i _
  by_cases hij : i = j
  · simp only [hij, ite_true]
    exact hH.comp ((measurable_pi_apply j).prodMk (measurable_pi_apply _))
  · simp only [hij, ite_false]
    exact (hK _).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply _))

theorem markedWeight_cons (K : Duration → A × A → ℝ≥0∞) {n : ℕ}
    (t : Fin (n + 2) → Duration) (H : A × A → ℝ≥0∞)
    (Y Z : A) (x : Fin n → A) :
    markedWeight K t H 0 (Fin.cons Y (Fin.cons Z x)) =
      H (Y, Z) * chainWeight K (fun i => t i.succ) x Z Y := by
  rw [markedWeight, Fin.prod_univ_succ, chainWeight_prod]
  simp only [Fin.succ_ne_zero, ite_false, ite_true, Fin.cons_zero]
  have hz : nextIndex (0 : Fin (n + 2)) = (0 : Fin (n + 1)).succ := by
    apply Fin.ext
    simp [nextIndex, Nat.mod_eq_of_lt (by omega : 1 < n + 2)]
  rw [hz, Fin.cons_succ, Fin.cons_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.cons_succ]
  congr 2
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have he : nextIndex (Fin.last (n + 1)) = 0 := by
      apply Fin.ext
      simp [nextIndex]
    simp [he]
  · have he : nextIndex k.castSucc.succ = k.succ.succ := by
      apply Fin.ext
      simp [nextIndex, Nat.mod_eq_of_lt (by omega : k.val + 1 + 1 < n + 2)]
    simp [he]

theorem marked_integral_zero (μ : Measure A) [SigmaFinite μ] (D : Set A)
    (hD : ∀ᵐ x ∂μ, x ∈ D) (K : Duration → A × A → ℝ≥0∞)
    (hK : ∀ s, Measurable (K s))
    (hcomp : ∀ (s t : Duration) Y Z, Y ∈ D → Z ∈ D →
      (∫⁻ U, K s (Y, U) * K t (U, Z) ∂μ) = K (addDuration s t) (Y, Z))
    {n : ℕ} (t : Fin (n + 2) → Duration) (H : A × A → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ c, markedWeight K t H 0 c ∂Measure.pi (fun _ => μ)) =
      ∫⁻ Y, ∫⁻ Z, H (Y, Z) * K (chainDuration (fun i => t i.succ)) (Z, Y) ∂μ ∂μ := by
  have hm := measurable_markedWeight K hK t H hH 0
  calc
    _ = ∫⁻ Y, ∫⁻ Z, ∫⁻ x, H (Y, Z) * chainWeight K (fun i => t i.succ) x Z Y
        ∂Measure.pi (fun _ => μ) ∂μ ∂μ := by
      rw [lintegral_fin_cons μ _ hm]
      apply lintegral_congr
      intro Y
      rw [lintegral_fin_cons μ (fun c => markedWeight K t H 0 (Fin.cons Y c))
        (hm.comp (measurable_cons Y))]
      simp_rw [markedWeight_cons]
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [hD] with Y hY
      apply lintegral_congr_ae
      filter_upwards [hD] with Z hZ
      rw [lintegral_const_mul (f := fun x : Fin n → A => chainWeight K (fun i => t i.succ) x Z Y)
        _ ((measurable_chainWeight K hK _).comp
        (measurable_const.prodMk (measurable_id.prodMk measurable_const))),
        chain_integral μ D hD K hK hcomp _ Z Y hZ hY]

theorem markedWeight_rotate (K : Duration → A × A → ℝ≥0∞) {J : ℕ} [NeZero J]
    (t : Fin J → Duration) (H : A × A → ℝ≥0∞) (j : Fin J) (c : Fin J → A) :
    markedWeight K t H j (fun i => c ((finCycle j).symm i)) =
      markedWeight K (fun i => t (finCycle j i)) H 0 c := by
  unfold markedWeight
  rw [← Equiv.prod_comp (finCycle j)]
  apply Finset.prod_congr rfl
  intro i _
  have he : finCycle j i = j ↔ i = 0 := by
    simpa only [finCycle_apply, zero_add] using
      (finCycle j).injective.eq_iff (a := i) (b := 0)
  have hn : nextIndex (finCycle j i) = finCycle j (nextIndex i) := by
    simp only [nextIndex_add, finCycle_apply]
    ac_rfl
  simp only [he, hn, Equiv.symm_apply_apply]

theorem marked_integral (μ : Measure A) [SigmaFinite μ] (D : Set A)
    (hD : ∀ᵐ x ∂μ, x ∈ D) (K : Duration → A × A → ℝ≥0∞)
    (hK : ∀ s, Measurable (K s))
    (hcomp : ∀ (s t : Duration) Y Z, Y ∈ D → Z ∈ D →
      (∫⁻ U, K s (Y, U) * K t (U, Z) ∂μ) = K (addDuration s t) (Y, Z))
    {J : ℕ} (hJ : 2 ≤ J) (t : Fin J → Duration) (β : Duration)
    (hsum : ∑ i, (t i).val = β.val) (j : Fin J) (hlt : (t j).val < β.val)
    (H : A × A → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ c, markedWeight K t H j c ∂Measure.pi (fun _ => μ)) =
      ∫⁻ c, H c * K (complementDuration β (t j)) (c.2, c.1) ∂μ.prod μ := by
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 2 := ⟨J - 2, by omega⟩
  let e := finCycle j
  have hd : chainDuration (fun i : Fin (n + 1) => t (e i.succ)) =
      complementDuration β (t j) := by
    apply Subtype.ext
    rw [chainDuration_val]
    have hs := Equiv.sum_comp e (fun i => (t i).val)
    rw [Fin.sum_univ_succ, hsum] at hs
    have he : e 0 = j := by simp [e]
    rw [he] at hs
    simp only [complementDuration, dif_pos hlt]
    linarith
  have hp := measurePreserving_piCongrLeft (fun _ : Fin (n + 2) => μ) e
  rw [← hp.lintegral_comp (measurable_markedWeight K hK t H hH j)]
  have heq : (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 2) => A) e :
      (Fin (n + 2) → A) → (Fin (n + 2) → A)) = fun c i => c (e.symm i) := by
    funext c i
    simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast, cast_eq]
  rw [heq]
  simp_rw [show e = finCycle j from rfl, markedWeight_rotate]
  rw [marked_integral_zero μ D hD K hK hcomp _ H hH, hd]
  exact (lintegral_prod _ (hH.mul
    ((hK _).comp (measurable_snd.prodMk measurable_fst))).aemeasurable).symm

end SFLean.Full.W.SLW050
