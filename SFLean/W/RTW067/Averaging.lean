module

public import SFLean.W.RTW067.Kernel
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW067
open SFLean.Full.Routes

def rawArea (H : ℕ) (x : Vertex) (f : List Vertex → Vertex → ℝ)
    (z : AreaSeed H × AreaSeed H) : ℝ :=
  ∑ u ∈ Finset.range ((H/64)/2+1), ∑ b : Fin 4, ∑ s ∈ ({u,H/64-u} : Finset ℕ),
    f (polygon H x z.2) (translate (areaRoot H x z.1) (areaBase H z.1 b s))

theorem sum_le_card_mul {α : Type*} (S : Finset α) (g : α → ℝ) (B : ℝ)
    (hg : ∀ a ∈ S, g a ≤ B) : (∑ a ∈ S, g a) ≤ S.card * B := by
  calc
    _ ≤ ∑ _a ∈ S, B := Finset.sum_le_sum hg
    _ = _ := by simp

theorem pair_sum_le (u v : ℕ) (g : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hg : ∀ s ∈ ({u,v} : Finset ℕ), g s ≤ B) :
    (∑ s ∈ ({u,v} : Finset ℕ), g s) ≤ 2*B := by
  apply (sum_le_card_mul _ g B hg).trans
  apply mul_le_mul_of_nonneg_right _ hB
  exact_mod_cast (show ({u,v} : Finset ℕ).card ≤ 2 by
    exact (Finset.card_insert_le _ _).trans (by simp))

theorem rawArea_nonneg (H : ℕ) (x : Vertex) (f : List Vertex → Vertex → ℝ)
    (hf : ∀ P y, 0 ≤ f P y) (z : AreaSeed H × AreaSeed H) : 0 ≤ rawArea H x f z := by
  exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => hf _ _)))

theorem rawArea_bound (H : ℕ) (x : Vertex) (f : List Vertex → Vertex → ℝ)
    (hf : ∀ P y, f P y ≤ P.length) (z : AreaSeed H × AreaSeed H) :
    rawArea H x f z ≤ 8*(((H/64)/2+1:ℕ):ℝ) * H := by
  have hlen : (polygon H x z.2).length ≤ H := (polygon_length H x z.2).trans (by omega)
  have hlen' : ((polygon H x z.2).length:ℝ) ≤ H := by exact_mod_cast hlen
  calc
    _ ≤ ∑ _u ∈ Finset.range ((H/64)/2+1), ∑ _b : Fin 4, 2*(H:ℝ) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro b _
      exact pair_sum_le _ _ _ _ (Nat.cast_nonneg _) (fun s _ => (hf _ _).trans hlen')
    _ = _ := by simp; ring

theorem measurable_rawArea (H : ℕ) (x : Vertex) (f : List Vertex → Vertex → ℝ) :
    Measurable (rawArea H x f) := by
  letI : MeasurableSpace (List Vertex) := ⊤
  apply Finset.measurable_sum
  intro u _
  apply Finset.measurable_sum
  intro b _
  apply Finset.measurable_sum
  intro s _
  have hm : Measurable (fun z : AreaSeed H × AreaSeed H =>
      translate (areaRoot H x z.1) (areaBase H z.1 b s)) :=
    (measurable_of_countable (fun p : Vertex × Vertex => translate p.1 p.2)).comp
      (((measurable_areaRoot H x).comp measurable_fst).prodMk
        ((measurable_areaBase H b s).comp measurable_fst))
  exact (measurable_of_countable (fun p : List Vertex × Vertex => f p.1 p.2)).comp
    (((measurable_polygon H x).comp measurable_snd).prodMk hm)

theorem uniformFinite_probability {A : Type*} [MeasurableSpace A] [Fintype A] [Nonempty A] :
    IsProbabilityMeasure (uniformFinite : Measure A) := by
  constructor
  simp [uniformFinite, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_ne_zero]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

theorem areaLaw_probability (H : ℕ) : IsProbabilityMeasure (areaLaw H) := by
  letI : Nonempty (Fin (rootWidth H)) := ⟨⟨0, rootWidth_pos H⟩⟩
  letI := uniformFinite_probability (A := Fin 3 → Fin (rootWidth H))
  letI := noiseLaw_proved.1
  change IsProbabilityMeasure ((uniformFinite : Measure (Fin 3 → Fin (rootWidth H))).prod
    (Measure.pi fun _ : Fin 4 => noiseLaw))
  infer_instance

theorem integrable_rawArea (H : ℕ) (x : Vertex) (f : List Vertex → Vertex → ℝ)
    (hf0 : ∀ P y, 0 ≤ f P y) (hf1 : ∀ P y, f P y ≤ P.length) :
    Integrable (rawArea H x f) ((areaLaw H).prod (areaLaw H)) := by
  letI := areaLaw_probability H
  apply (integrable_const (8*(((H/64)/2+1:ℕ):ℝ)*H)).mono'
    (measurable_rawArea H x f).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (rawArea_nonneg H x f hf0 z)]
    exact rawArea_bound H x f hf1 z)

theorem root_sample_sum (H : ℕ) (x : Vertex) (η : Fin 4 → Noise) (b : Fin 4) (s : ℕ)
    (f : List Vertex → Vertex → ℝ) (A : ℝ) (P : List Vertex)
    (hf : ∀ a : Fin 3 → ℤ,
      (∑ r : Fin 3 → Fin (rootWidth H), f P (ofInt fun i => a i + (r i).val)) ≤ P.length * A) :
    (∑ r : Fin 3 → Fin (rootWidth H),
      f P (translate (areaRoot H x (r,η)) (areaBase H (r,η) b s))) ≤ P.length * A := by
  let r0 : Fin 3 → Fin (rootWidth H) := fun _ => ⟨0, rootWidth_pos H⟩
  let a : Fin 3 → ℤ := fun i => intCoord x i + ((H+2)/3:ℕ) + intCoord (areaBase H (r0,η) b s) i
  have he (r : Fin 3 → Fin (rootWidth H)) :
      translate (areaRoot H x (r,η)) (areaBase H (r,η) b s) =
        ofInt (fun i => a i + (r i).val) := by
    apply congrArg Cell.mk
    funext i
    have hb : areaBase H (r,η) b s = areaBase H (r0,η) b s := rfl
    simp only [Routes.translate, areaRoot, intCoord, ofInt, hb, a]
    exact add_right_comm _ _ _
  simp_rw [he]
  exact hf a

theorem rawArea_root_sum (H : ℕ) (x : Vertex) (η : Fin 4 → Noise) (ω : AreaSeed H)
    (f : List Vertex → Vertex → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf : ∀ P (a : Fin 3 → ℤ),
      (∑ r : Fin 3 → Fin (rootWidth H), f P (ofInt fun i => a i + (r i).val)) ≤ P.length * A) :
    (∑ r : Fin 3 → Fin (rootWidth H), rawArea H x f ((r,η),ω)) ≤
      8*(((H/64)/2+1:ℕ):ℝ)*H*A := by
  have hlen : ((polygon H x ω).length:ℝ) ≤ H := by
    exact_mod_cast (polygon_length H x ω).trans (show 28*(H/64) ≤ H by omega)
  unfold rawArea
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _u ∈ Finset.range ((H/64)/2+1), ∑ _b : Fin 4, 2*((H:ℝ)*A) := by
      apply Finset.sum_le_sum
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro b _
      rw [Finset.sum_comm]
      apply pair_sum_le _ _ _ _ (mul_nonneg (Nat.cast_nonneg _) hA)
      intro s _
      exact (root_sample_sum H x η b s f A _ (hf _)).trans
        (mul_le_mul_of_nonneg_right hlen hA)
    _ = _ := by simp; ring

theorem integral_uniformFinite {A : Type*} [MeasurableSpace A] [Fintype A]
    [MeasurableSingletonClass A] (f : A → ℝ) :
    (∫ a, f a ∂uniformFinite) = (Fintype.card A:ℝ)⁻¹ * ∑ a, f a := by
  simp [uniformFinite, integral_smul_measure, ENNReal.toReal_inv, integral_count]

theorem root_average_bound (H : ℕ) (hH : 2^14 ≤ H) (A : ℝ) (hA : 0 ≤ A) :
    ((rootWidth H:ℝ)^3)⁻¹ * (8*(((H/64)/2+1:ℕ):ℝ)*H*A) ≤ (2744*A)/(H:ℝ) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hm : 0 < (rootWidth H:ℝ) := by exact_mod_cast rootWidth_pos H
  have hN : (((H/64)/2+1:ℕ):ℝ) ≤ H := by exact_mod_cast (show (H/64)/2+1 ≤ H by omega)
  have hM : (H:ℝ) ≤ 7*rootWidth H := by exact_mod_cast rootWidth_lower H hH
  have hcube : (H:ℝ)^3 ≤ 343*(rootWidth H:ℝ)^3 := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg H) hM 3
    nlinarith
  rw [inv_mul_eq_div, div_le_div_iff₀ (pow_pos hm 3) hp]
  have hprod := mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ 8*(H:ℝ)^2*A)
  have hc := mul_le_mul_of_nonneg_right hcube (by positivity : 0 ≤ 8*A)
  nlinarith

theorem integral_rawArea_bound (H : ℕ) (hH : 2^14 ≤ H) (x : Vertex)
    (f : List Vertex → Vertex → ℝ) (A : ℝ) (hA : 0 ≤ A)
    (hf0 : ∀ P y, 0 ≤ f P y) (hf1 : ∀ P y, f P y ≤ P.length)
    (hf : ∀ P (a : Fin 3 → ℤ),
      (∑ r : Fin 3 → Fin (rootWidth H), f P (ofInt fun i => a i + (r i).val)) ≤ P.length * A) :
    (∫ z, rawArea H x f z ∂((areaLaw H).prod (areaLaw H))) ≤ (2744*A)/(H:ℝ) := by
  letI := areaLaw_probability H
  letI := noiseLaw_proved.1
  letI : Nonempty (Fin (rootWidth H)) := ⟨⟨0, rootWidth_pos H⟩⟩
  letI := uniformFinite_probability (A := Fin 3 → Fin (rootWidth H))
  have hi := integrable_rawArea H x f hf0 hf1
  rw [integral_prod_symm _ hi]
  refine le_trans (integral_mono_ae hi.integral_prod_right
    (integrable_const (2744*A/(H:ℝ))) ?_) (by simp)
  apply Filter.Eventually.of_forall
  intro ω
  change (∫ ξ : AreaSeed H, rawArea H x f (ξ,ω) ∂areaLaw H) ≤ 2744*A/(H:ℝ)
  have hisec : Integrable (fun ξ : AreaSeed H => rawArea H x f (ξ,ω)) (areaLaw H) := by
    apply (integrable_const (8*(((H/64)/2+1:ℕ):ℝ)*H)).mono'
      ((measurable_rawArea H x f).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ξ => by
      change ‖rawArea H x f (ξ,ω)‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (rawArea_nonneg H x f hf0 (ξ,ω))]
      exact rawArea_bound H x f hf1 (ξ,ω))
  rw [areaLaw, integral_prod_symm _ hisec]
  refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun η =>
    integral_nonneg (fun _ => rawArea_nonneg H x f hf0 _))
    (integrable_const (2744*A/(H:ℝ))) ?_) (by simp)
  apply Filter.Eventually.of_forall
  intro η
  change (∫ r : Fin 3 → Fin (rootWidth H), rawArea H x f ((r,η),ω) ∂uniformFinite) ≤ 2744*A/(H:ℝ)
  rw [integral_uniformFinite]
  have hc : Fintype.card (Fin 3 → Fin (rootWidth H)) = (rootWidth H)^3 := by simp
  rw [hc, Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_left (rawArea_root_sum H x η ω f A hA hf) (by positivity)).trans
    (root_average_bound H hH A hA)

end SFLean.Full.W.RTW067
