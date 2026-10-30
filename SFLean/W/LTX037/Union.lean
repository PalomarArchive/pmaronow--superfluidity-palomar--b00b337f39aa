module

public import SFLean.W.LTX037.Normalization
public import SFLean.W.SLW033.BridgeFacts

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators
open SFLean.Full.Defs.Paths SFLean.Full.Torus

namespace SFLean.Full.W.LTX037

theorem rowKernel_finite (p : SlabParams) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (rowKernel p E i j) := by
  let : IsFiniteMeasure (torusBridge 1 (side p) (slabDuration p)
      (fun _ => representative p.N (side p) E.1.1 i)
      (fun _ => representative p.N (side p) E.1.2 j)) :=
    ⟨(SFLean.Full.W.SLW033.torusBridge_mass_ne_top 1 (side p) (slabDuration p) _ _).lt_top⟩
  let : IsFiniteMeasure (singleBridge p E i j) := by
    unfold singleBridge
    infer_instance
  unfold rowKernel
  infer_instance

theorem finite_check_product {X I : Type*} [MeasurableSpace X] [DecidableEq I]
    (μ : Measure X) [IsFiniteMeasure μ] (F : Finset I) (A : I → Set X)
    (hA : ∀ i ∈ F, MeasurableSet (A i)) (ε : ℝ) (hε : 0 ≤ ε)
    (hbound : ∀ i ∈ F, μ (A i)ᶜ ≤ ENNReal.ofReal ε * μ univ) :
    ENNReal.ofReal (1 - F.card * ε) * μ univ ≤
      ∫⁻ x, ∏ i ∈ F, (A i).indicator 1 x ∂μ := by
  let B : Set X := ⋃ i ∈ F, (A i)ᶜ
  have hB : MeasurableSet B :=
    MeasurableSet.biUnion (Finset.countable_toSet _) (fun i hi => (hA i hi).compl)
  have hbad : μ B ≤ ENNReal.ofReal (F.card * ε) * μ univ := by
    calc
      μ B ≤ ∑ i ∈ F, μ (A i)ᶜ := measure_biUnion_finset_le F _
      _ ≤ ∑ _i ∈ F, ENNReal.ofReal ε * μ univ := Finset.sum_le_sum hbound
      _ = ENNReal.ofReal (F.card * ε) * μ univ := by
        simp only [Finset.sum_const, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg F.card), ENNReal.ofReal_natCast, mul_assoc]
  have hprod : (fun x => ∏ i ∈ F, (A i).indicator (1 : X → ℝ≥0∞) x) =
      Bᶜ.indicator 1 := by
    funext x
    by_cases hx : x ∈ B
    · have hb : ∃ i ∈ F, x ∉ A i := by
        simpa only [B, mem_iUnion, mem_compl_iff, exists_prop] using hx
      obtain ⟨i, hi, hxi⟩ := hb
      rw [indicator_of_notMem (show x ∉ Bᶜ from fun hc => hc hx)]
      exact Finset.prod_eq_zero hi (indicator_of_notMem hxi _)
    · have hx' : x ∈ Bᶜ := hx
      rw [indicator_of_mem hx']
      apply Finset.prod_eq_one
      intro i hi
      apply indicator_of_mem
      by_contra hxi
      exact hx (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hxi⟩⟩)
  rw [hprod, lintegral_indicator hB.compl]
  simp only [Pi.one_apply]
  rw [lintegral_one, Measure.restrict_apply_univ,
    measure_compl hB (measure_ne_top μ B)]
  calc
    ENNReal.ofReal (1 - F.card * ε) * μ univ =
        μ univ - ENNReal.ofReal (F.card * ε) * μ univ := by
      rw [ENNReal.ofReal_sub _ (mul_nonneg (Nat.cast_nonneg F.card) hε), ENNReal.ofReal_one,
        ENNReal.sub_mul (fun _ _ => measure_ne_top μ univ), one_mul]
    _ ≤ μ univ - μ B := tsub_le_tsub_left hbad _

attribute [local irreducible] rowKernel singleBridge

theorem InsertionUnionStatement_holds : InsertionUnionStatement := by
  classical
  intro _ hrows p hp Ct hCt hOne E hE hsep σ hσ i hi hmass F hF ω hω
  let J := F.filter (fun k => cellDist p (anchor p E i) (anchor p E k) ≤ 123)
  have hJsub : J ⊆ (rows p E).filter
      (fun k => cellDist p (anchor p E i) (anchor p E k) ≤ 123) := by
    intro k hk
    obtain ⟨hkF, hnear⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hF hkF)).1, hnear⟩
  have hcard := (Finset.card_le_card hJsub).trans (hrows p hp E hE i hi)
  have hμ : IsFiniteMeasure (rowKernel p E i (σ i)) := rowKernel_finite p E i (σ i)
  let A : Row p → Set (RowPath p) := fun k => {η | pass p E i k η (ω k)}
  have hA (k : Row p) : MeasurableSet (A k) := by
    have hb : MeasurableSet (A k)ᶜ := fail_event_borel p E i k (ω k)
    exact hb.of_compl
  have hDp : 0 < D p := lt_trans (by norm_num) hp.2.2.2.1
  have hpower : 0 ≤ D p^(-1/4 : ℝ) := Real.rpow_nonneg hDp.le _
  have hε : 0 ≤ Ct*D p^(-1/4 : ℝ) := mul_nonneg hCt hpower
  have hbound (k : Row p) (hk : k ∈ J) :
      rowKernel p E i (σ i) (A k)ᶜ ≤
        ENNReal.ofReal (Ct*D p^(-1/4 : ℝ))*rowKernel p E i (σ i) univ := by
    change rowKernel p E i (σ i) {η | ¬ pass p E i k η (ω k)} ≤ _
    have hkF := (Finset.mem_filter.mp hk).1
    have hkrow := (Finset.mem_sdiff.mp (hF hkF)).1
    have hkne : k ≠ i := by simpa using (Finset.mem_sdiff.mp (hF hkF)).2
    have hslots : σ k ≠ σ i := fun h => hkne (hσ.injOn hkrow hi h)
    exact hOne E hE hsep i hi (σ i) (hσ.mapsTo hi) hmass
      k hkrow hkne (σ k) (hσ.mapsTo hkrow) hslots (ω k) (hω k hkF)
  have hprod (η : RowPath p) : (∏ k ∈ J, (A k).indicator (1 : RowPath p → ℝ≥0∞) η) =
      ∏ k ∈ F, (A k).indicator (1 : RowPath p → ℝ≥0∞) η := by
    apply Finset.prod_subset (Finset.filter_subset _ _)
    intro k hkF hkJ
    have hfar : ¬ cellDist p (anchor p E i) (anchor p E k) ≤ 123 :=
      fun h => hkJ (Finset.mem_filter.mpr ⟨hkF, h⟩)
    exact indicator_of_mem (show η ∈ A k from fun h => (hfar h).elim) _
  have hcoef : 1-247^3*p.m*p.M*Ct*D p^(-1/4 : ℝ) ≤
      1-J.card*(Ct*D p^(-1/4 : ℝ)) := by
    have hcardR : (J.card : ℝ) ≤ (247^3*p.m*p.M : ℕ) := by exact_mod_cast hcard
    norm_num only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcardR
    nlinarith [mul_le_mul_of_nonneg_right hcardR hε]
  calc
    ENNReal.ofReal (1-247^3*p.m*p.M*Ct*D p^(-1/4 : ℝ))*
        rowKernel p E i (σ i) univ ≤
        ENNReal.ofReal (1-J.card*(Ct*D p^(-1/4 : ℝ)))*
          rowKernel p E i (σ i) univ :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hcoef) le_rfl
    _ ≤ ∫⁻ η, ∏ k ∈ J, (A k).indicator 1 η ∂rowKernel p E i (σ i) :=
      finite_check_product (rowKernel p E i (σ i)) J A (fun k _ => hA k) _ hε hbound
    _ = ∫⁻ η, ∏ k ∈ F, (A k).indicator 1 η ∂rowKernel p E i (σ i) :=
      lintegral_congr hprod

end SFLean.Full.W.LTX037
