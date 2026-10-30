module

public import OAI.Analysis.HardSphere.Allocation.GroupJoint
public import Mathlib.MeasureTheory.Measure.GiryMonad

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LTX063

theorem finite_group_union_bound {Z V G : Type*} [MeasurableSpace Z]
    [DecidableEq V] [DecidableEq G] (κ : Measure Z) (T : Finset V)
    (groups : Finset G) (hg : groups.Nonempty) (bad : G → V → Z → Prop) (q : ℝ≥0∞)
    (hcond : ∀ g : V → G, (∀ v ∈ T, g v ∈ groups) →
      κ {z | ∀ v ∈ T, bad (g v) v z} ≤ q ^ T.card) :
    κ {z | ∀ v ∈ T, ∃ a ∈ groups, bad a v z} ≤
      ((groups.card : ℝ≥0∞) * q) ^ T.card := by
  classical
  let d : G := hg.choose
  let extend (f : T → groups) (v : V) : G :=
    if h : v ∈ T then (f ⟨v, h⟩).val else d
  have hsub : {z | ∀ v ∈ T, ∃ a ∈ groups, bad a v z} ⊆
      ⋃ f : T → groups, {z | ∀ v ∈ T, bad (extend f v) v z} := by
    intro z hz
    have hchoice : ∀ v : T, ∃ a : groups, bad a.val v.val z := by
      intro v
      obtain ⟨a, ha, hb⟩ := hz v.val v.property
      exact ⟨⟨a, ha⟩, hb⟩
    choose f hf using hchoice
    refine mem_iUnion.mpr ⟨f, ?_⟩
    intro v hv
    simpa only [extend, dif_pos hv] using hf ⟨v, hv⟩
  calc
    _ ≤ κ (⋃ f : T → groups, {z | ∀ v ∈ T, bad (extend f v) v z}) :=
      measure_mono hsub
    _ ≤ ∑ f : T → groups, κ {z | ∀ v ∈ T, bad (extend f v) v z} :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _f : T → groups, q ^ T.card := by
      apply Finset.sum_le_sum
      intro f _
      apply hcond (extend f)
      intro v hv
      simpa only [extend, dif_pos hv] using (f ⟨v, hv⟩).property
    _ = ((groups.card : ℝ≥0∞) * q) ^ T.card := by
      simp [Fintype.card_fun, mul_pow, nsmul_eq_mul]

theorem bind_correlated_bound {W Z V G : Type*} [MeasurableSpace W]
    [MeasurableSpace Z] [DecidableEq V] [DecidableEq G]
    (μ : Measure W) (κ : W → Measure Z)
    (hκ : AEMeasurable (fun w => (κ w).map (fun z => (w, z))) μ)
    (cert : V → W → Prop) (valid : W → Prop) (bad : G → V → W × Z → Prop)
    (groups : Finset G) (hg : groups.Nonempty) (b q : ℝ≥0∞)
    (hjoint : ∀ S : Finset V, μ {w | ∀ v ∈ S, ¬cert v w} ≤ b ^ S.card)
    (hcond : ∀ w, valid w → ∀ T : Finset V, (∀ v ∈ T, cert v w) →
      ∀ g : V → G, (∀ v ∈ T, g v ∈ groups) →
        κ w {z | ∀ v ∈ T, bad (g v) v (w, z)} ≤ q ^ T.card)
    (A : Finset V) (E : Set (W × Z)) (hE : MeasurableSet E)
    (hdom : ∀ wz ∈ E, valid wz.1 ∧
      ∀ v ∈ A, ¬cert v wz.1 ∨ ∃ a ∈ groups, bad a v wz) :
    (μ.bind (fun w => (κ w).map (fun z => (w, z)))) E ≤
      (b + (groups.card : ℝ≥0∞) * q) ^ A.card := by
  classical
  let C (S : Finset V) : Set W := {w | ∀ v ∈ S, ¬cert v w}
  let D (S : Finset V) : Set W := toMeasurable μ (C S)
  let r : ℝ≥0∞ := (groups.card : ℝ≥0∞) * q
  have hpoint (w : W) : (κ w).map (fun z => (w, z)) E ≤
      ∑ S ∈ A.powerset, (D S).indicator (fun _ => r ^ (A \ S).card) w := by
    let F := A.filter (fun v => ¬cert v w)
    have hF : F ∈ A.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
    have hfail : w ∈ D F := by
      apply subset_toMeasurable μ (C F)
      exact fun v hv => (Finset.mem_filter.mp hv).2
    have hcert : ∀ v ∈ A \ F, cert v w := by
      intro v hv
      obtain ⟨hvA, hvF⟩ := Finset.mem_sdiff.mp hv
      by_contra hn
      exact hvF (Finset.mem_filter.mpr ⟨hvA, hn⟩)
    have hbound : (κ w).map (fun z => (w, z)) E ≤ r ^ (A \ F).card := by
      rw [Measure.map_apply measurable_prodMk_left hE]
      by_cases hv : valid w
      · apply (measure_mono (show (fun z => (w, z)) ⁻¹' E ⊆
          {z | ∀ v ∈ A \ F, ∃ a ∈ groups, bad a v (w, z)} from ?_)).trans
          (finite_group_union_bound (κ w) (A \ F) groups hg
            (fun a v z => bad a v (w, z)) q (hcond w hv (A \ F) hcert))
        intro z hz v hv
        exact ((hdom (w, z) hz).2 v (Finset.mem_sdiff.mp hv).1).resolve_left
          (not_not.mpr (hcert v hv))
      · have he : (fun z => (w, z)) ⁻¹' E = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro z hz
          exact hv (hdom (w, z) hz).1
        rw [he, measure_empty]
        exact bot_le
    calc
      _ ≤ r ^ (A \ F).card := hbound
      _ = (D F).indicator (fun _ => r ^ (A \ F).card) w := by
        rw [Set.indicator_of_mem hfail]
      _ ≤ ∑ S ∈ A.powerset, (D S).indicator (fun _ => r ^ (A \ S).card) w :=
        Finset.single_le_sum
          (f := fun S => (D S).indicator (fun _ => r ^ (A \ S).card) w)
          (fun _ _ => bot_le) hF
  rw [Measure.bind_apply hE hκ]
  calc
    _ ≤ ∫⁻ w, ∑ S ∈ A.powerset,
        (D S).indicator (fun _ => r ^ (A \ S).card) w ∂μ := lintegral_mono hpoint
    _ = ∑ S ∈ A.powerset, ∫⁻ w,
        (D S).indicator (fun _ => r ^ (A \ S).card) w ∂μ := by
      apply lintegral_finsetSum
      intro S _
      exact measurable_const.indicator (measurableSet_toMeasurable μ (C S))
    _ ≤ ∑ S ∈ A.powerset, b ^ S.card * r ^ (A \ S).card := by
      apply Finset.sum_le_sum
      intro S _
      calc
        _ ≤ r ^ (A \ S).card * μ (D S) := lintegral_indicator_const_le _ _
        _ = r ^ (A \ S).card * μ (C S) := by rw [measure_toMeasurable]
        _ ≤ r ^ (A \ S).card * b ^ S.card := mul_le_mul_right (hjoint S) _
        _ = _ := mul_comm _ _
    _ = (b + r) ^ A.card := by
      calc
        _ = ∑ S ∈ A.powerset, b ^ S.card * r ^ (A.card - S.card) := by
          apply Finset.sum_congr rfl
          intro S hS
          rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hS)]
        _ = _ := Finset.sum_pow_mul_eq_add_pow b r A

theorem bind_correlated_bound_ae {W Z V G : Type*} [MeasurableSpace W]
    [MeasurableSpace Z] [DecidableEq V] [DecidableEq G]
    (μ : Measure W) (κ : W → Measure Z)
    (hκ : AEMeasurable (fun w => (κ w).map (fun z => (w, z))) μ)
    (cert : V → W → Prop) (valid : W → Prop) (selected : W × Z → Prop)
    (bad : G → V → W × Z → Prop) (groups : Finset G) (hg : groups.Nonempty)
    (b q : ℝ≥0∞)
    (hjoint : ∀ S : Finset V, μ {w | ∀ v ∈ S, ¬cert v w} ≤ b ^ S.card)
    (hcond : ∀ w, valid w → ∀ T : Finset V, (∀ v ∈ T, cert v w) →
      ∀ g : V → G, (∀ v ∈ T, g v ∈ groups) →
        κ w {z | ∀ v ∈ T, bad (g v) v (w, z)} ≤ q ^ T.card)
    (hselected : ∀ᵐ wz ∂μ.bind (fun w => (κ w).map (fun z => (w, z))), selected wz)
    (A : Finset V) (B : Set (W × Z)) (hB : MeasurableSet B)
    (hdom : ∀ wz ∈ B, selected wz → valid wz.1 ∧
      ∀ v ∈ A, ¬cert v wz.1 ∨ ∃ a ∈ groups, bad a v wz) :
    (μ.bind (fun w => (κ w).map (fun z => (w, z)))) B ≤
      (b + (groups.card : ℝ≥0∞) * q) ^ A.card := by
  classical
  let ν := μ.bind (fun w => (κ w).map (fun z => (w, z)))
  let N := toMeasurable ν {wz | ¬selected wz}
  have hN : ν N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp hselected
  have hstay : ∀ᵐ wz ∂ν, wz ∉ N := by
    simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hN
  apply (measure_mono_ae (s := B) (t := B \ N) (by
    filter_upwards [hstay] with wz hwz
    exact fun hb => ⟨hb, hwz⟩)).trans
  apply bind_correlated_bound μ κ hκ cert valid bad groups hg b q hjoint hcond A
    (B \ N) (hB.diff (measurableSet_toMeasurable _ _))
  intro wz hwz
  apply hdom wz hwz.1
  by_contra hn
  exact hwz.2 (subset_toMeasurable ν {wz | ¬selected wz} hn)

end SFLean.Full.W.LTX063
