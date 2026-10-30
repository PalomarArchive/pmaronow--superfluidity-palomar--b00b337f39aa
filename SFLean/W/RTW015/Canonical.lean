module

public import SFLean.W.RTW015.Affine

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Classical BigOperators
open SFLean.Full.Routes

namespace SFLean.Full.W.RTW015

lemma revealed_le (u : ℕ) : revealed u ≤ (inferInstance : MeasurableSpace Noise) := by
  exact iSup_le fun q => iSup_le fun _ => (measurable_pi_apply q).comap_le

lemma revealed_update (u l b : ℕ) (hu : u ≤ b*2^l)
    (A : Set Noise) (hA : MeasurableSet[revealed u] A)
    (j : Fin 2) (ω : Noise) (x : unitInterval) :
    Function.update ω (j,l,b) x ∈ A ↔ ω ∈ A := by
  let J := {q : Fin 2 × ℕ × ℕ // q.2.2 * 2^q.2.1 < u}
  let r : Noise → J → unitInterval := fun z q => z q.1
  have hr : Measurable[MeasurableSpace.comap r inferInstance] r :=
    Measurable.of_comap_le le_rfl
  have hle : revealed u ≤ MeasurableSpace.comap r inferInstance := by
    refine iSup_le fun q => iSup_le fun hq => ?_
    exact ((measurable_pi_apply (⟨q,hq⟩ : J)).comp hr).comap_le
  obtain ⟨B, _, hB⟩ := hle A hA
  have he : r (Function.update ω (j,l,b) x) = r ω := by
    funext q
    have hne : q.1 ≠ (j,l,b) := by
      intro he
      have h := q.2
      rw [he] at h
      exact (not_lt_of_ge hu) h
    exact Function.update_of_ne hne x ω
  rw [← hB]
  change r (Function.update ω (j,l,b) x) ∈ B ↔ r ω ∈ B
  rw [he]

lemma pair_resample (l b : ℕ) (f : Noise → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f ω ∂noiseLaw) = ∫⁻ ω, ∫⁻ x : unitInterval, ∫⁻ t : unitInterval,
      f (Function.update (Function.update ω (0,l,b) x) (1,l,b) t) ∂volume ∂volume ∂noiseLaw := by
  have hm : Measurable (fun z : Noise × unitInterval => f (Function.update z.1 (1,l,b) z.2)) :=
    hf.comp measurable_update'
  exact (OAI.HardSphere.DyadicSkeleton.lintegral_resample (1,l,b) f hf).trans
    (OAI.HardSphere.DyadicSkeleton.lintegral_resample (0,l,b) _ hm.lintegral_prod_right)

lemma position_affine_update (l b n : ℕ) (hn : (b+1)*2^l ≤ n)
    (ω : Noise) (j : Fin 2) (x : unitInterval) :
    position (Function.update ω (j,l,b) x) j n =
      2 * OAI.HardSphere.DyadicSkeleton.freshScale l * (x : ℝ) +
      (position ω j n - 2 * OAI.HardSphere.DyadicSkeleton.freshScale l * (ω (j,l,b) : ℝ)) := by
  have h := OAI.HardSphere.DyadicSkeleton.position_update_future ω j l b n hn x
  change position (Function.update ω (j,l,b) x) j n - position ω j n =
    OAI.HardSphere.DyadicSkeleton.freshScale l * (2 * ((x : ℝ) - (ω (j,l,b) : ℝ))) at h
  linarith

lemma transverse_affine_update (l b n : ℕ) (hn : (b+1)*2^l ≤ n)
    (ω : Noise) (x t : unitInterval) :
    transverse n (Function.update (Function.update ω (0,l,b) x) (1,l,b) t) =
      ![2 * OAI.HardSphere.DyadicSkeleton.freshScale l * (x : ℝ) +
        (position ω 0 n - 2 * OAI.HardSphere.DyadicSkeleton.freshScale l * (ω (0,l,b) : ℝ)),
        2 * OAI.HardSphere.DyadicSkeleton.freshScale l * (t : ℝ) +
        (position ω 1 n - 2 * OAI.HardSphere.DyadicSkeleton.freshScale l * (ω (1,l,b) : ℝ))] := by
  funext j
  fin_cases j
  · change position (Function.update (Function.update ω (0,l,b) x) (1,l,b) t) 0 n = _
    have h := OAI.HardSphere.DyadicSkeleton.position_update_other
      (Function.update ω (0,l,b) x) 1 0 (by decide) l b n t
    change position (Function.update (Function.update ω (0,l,b) x) (1,l,b) t) 0 n =
      position (Function.update ω (0,l,b) x) 0 n at h
    rw [h, position_affine_update l b n hn]
    rfl
  · change position (Function.update (Function.update ω (0,l,b) x) (1,l,b) t) 1 n = _
    rw [position_affine_update l b n hn]
    have h := OAI.HardSphere.DyadicSkeleton.position_update_other ω 0 1 (by decide) l b n x
    change position (Function.update ω (0,l,b) x) 1 n = position ω 1 n at h
    rw [h, Function.update_of_ne (by simp : ((1 : Fin 2),l,b) ≠ (0,l,b))]
    rfl

lemma resampled_weighted (l b n : ℕ) (hn : (b+1)*2^l ≤ n)
    (H : Noise → ℝ≥0∞) (hH : Measurable H)
    (hinv : ∀ j : Fin 2, ∀ ω x, H (Function.update ω (j,l,b) x) = H ω)
    (f : (Fin 2 → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, H ω * f (transverse n ω) ∂noiseLaw) ≤
      ENNReal.ofReal (2 * OAI.HardSphere.DyadicSkeleton.freshScale l)⁻¹ ^ 2 *
        (∫⁻ ω, H ω ∂noiseLaw) * ∫⁻ z, f z ∂planeLaw := by
  have hZ : Measurable (transverse n) :=
    measurable_pi_iff.mpr fun j => OAI.HardSphere.DyadicSkeleton.measurable_position j n
  rw [pair_resample l b (fun ω => H ω * f (transverse n ω)) (hH.mul (hf.comp hZ))]
  simp_rw [hinv, transverse_affine_update l b n hn]
  calc
    _ ≤ ∫⁻ ω, H ω * (ENNReal.ofReal (2 * OAI.HardSphere.DyadicSkeleton.freshScale l)⁻¹ ^ 2 *
        ∫⁻ z, f z ∂planeLaw) ∂noiseLaw := by
      apply lintegral_mono
      intro ω
      let y : Fin 2 → ℝ := fun j => position ω j n -
        2 * OAI.HardSphere.DyadicSkeleton.freshScale l * (ω (j,l,b) : ℝ)
      let g : unitInterval → unitInterval → ℝ≥0∞ := fun x t =>
        f ![2 * OAI.HardSphere.DyadicSkeleton.freshScale l * (x : ℝ) + y 0,
          2 * OAI.HardSphere.DyadicSkeleton.freshScale l * (t : ℝ) + y 1]
      have hg : Measurable (Function.uncurry g) := hf.comp (by fun_prop)
      calc
        _ = ∫⁻ x : unitInterval, H ω *
            (∫⁻ t : unitInterval, g x t ∂(volume : Measure unitInterval))
              ∂(volume : Measure unitInterval) :=
          lintegral_congr fun x => lintegral_const_mul _
            (show Measurable (g x) from hf.comp (by fun_prop))
        _ = H ω * ∫⁻ x : unitInterval, ∫⁻ t : unitInterval, g x t
            ∂(volume : Measure unitInterval) ∂(volume : Measure unitInterval) :=
          lintegral_const_mul _ hg.lintegral_prod_right
        _ ≤ _ := mul_le_mul_right (affine_pair_lintegral _
          (mul_pos (by norm_num) (OAI.HardSphere.DyadicSkeleton.freshScale_pos l)) y f hf) (H ω)
    _ = _ := by rw [lintegral_mul_const _ hH]; ring

lemma resampled_event (u l b n : ℕ) (hu : u ≤ b*2^l) (hn : (b+1)*2^l ≤ n)
    (A : Set Noise) (hA : MeasurableSet[revealed u] A)
    (E : Set (Fin 2 → ℝ)) (hE : MeasurableSet E) :
    noiseLaw (A ∩ transverse n ⁻¹' E) ≤
      ENNReal.ofReal (2 * OAI.HardSphere.DyadicSkeleton.freshScale l)⁻¹ ^ 2 *
        noiseLaw A * planeLaw E := by
  let H : Noise → ℝ≥0∞ := A.indicator (fun _ => 1)
  let f : (Fin 2 → ℝ) → ℝ≥0∞ := E.indicator (fun _ => 1)
  have hHm : Measurable H := measurable_const.indicator (revealed_le u A hA)
  have hfm : Measurable f := measurable_const.indicator hE
  have hinv : ∀ j : Fin 2, ∀ ω x, H (Function.update ω (j,l,b) x) = H ω := by
    intro j ω x
    simp only [H, Set.indicator_apply, revealed_update u l b hu A hA]
  have hZ : Measurable (transverse n) :=
    measurable_pi_iff.mpr fun j => OAI.HardSphere.DyadicSkeleton.measurable_position j n
  have he : (∫⁻ ω, H ω * f (transverse n ω) ∂noiseLaw) =
      noiseLaw (A ∩ transverse n ⁻¹' E) := by
    have hp : (fun ω => H ω * f (transverse n ω)) =
        (A ∩ transverse n ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      simp only [H, f, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage]
      split_ifs <;> simp_all
    rw [hp, lintegral_indicator_const ((revealed_le u A hA).inter (hE.preimage hZ)), one_mul]
  have h := resampled_weighted l b n hn H hHm hinv f hfm
  rw [he] at h
  simpa only [H, f, lintegral_indicator_const (revealed_le u A hA),
    lintegral_indicator_const hE, one_mul] using h

lemma fresh_coefficient_bound (k l : ℕ) (hk : 1 ≤ k) (hl : k ≤ 4*2^l) :
    (2 * OAI.HardSphere.DyadicSkeleton.freshScale l)⁻¹ ^ 2 ≤
      cdensity^2 * (k : ℝ)^(-(3 : ℝ)/2) := by
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  have hc : 0 < cvel := OAI.HardSphere.DyadicSkeleton.cvel_pos
  have hd : 0 < (2 : ℝ)^l := by positivity
  have hpow : (k : ℝ)^((3 : ℝ)/2) ≤
      (4 : ℝ)^((3 : ℝ)/2) * ((2 : ℝ)^l)^((3 : ℝ)/2) := by
    calc
      _ ≤ (4*(2 : ℝ)^l)^((3 : ℝ)/2) :=
        Real.rpow_le_rpow hk0.le (by exact_mod_cast hl) (by norm_num)
      _ = _ := Real.mul_rpow (by norm_num) hd.le
  rw [show -(3 : ℝ)/2 = -((3 : ℝ)/2) by ring, Real.rpow_neg hk0.le]
  rw [inv_pow, mul_pow, OAI.HardSphere.DyadicSkeleton.freshScale_sq]
  change (2^2 * (cvel^2 * ((2 : ℝ)^l)^((3 : ℝ)/2)))⁻¹ ≤ _
  unfold cdensity
  rw [div_pow]
  have he : ((4 : ℝ)^((3 : ℝ)/4))^2 = (4 : ℝ)^((3 : ℝ)/2) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    norm_num
  rw [he, show (2*cvel)^2 = 2^2*cvel^2 by ring]
  simp only [inv_eq_one_div]
  rw [div_mul_div_comm, mul_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

theorem canonical_domination : DyadicDensityStatement := by
  intro u k hk A hA E hE
  obtain ⟨l,b,hu,hn,hkl⟩ :=
    OAI.HardSphere.DyadicSkeleton.exists_fresh_block u k (by omega)
  have hc := ENNReal.ofReal_le_ofReal (fresh_coefficient_bound k l hk hkl)
  rw [ENNReal.ofReal_pow (inv_nonneg.mpr
    (mul_nonneg (by norm_num) (OAI.HardSphere.DyadicSkeleton.freshScale_pos l).le))] at hc
  exact (resampled_event u l b (u+k) hu hn A hA E hE).trans
    (mul_le_mul_left (mul_le_mul_left hc (noiseLaw A)) (planeLaw E))

end SFLean.Full.W.RTW015
