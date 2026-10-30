module

public import SFLean.W.LNX034.Canonical
public import SFLean.W.LNX034.RawOrdinary
public import SFLean.W.SLW032.Normalizer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX034
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem rest_add (p : Parameters) (ht : (delta p).val < p.temperature.val⁻¹) :
    SFLean.Full.Defs.Paths.addDuration (delta p) (rest p) = beta p.temperature := by
  apply Subtype.ext
  have hh : 0 < p.temperature.val⁻¹-2*p.t.val := by
    exact sub_pos.mpr ht
  simp [SFLean.Full.Defs.Paths.addDuration, rest, hh, delta, beta]

theorem prefixPath_eq_slicePath (p : Parameters)
    (ht : (delta p).val < p.temperature.val⁻¹) :
    prefixPath p.N (delta p) (rest p) = slicePath (beta p.temperature) (delta p) := by
  have hr := congrArg Subtype.val (rest_add p ht)
  change (delta p).val + (rest p).val = p.temperature.val⁻¹ at hr
  funext x
  apply ContinuousMap.ext
  intro u
  funext i
  change x (SFLean.Full.Defs.Paths.prefixTime (delta p) (rest p) u) i =
    x (sliceTime (beta p.temperature) (delta p) u) i
  apply congrArg (fun a : Time => x a i)
  apply Subtype.ext
  have hratio0 : 0 ≤ (delta p).val / p.temperature.val⁻¹ :=
    div_nonneg (delta p).property.le (inv_pos.mpr p.temperature.property).le
  have hnonneg : 0 ≤ (delta p).val / p.temperature.val⁻¹ * u.val := by
    exact mul_nonneg hratio0 u.property.1
  have hbound : (delta p).val / p.temperature.val⁻¹ * u.val ≤ 1 := by
    have hratio : (delta p).val / p.temperature.val⁻¹ ≤ 1 :=
      (div_le_one (inv_pos.mpr p.temperature.property)).mpr ht.le
    exact (mul_le_of_le_one_right hratio0 u.property.2).trans hratio
  simp only [SFLean.Full.Defs.Paths.prefixTime, hr, sliceTime, beta, clampTime]
  rw [max_eq_right hnonneg, min_eq_right hbound]

theorem ordinarySlab_path (p : Parameters) (hΩ : IsOpen p.Ω)
    (ht : (delta p).val < p.temperature.val⁻¹) :
    (ordinarySlab p).map (fun s => s.2.2) =
      NCRI.slabLaw p.Ω p.N (side p) (r p) p.temperature (delta p) := by
  have hp : Measurable (fun s : SlabSample p => s.2.2) := measurable_snd.comp measurable_snd
  have hx : Measurable (fun x : Sample p.N => prefixPath p.N (delta p) (rest p) x.2) :=
    (prefixPath_continuous p.N (delta p) (rest p)).measurable.comp measurable_snd
  have hraw := rawContainer_prefix p hΩ (delta p) (rest p)
  rw [rest_add p ht, prefixPath_eq_slicePath p ht] at hraw
  rw [ordinarySlab, Measure.map_smul _ hp.aemeasurable, rawSlab_path p hΩ, smul_smul]
  have hc : ((p.N.factorial : ℝ≥0∞)*mass p.Ω p.N (side p) (r p) p.temperature)⁻¹ *
      (p.N.factorial : ℝ≥0∞) = (mass p.Ω p.N (side p) (r p) p.temperature)⁻¹ := by
    rw [ENNReal.mul_inv
      (Or.inl (by exact_mod_cast Nat.factorial_ne_zero p.N)) (Or.inl (by simp))]
    calc
      _ = ((p.N.factorial : ℝ≥0∞)⁻¹*(p.N.factorial : ℝ≥0∞)) *
          (mass p.Ω p.N (side p) (r p) p.temperature)⁻¹ := by ac_rfl
      _ = _ := by
        rw [ENNReal.inv_mul_cancel
          (by exact_mod_cast Nat.factorial_ne_zero p.N) (by simp), one_mul]
  rw [hc, ← hraw]
  unfold NCRI.slabLaw NCRI.law SFLean.Full.Defs.Paths.containerBose
  rw [Measure.map_smul _ (by
    simpa only [prefixPath_eq_slicePath p ht] using hx.aemeasurable)]
  rfl

theorem container_standing (p : Parameters) (hs : standing p)
    (hne : (configuration p.Ω p.N (side p) (r p)).Nonempty) :
    SFLean.Full.Slabs.ContainerStanding p.N (side p) (r p) p.Ω := by
  rcases hs with ⟨hΩ, hsp, hN, _, hD, hα, _⟩
  refine ⟨hN, div_pos ?_ (by linarith), hΩ.1, hΩ.2.1, hΩ.2.2, hne⟩
  have ha := hsp.1.1
  linarith [hα.1]

theorem canonical_probability (p : Parameters) (hs : standing p)
    (hne : (configuration p.Ω p.N (side p) (r p)).Nonempty) :
    IsProbabilityMeasure (NCRI.law p.Ω p.N (side p) (r p) p.temperature) :=
  (SFLean.Full.W.SLW032.NormalizerStatement_holds.2 p.N (side p) (r p) p.Ω 0
    (container_standing p hs hne) (beta p.temperature)).2.2

theorem ordinarySlab_probability (p : Parameters) (hs : standing p)
    (hne : (configuration p.Ω p.N (side p) (r p)).Nonempty) :
    IsProbabilityMeasure (ordinarySlab p) := by
  have ht := hs.2.2.2.2.2.2.2.1
  have heq := ordinarySlab_path p hs.1.1 ht
  letI := canonical_probability p hs hne
  have hm : Measurable (fun x : Sample p.N => slicePath (beta p.temperature) (delta p) x.2) := by
    simpa only [prefixPath_eq_slicePath p ht, Function.comp_def] using
      (prefixPath_continuous p.N (delta p) (rest p)).measurable.comp measurable_snd
  letI : IsProbabilityMeasure
      (NCRI.slabLaw p.Ω p.N (side p) (r p) p.temperature (delta p)) := by
    unfold NCRI.slabLaw
    infer_instance
  haveI : IsProbabilityMeasure ((ordinarySlab p).map (fun s => s.2.2)) := by
    rw [heq]
    infer_instance
  exact Measure.isProbabilityMeasure_of_map
    (by fun_prop : Measurable (fun s : SlabSample p => s.2.2)).aemeasurable

end SFLean.Full.W.LNX034
