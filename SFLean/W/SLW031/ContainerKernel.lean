module

public import SFLean.W.SLW031.Torus
public import SFLean.W.PATH005.Normalizer

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW031
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge normalizedEuclideanBridge

theorem containerAllowed_permute (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (π : Equiv.Perm (Fin N)) (X : Start N) :
    (fun i => X (π i)) ∈ containerAllowed N L a Ω ↔ X ∈ containerAllowed N L a Ω := by
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · intro i
      simpa only [π.apply_symm_apply] using h₁ (π.symm i)
    · intro i j hij
      simpa only [π.apply_symm_apply] using
        h₂ (π.symm i) (π.symm j) (π.symm.injective.ne hij)
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i => h₁ (π i), fun i j hij => h₂ (π i) (π j) (π.injective.ne hij)⟩

theorem container_bridge_permute (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s : Duration) (π : Equiv.Perm (Fin N)) (X Y : Start N) :
    euclideanBridge N s (fun i => X (π i)) (fun i => Y (π i)) (containerSurvives N L a Ω) =
      euclideanBridge N s X Y (containerSurvives N L a Ω) := by
  have hs := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  have hm := SFLean.Full.W.PATH011.continuous_affinePaths
    N s (fun i => X (π i)) (fun i => Y (π i))
  have hB := hs.preimage hm.measurable
  rw [euclideanBridge, euclideanBridge, Measure.smul_apply, Measure.smul_apply,
    SFLean.Full.W.PATH011.endpointWeight_permute,
    SFLean.Full.W.PATH011.normalized_bridge_coordinates,
    SFLean.Full.W.PATH011.normalized_bridge_coordinates,
    Measure.map_apply hm.measurable hs,
    Measure.map_apply (SFLean.Full.W.PATH011.continuous_affinePaths N s X Y).measurable hs]
  congr 1
  rw [← (SFLean.Full.W.PATH011.permuteCoordinates_preserving N π).measure_preimage
    hB.nullMeasurableSet]
  congr 1
  ext b
  change (∀ t, (fun i => SFLean.Full.W.PATH011.affinePaths N s X Y b t (π i)) ∈
    containerAllowed N L a Ω) ↔ (∀ t, SFLean.Full.W.PATH011.affinePaths N s X Y b t ∈
      containerAllowed N L a Ω)
  simp_rw [containerAllowed_permute]

theorem container_permute_first (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s : Duration) (π : Equiv.Perm (Fin N)) (X Y : Start N) :
    euclideanBridge N s X (fun i => Y (π i)) (containerSurvives N L a Ω) =
      euclideanBridge N s (fun i => X (π.symm i)) Y (containerSurvives N L a Ω) := by
  simpa only [π.symm_apply_apply] using
    container_bridge_permute N L a Ω hΩ s π (fun i => X (π.symm i)) Y

theorem split_allTimes_iff (N : ℕ) (D : Set (Start N)) (s t : Duration) (x : ContainerPath N) :
    (∀ u, x u ∈ D) ↔
      (∀ u, (splitEuclidean N s t x).2.1 u ∈ D) ∧
        (∀ u, (splitEuclidean N s t x).2.2 u ∈ D) := by
  change (∀ u : Time, x u ∈ D) ↔
    (∀ u : Time, x (prefixTime s t u) ∈ D) ∧ (∀ u : Time, x (suffixTime s t u) ∈ D)
  constructor
  · intro h
    exact ⟨fun u => h _, fun u => h _⟩
  · rintro ⟨h₁, h₂⟩ u
    have hs := s.property
    have ht := t.property
    have hsum := add_pos hs ht
    by_cases hu : u.val ≤ s.val / (s.val + t.val)
    · let v : Time := ⟨(s.val + t.val) * u.val / s.val,
        div_nonneg (mul_nonneg hsum.le u.property.1) hs.le,
        (div_le_one hs).2 (by nlinarith [(le_div_iff₀ hsum).1 hu])⟩
      have he : prefixTime s t v = u := by
        apply Subtype.ext
        change s.val / (s.val + t.val) * ((s.val + t.val) * u.val / s.val) = u.val
        field_simp
      simpa only [he] using h₁ v
    · let v : Time := ⟨((s.val + t.val) * u.val - s.val) / t.val,
        div_nonneg (by nlinarith [(div_lt_iff₀ hsum).1 (lt_of_not_ge hu)]) ht.le,
        (div_le_one ht).2 (by nlinarith [u.property.2])⟩
      have he : suffixTime s t v = u := by
        apply Subtype.ext
        change (s.val + t.val * (((s.val + t.val) * u.val - s.val) / t.val)) /
          (s.val + t.val) = u.val
        field_simp
        <;> ring
      simpa only [he] using h₂ v

theorem container_zero_right (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (s : Duration) (X Y : Start N) (hY : Y ∉ containerAllowed N L a Ω) :
    euclideanBridge N s X Y (containerSurvives N L a Ω) = 0 := by
  have he := (OAIBridge.euclidean_endpoint N s X Y).2
  have hz : normalizedEuclideanBridge N s X Y {x | x oneTime ≠ Y} = 0 :=
    ae_iff.1 (he.mono (fun x hx => hx.2))
  have hsub : containerSurvives N L a Ω ⊆ {x | x oneTime ≠ Y} := by
    intro x hx hxy
    apply hY
    simpa only [hxy] using hx oneTime
  have hzero := measure_mono_null hsub hz
  simp only [euclideanBridge, Measure.smul_apply, hzero, smul_zero]

theorem container_killed_split_full (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s t : Duration) (X Z : Start N) :
    euclideanBridge N (addDuration s t) X Z (containerSurvives N L a Ω) =
      ∫⁻ Y, euclideanBridge N s X Y (containerSurvives N L a Ω) *
        euclideanBridge N t Y Z (containerSurvives N L a Ω) ∂configurationLebesgue N := by
  let B := containerSurvives N L a Ω
  have hB : MeasurableSet B :=
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  let E : Set (Start N × (ContainerPath N × ContainerPath N)) := univ ×ˢ (B ×ˢ B)
  have hE : MeasurableSet E := MeasurableSet.univ.prod (hB.prod hB)
  have hpre : splitEuclidean N s t ⁻¹' E = B := by
    ext x
    simpa only [E, B, mem_preimage, mem_prod, mem_univ, true_and, containerSurvives,
      Set.mem_ofPred_eq] using
      (split_allTimes_iff N (containerAllowed N L a Ω) s t x).symm
  have hleft : Measurable (fun Y => euclideanBridge N s X Y) :=
    (SFLean.Full.W.PATH024.measurable_euclideanBridge N s).of_uncurry_left
  have hright : Measurable (fun Y => euclideanBridge N t Y Z) :=
    (SFLean.Full.W.PATH024.measurable_euclideanBridge N t).of_uncurry_right
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge N s X Y) :=
    fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N s X Y
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge N t Y Z) :=
    fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N t Y Z
  have hprod := SFLean.Full.W.PATH012.measurable_family_prod hleft hright
    (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N s X Y)
    (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N t Y Z)
  have hatt := SFLean.Full.W.PATH012.measurable_family_attach hprod (fun _ => inferInstance)
  have he := congrArg (fun μ : Measure (Start N × (ContainerPath N × ContainerPath N)) => μ E)
    (euclideanBridgeSplit N s t X Z)
  rw [Measure.map_apply (SFLean.Full.W.PATH012.continuous_splitEuclidean N s t).measurable hE,
    hpre, Measure.bind_apply hE hatt.aemeasurable] at he
  rw [he]
  apply lintegral_congr
  intro Y
  rw [Measure.map_apply measurable_prodMk_left hE]
  simp only [E, B, mk_preimage_prod_right_eq_if, mem_univ, if_true, Measure.prod_prod]

theorem container_killed_split (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s t : Duration) (X Z : Start N) :
    (∫⁻ Y in containerAllowed N L a Ω,
      euclideanBridge N s X Y (containerSurvives N L a Ω) *
        euclideanBridge N t Y Z (containerSurvives N L a Ω) ∂configurationLebesgue N) =
      euclideanBridge N (addDuration s t) X Z (containerSurvives N L a Ω) := by
  rw [container_killed_split_full N L a Ω hΩ s t X Z,
    ← lintegral_indicator
      (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).1.measurableSet]
  apply lintegral_congr
  intro Y
  by_cases hY : Y ∈ containerAllowed N L a Ω
  · rw [indicator_of_mem hY]
  · rw [indicator_of_notMem hY, container_zero_right N L a Ω s X Y hY, zero_mul]

end SFLean.Full.W.SLW031
