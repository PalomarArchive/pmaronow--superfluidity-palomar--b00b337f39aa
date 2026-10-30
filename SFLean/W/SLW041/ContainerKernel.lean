module

public import SFLean.W.SLW041.Permutation
public import SFLean.W.PATH011.BridgeSymmetries
public import SFLean.W.PATH012.Splitting
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH024.Geometry

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW041
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

attribute [local irreducible] euclideanBridge

theorem container_split_survives_iff (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (s t : Duration) (x : ContainerPath N) :
    x ∈ containerSurvives N L a Ω ↔
      (splitEuclidean N s t x).2.1 ∈ containerSurvives N L a Ω ∧
      (splitEuclidean N s t x).2.2 ∈ containerSurvives N L a Ω := by
  change (∀ u : Time, x u ∈ containerAllowed N L a Ω) ↔
    (∀ u : Time, x (prefixTime s t u) ∈ containerAllowed N L a Ω) ∧
    (∀ u : Time, x (suffixTime s t u) ∈ containerAllowed N L a Ω)
  constructor
  · intro h
    exact ⟨fun u => h _, fun u => h _⟩
  · rintro ⟨h₁, h₂⟩ u
    have hs := s.property
    have ht := t.property
    have hst : 0 < s.val + t.val := add_pos hs ht
    by_cases hu : u.val ≤ s.val / (s.val + t.val)
    · let v : Time := ⟨(s.val + t.val) * u.val / s.val,
        div_nonneg (mul_nonneg hst.le u.property.1) hs.le,
        (div_le_one hs).2 (by nlinarith [(le_div_iff₀ hst).1 hu])⟩
      have he : prefixTime s t v = u := by
        apply Subtype.ext
        change s.val / (s.val + t.val) * ((s.val + t.val) * u.val / s.val) = u.val
        field_simp
      simpa only [he] using h₁ v
    · let v : Time := ⟨((s.val + t.val) * u.val - s.val) / t.val,
        div_nonneg (by nlinarith [(div_lt_iff₀ hst).1 (lt_of_not_ge hu)]) ht.le,
        (div_le_one ht).2 (by nlinarith [u.property.2])⟩
      have he : suffixTime s t v = u := by
        apply Subtype.ext
        change (s.val + t.val * (((s.val + t.val) * u.val - s.val) / t.val)) /
          (s.val + t.val) = u.val
        field_simp
        <;> ring
      simpa only [he] using h₂ v

theorem container_killed_split (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s t : Duration) (X Z : Start N) :
    (∫⁻ Y, euclideanBridge N s X Y (containerSurvives N L a Ω) *
      euclideanBridge N t Y Z (containerSurvives N L a Ω) ∂configurationLebesgue N) =
      euclideanBridge N (addDuration s t) X Z (containerSurvives N L a Ω) := by
  let B := containerSurvives N L a Ω
  have hB : MeasurableSet B :=
    (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  let E : Set (Start N × (ContainerPath N × ContainerPath N)) := univ ×ˢ (B ×ˢ B)
  have hE : MeasurableSet E := MeasurableSet.univ.prod (hB.prod hB)
  have hpre : splitEuclidean N s t ⁻¹' E = B := by
    ext x
    simpa only [E, mem_preimage, mem_prod, mem_univ, true_and, B] using
      (container_split_survives_iff N L a Ω s t x).symm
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
    (SFLean.Full.W.PATH018.euclidean_split N s t X Z)
  change (Measure.map (splitEuclidean N s t) _ ) E =
    ((configurationLebesgue N).bind (fun Y =>
      ((euclideanBridge N s X Y).prod (euclideanBridge N t Y Z)).map (Prod.mk Y))) E at he
  rw [Measure.map_apply (SFLean.Full.W.PATH012.continuous_splitEuclidean N s t).measurable hE,
    hpre, Measure.bind_apply hE hatt.aemeasurable] at he
  rw [he]
  apply lintegral_congr
  intro Y
  rw [Measure.map_apply measurable_prodMk_left hE]
  simp only [E, mk_preimage_prod_right_eq_if, mem_univ, if_true, Measure.prod_prod, B]

theorem container_killed_zero_outside (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (s : Duration) (X Y : Start N) (hY : Y ∉ containerAllowed N L a Ω) :
    euclideanBridge N s X Y (containerSurvives N L a Ω) = 0 := by
  unfold euclideanBridge
  apply measure_eq_zero_iff_ae_notMem.mpr
  have ha := Measure.ae_smul_measure (OAIBridge.euclidean_endpoint N s X Y).2
    (endpointWeight N s X Y)
  filter_upwards [ha] with x hx
  intro hs
  exact hY (by simpa [hx.2] using hs oneTime)

theorem container_killed_split_restrict (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (x₀ : R3) (hΩ : IsOpen Ω) (s t : Duration) (X Z : Start N) :
    (∫⁻ Y, euclideanBridge N s X Y (containerSurvives N L a Ω) *
      euclideanBridge N t Y Z (containerSurvives N L a Ω)
      ∂cutMeasure (containerGas N L a Ω x₀)) =
      euclideanBridge N (addDuration s t) X Z (containerSurvives N L a Ω) := by
  change (∫⁻ Y in containerAllowed N L a Ω,
    euclideanBridge N s X Y (containerSurvives N L a Ω) *
      euclideanBridge N t Y Z (containerSurvives N L a Ω) ∂configurationLebesgue N) = _
  rw [setLIntegral_eq_of_support_subset (show Function.support
    (fun Y => euclideanBridge N s X Y (containerSurvives N L a Ω) *
      euclideanBridge N t Y Z (containerSurvives N L a Ω)) ⊆ containerAllowed N L a Ω from by
        intro Y hY
        by_contra hn
        apply hY
        change euclideanBridge N s X Y (containerSurvives N L a Ω) * _ = 0
        rw [container_killed_zero_outside N L a Ω s X Y hn, zero_mul])]
  exact container_killed_split N L a Ω hΩ s t X Z

theorem container_killed_permute (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s : Duration) (π : Equiv.Perm (Fin N)) (X Y : Start N) :
    euclideanBridge N s (fun i => X (π i)) (fun i => Y (π i)) (containerSurvives N L a Ω) =
      euclideanBridge N s X Y (containerSurvives N L a Ω) := by
  have hB := (SFLean.Full.W.PATH013.DomainMeasurableStatement_holds.2 N L a Ω hΩ).2.measurableSet
  have hE : MeasurableSet (SFLean.Full.W.PATH011.affinePaths N s
      (fun i => X (π i)) (fun i => Y (π i)) ⁻¹' containerSurvives N L a Ω) :=
    hB.preimage (SFLean.Full.W.PATH011.continuous_affinePaths N s _ _).measurable
  unfold euclideanBridge
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
    SFLean.Full.W.PATH011.endpointWeight_permute,
    SFLean.Full.W.PATH011.normalized_bridge_coordinates,
    SFLean.Full.W.PATH011.normalized_bridge_coordinates,
    Measure.map_apply (SFLean.Full.W.PATH011.continuous_affinePaths N s _ _).measurable hB,
    Measure.map_apply (SFLean.Full.W.PATH011.continuous_affinePaths N s _ _).measurable hB]
  congr 1
  rw [← (SFLean.Full.W.PATH011.permuteCoordinates_preserving N π).measure_preimage
    hE.nullMeasurableSet]
  congr 1
  ext b
  change (∀ t, (fun i => SFLean.Full.W.PATH011.affinePaths N s X Y b t (π i)) ∈
      containerAllowed N L a Ω) ↔
    (∀ t, SFLean.Full.W.PATH011.affinePaths N s X Y b t ∈ containerAllowed N L a Ω)
  exact forall_congr' fun t => Set.ext_iff.mp (containerAllowed_permutation_preimage N L a Ω π) _

theorem container_killed_permute_first (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3)
    (hΩ : IsOpen Ω) (s : Duration) (X Y : Start N) (π : Equiv.Perm (Fin N)) :
    euclideanBridge N s X (fun i => Y (π i)) (containerSurvives N L a Ω) =
      euclideanBridge N s (fun i => X (π.symm i)) Y (containerSurvives N L a Ω) := by
  simpa only [π.symm_apply_apply] using
    container_killed_permute N L a Ω hΩ s π (fun i => X (π.symm i)) Y

end SFLean.Full.W.SLW041
