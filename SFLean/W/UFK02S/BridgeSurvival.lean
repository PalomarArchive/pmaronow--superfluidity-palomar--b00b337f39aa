module

public import SFLean.W.UFK02S.BridgeSplit
public import SFLean.W.UFK02S.KernelBounds
public import SFLean.W.PATH012.Splitting

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK02S

open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

def survival {ι : Type} (G : Set (Euclidean ι)) : Set C(Time, Euclidean ι) :=
  {p | ∀ s, p s ∈ G}

theorem measurableSet_survival {ι : Type} {G : Set (Euclidean ι)} (hG : IsOpen G) :
    MeasurableSet (survival G) := by
  simpa only [survival, Set.range_subset_iff] using
    (ContinuousMap.isOpen_setOfPred_range_subset (X := Time) hG).measurableSet

theorem normalizedBridge_noise (ι : Type) [Fintype ι] [DecidableEq ι]
    (β : Duration) (X Y : Euclidean ι) :
    normalizedBridge ι β X Y =
      (bridgeNoiseLaw ι).map (HFKA.euclideanBridgePath ι (fun _ => 1) β X Y) := by
  let : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  let F : (ι → Noise) → BridgeFamily ι := fun ω i => bridge (ω i)
  have hm : Measurable F := Measurable.of_eval fun i =>
    measurable_bridge.comp (measurable_pi_apply i)
  have hf : (bridgeNoiseLaw ι).map F = familyLaw ι := by
    unfold bridgeNoiseLaw F familyLaw bridgeLaw
    exact Measure.pi_map_pi (fun _ => measurable_bridge.aemeasurable)
  have hp : Measurable (physicalPaths ι β X Y) :=
    ((continuous_physicalPaths ι β).comp
      ((continuous_const (y := (X,Y))).prodMk continuous_id)).measurable
  rw [normalizedBridge, ← hf, Measure.map_map hp hm]
  congr 1
  funext ω
  ext t i
  simp [physicalPaths, HFKA.euclideanBridgePath, bridgePoint, F]

theorem euclideanBridge_finite (ι : Type) [Fintype ι] [DecidableEq ι]
    (β : Duration) (X Y : Euclidean ι) : IsFiniteMeasure (euclideanBridge ι β X Y) := by
  let : IsProbabilityMeasure (familyLaw ι) := family_probability ι
  let : IsProbabilityMeasure (normalizedBridge ι β X Y) := by
    unfold normalizedBridge
    infer_instance
  exact (normalizedBridge ι β X Y).smul_finite ENNReal.ofReal_ne_top

theorem measurable_euclideanBridge (ι : Type) [Fintype ι] [DecidableEq ι]
    (β : Duration) :
    Measurable (fun p : Euclidean ι × Euclidean ι => euclideanBridge ι β p.1 p.2) := by
  let : IsProbabilityMeasure (familyLaw ι) := family_probability ι
  exact PATH018.measurable_weighted_measure (measurable_endpointWeight ι β)
    (PATH018.measurable_parameter_map (familyLaw ι) (continuous_physicalPaths ι β).measurable)

theorem bridgeWeight_integral_survival (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : Set (Euclidean ι)) (hG : IsOpen G) (β : Duration) (X Y : Euclidean ι) :
    (∫ ω, pathWeight G (fun _ => 0) β (bridgePoint ι (fun _ => 1) β X Y ω)
      ∂bridgeNoiseLaw ι) = ((normalizedBridge ι β X Y) (survival G)).toReal := by
  classical
  let F := HFKA.euclideanBridgePath ι (fun _ => 1) β X Y
  have hF : Measurable F := HFKA.measurable_euclideanBridgePath ι (fun _ => 1) β X Y
  have hS := measurableSet_survival hG
  rw [normalizedBridge_noise, Measure.map_apply hF hS]
  change _ = (bridgeNoiseLaw ι).real (F ⁻¹' survival G)
  rw [← integral_indicator_one (hF hS)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  simp only [pathWeight, integral_zero, mul_zero, neg_zero, Real.exp_zero]
  change (if ∀ s, bridgePoint ι (fun _ => 1) β X Y ω s ∈ G then 1 else 0) =
    (F ⁻¹' survival G).indicator (fun _ => (1 : ℝ)) ω
  by_cases h : ∀ s, bridgePoint ι (fun _ => 1) β X Y ω s ∈ G
  · rw [if_pos h, indicator_of_mem (show ω ∈ F ⁻¹' survival G from h)]
  · rw [if_neg h, indicator_of_notMem (show ω ∉ F ⁻¹' survival G from h)]

theorem zeroKernel_eq_mass (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : Set (Euclidean ι)) (hG : IsOpen G) (β : Duration) (X Y : Euclidean ι) :
    zeroKernel G β X Y = (((euclideanBridge ι β X Y) (survival G)).toReal : ℂ) := by
  simp only [zeroKernel, euclideanKernel, bridgeWeight_integral_survival ι G hG β X Y,
    euclideanBridge, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    endpointWeight, ENNReal.toReal_ofReal (HFKA03.zero_gaussian_nonneg β X Y)]

theorem survival_split_iff (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι))
    (s t : Duration) (x : C(Time, Euclidean ι)) :
    x ∈ survival G ↔
      (splitEuclidean ι s t x).2.1 ∈ survival G ∧
      (splitEuclidean ι s t x).2.2 ∈ survival G := by
  change (∀ u : Time, x u ∈ G) ↔
    (∀ u : Time, x (prefixTime s t u) ∈ G) ∧
    (∀ u : Time, x (suffixTime s t u) ∈ G)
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

theorem killed_split (ι : Type) [Fintype ι] [DecidableEq ι] (G : Set (Euclidean ι))
    (hG : IsOpen G) (s t : Duration) (X Z : Euclidean ι) :
    (∫⁻ Y, euclideanBridge ι s X Y (survival G) *
      euclideanBridge ι t Y Z (survival G) ∂euclideanLaw ι) =
      euclideanBridge ι (addDuration s t) X Z (survival G) := by
  let B := survival G
  have hB : MeasurableSet B := measurableSet_survival hG
  let E : Set (Euclidean ι × (C(Time, Euclidean ι) × C(Time, Euclidean ι))) := univ ×ˢ (B ×ˢ B)
  have hE : MeasurableSet E := MeasurableSet.univ.prod (hB.prod hB)
  have hpre : splitEuclidean ι s t ⁻¹' E = B := by
    ext x
    simpa only [E, mem_preimage, mem_prod, mem_univ, true_and, B] using
      (survival_split_iff ι G s t x).symm
  have hleft : Measurable (fun Y => euclideanBridge ι s X Y) :=
    (measurable_euclideanBridge ι s).of_uncurry_left
  have hright : Measurable (fun Y => euclideanBridge ι t Y Z) :=
    (measurable_euclideanBridge ι t).of_uncurry_right
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge ι s X Y) :=
    fun Y => euclideanBridge_finite ι s X Y
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge ι t Y Z) :=
    fun Y => euclideanBridge_finite ι t Y Z
  have hprod := SFLean.Full.W.PATH012.measurable_family_prod hleft hright
    (fun Y => euclideanBridge_finite ι s X Y)
    (fun Y => euclideanBridge_finite ι t Y Z)
  have hatt := SFLean.Full.W.PATH012.measurable_family_attach hprod (fun _ => inferInstance)
  have he := congrArg (fun μ : Measure (Euclidean ι × (C(Time, Euclidean ι) × C(Time, Euclidean ι))) => μ E)
    (euclidean_split ι s t X Z)
  change (Measure.map (splitEuclidean ι s t) _ ) E =
    ((euclideanLaw ι).bind (fun Y =>
      ((euclideanBridge ι s X Y).prod (euclideanBridge ι t Y Z)).map (Prod.mk Y))) E at he
  rw [Measure.map_apply (continuous_splitEuclidean ι s t).measurable hE,
    hpre, Measure.bind_apply hE hatt.aemeasurable] at he
  rw [he]
  apply lintegral_congr
  intro Y
  rw [Measure.map_apply measurable_prodMk_left hE]
  simp only [E, mk_preimage_prod_right_eq_if, mem_univ, if_true, Measure.prod_prod, B]


theorem zeroKernel_convolution (ι : Type) [Fintype ι] [DecidableEq ι]
    (G : Set (Euclidean ι)) (hG : IsOpen G) (s t : Duration) (X Z : Euclidean ι) :
    (∫ Y, zeroKernel G s X Y * zeroKernel G t Y Z ∂euclideanLaw ι) =
      zeroKernel G (addDuration s t) X Z := by
  let B := survival G
  have hB : MeasurableSet B := measurableSet_survival hG
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge ι s X Y) :=
    fun Y => euclideanBridge_finite ι s X Y
  letI : ∀ Y, IsFiniteMeasure (euclideanBridge ι t Y Z) :=
    fun Y => euclideanBridge_finite ι t Y Z
  have hm : Measurable (fun Y => euclideanBridge ι s X Y B * euclideanBridge ι t Y Z B) :=
    (((Measure.measurable_coe hB).comp (measurable_euclideanBridge ι s).of_uncurry_left).mul
      ((Measure.measurable_coe hB).comp (measurable_euclideanBridge ι t).of_uncurry_right))
  have hf : ∀ᵐ Y ∂euclideanLaw ι,
      euclideanBridge ι s X Y B * euclideanBridge ι t Y Z B < ⊤ :=
    Eventually.of_forall fun Y => ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)
  simp_rw [zeroKernel_eq_mass ι G hG, ← Complex.ofReal_mul, ← ENNReal.toReal_mul]
  rw [integral_complex_ofReal, integral_toReal hm.aemeasurable hf, killed_split ι G hG]

end SFLean.Full.W.UFK02S
