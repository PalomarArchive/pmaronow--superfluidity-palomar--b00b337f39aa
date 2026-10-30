module

public import SFLean.Full.Slabs.AreaRefinements
public import SFLean.W.PATH018.Split
public import SFLean.W.PATH007.AreaBorel

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.SLW006
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem time_covered_by_split (s t : Duration) (u : Time) :
    (∃ v, prefixTime s t v = u) ∨ (∃ v, suffixTime s t v = u) := by
  have hs := s.property
  have ht := t.property
  have hp : 0 < s.val + t.val := add_pos hs ht
  by_cases hu : u.val ≤ s.val / (s.val + t.val)
  · left
    let v : Time := ⟨(s.val + t.val) * u.val / s.val,
      div_nonneg (mul_nonneg hp.le u.property.1) hs.le,
      (div_le_one hs).2 (by nlinarith [(le_div_iff₀ hp).1 hu])⟩
    refine ⟨v, Subtype.ext ?_⟩
    change s.val / (s.val + t.val) * ((s.val + t.val) * u.val / s.val) = u.val
    field_simp
  · right
    let v : Time := ⟨((s.val + t.val) * u.val - s.val) / t.val,
      div_nonneg (by nlinarith [(div_lt_iff₀ hp).1 (lt_of_not_ge hu)]) ht.le,
      (div_le_one ht).2 (by nlinarith [u.property.2])⟩
    refine ⟨v, Subtype.ext ?_⟩
    change (s.val + t.val * (((s.val + t.val) * u.val - s.val) / t.val)) /
      (s.val + t.val) = u.val
    field_simp
    ring

theorem splitEuclidean_injective (N : ℕ) (s t : Duration) :
    Function.Injective (splitEuclidean N s t) := by
  intro x y hxy
  have hp := congrArg (fun p : SplitSpace N => p.2.1) hxy
  have ht := congrArg (fun p : SplitSpace N => p.2.2) hxy
  ext u i c
  rcases time_covered_by_split s t u with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact congrArg (fun p : ContainerPath N => p v i c) hp
  · exact congrArg (fun p : ContainerPath N => p v i c) ht

theorem measurableEmbedding_splitEuclidean (N : ℕ) (s t : Duration) :
    MeasurableEmbedding (splitEuclidean N s t) :=
  (SFLean.Full.W.PATH018.continuous_splitEuclidean N s t).measurableEmbedding
    (splitEuclidean_injective N s t)

theorem measurable_vectorArea (N : ℕ) (x₀ : R3) :
    Measurable (vectorArea N x₀) := by
  apply Finset.measurable_sum
  intro i _
  apply (SFLean.Full.W.PATH007.AreaBorelStatement_holds x₀).1.comp
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ContainerPath N × Time => p.1 p.2 i)
  fun_prop

def relabelPath (N : ℕ) (π : Equiv.Perm (Fin N)) (x : ContainerPath N) :
    ContainerPath N := ⟨fun u i => x u (π i), by fun_prop⟩

theorem vectorArea_relabel (N : ℕ) (x₀ : R3) (π : Equiv.Perm (Fin N))
    (x : ContainerPath N) : vectorArea N x₀ (relabelPath N π x) = vectorArea N x₀ x := by
  exact Equiv.sum_comp π (fun i => singleArea x₀ (containerParticlePath N x i))

theorem measurableSet_bridge_additivity (N : ℕ) (s t : Duration) (x₀ : R3) :
    MeasurableSet {x : ContainerPath N |
      vectorArea N x₀ x = vectorArea N x₀ (prefixPath N s t x) +
        vectorArea N x₀ (suffixPath N s t x)} := by
  have hm := (SFLean.Full.W.PATH018.continuous_splitEuclidean N s t).measurable
  exact measurableSet_eq_fun (measurable_vectorArea N x₀)
    (((measurable_vectorArea N x₀).comp (measurable_fst.comp (measurable_snd.comp hm))).add
      ((measurable_vectorArea N x₀).comp (measurable_snd.comp (measurable_snd.comp hm))))

theorem ae_split_reconstruction (harea : AreaBridgeAdditivityStatement)
    (N : ℕ) (s t : Duration) (Y Z : Start N) (x₀ : R3) :
    ∀ᵐ q ∂splitBridgeMeasure N s t Y Z,
      ∃ x : ContainerPath N, splitEuclidean N s t x = q ∧
        vectorArea N x₀ x = vectorArea N x₀ q.2.1 + vectorArea N x₀ q.2.2 := by
  let B : Set (ContainerPath N) := {x |
    vectorArea N x₀ x = vectorArea N x₀ (prefixPath N s t x) +
      vectorArea N x₀ (suffixPath N s t x)}
  have hB : MeasurableSet B := measurableSet_bridge_additivity N s t x₀
  have hi := measurableEmbedding_splitEuclidean N s t
  have hfull : ∀ᵐ x ∂euclideanBridge N (addDuration s t) Y Z,
      splitEuclidean N s t x ∈ splitEuclidean N s t '' B :=
    (harea N s t Y Z x₀).mono (fun x hx => ⟨x, hx, rfl⟩)
  have hmap : ∀ᵐ q ∂(euclideanBridge N (addDuration s t) Y Z).map
      (splitEuclidean N s t), q ∈ splitEuclidean N s t '' B :=
    (ae_map_iff hi.measurable.aemeasurable (hi.measurableSet_image' hB)).2 hfull
  rw [SFLean.Full.W.PATH018.euclidean_split] at hmap
  filter_upwards [hmap] with q hq
  obtain ⟨x, hx, hsplit⟩ := hq
  refine ⟨x, hsplit, ?_⟩
  change vectorArea N x₀ x = vectorArea N x₀ (prefixPath N s t x) +
    vectorArea N x₀ (suffixPath N s t x) at hx
  simpa only [← hsplit, prefixPath, suffixPath] using hx

theorem ae_split_area_for_every_join (harea : AreaBridgeAdditivityStatement)
    (N : ℕ) (s t : Duration) (Y Z : Start N) (x₀ : R3) :
    ∀ᵐ q ∂splitBridgeMeasure N s t Y Z,
      ∀ x : ContainerPath N, prefixPath N s t x = q.2.1 →
        suffixPath N s t x = q.2.2 →
        vectorArea N x₀ x = vectorArea N x₀ q.2.1 + vectorArea N x₀ q.2.2 := by
  filter_upwards [ae_split_reconstruction harea N s t Y Z x₀] with q hq
  obtain ⟨y, hy, harea_y⟩ := hq
  intro x hp ht
  have hxy : x = y := by
    ext u i c
    rcases time_covered_by_split s t u with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · exact congrArg (fun z : ContainerPath N => z v i c)
        (hp.trans (congrArg (fun z : SplitSpace N => z.2.1) hy).symm)
    · exact congrArg (fun z : ContainerPath N => z v i c)
        (ht.trans (congrArg (fun z : SplitSpace N => z.2.2) hy).symm)
  simpa only [hxy] using harea_y

theorem measurable_split_bridge_kernel (N : ℕ) (s t : Duration) (Y Z : Start N) :
    Measurable (fun U : Start N =>
      ((euclideanBridge N s Y U).prod (euclideanBridge N t U Z)).map
        (fun p => (U, p.1, p.2))) := by
  simp_rw [SFLean.Full.W.PATH018.splitKernel_eq]
  apply SFLean.Full.W.PATH018.measurable_weighted_measure
  · unfold endpointWeight heatDensity
    fun_prop
  · exact SFLean.Full.W.PATH018.measurable_splitKernel N s t Y Z

theorem ae_binary_bridge_area (harea : AreaBridgeAdditivityStatement)
    (N : ℕ) (s t : Duration) (Y Z : Start N) (x₀ : R3) :
    ∀ᵐ U ∂configurationLebesgue N,
      ∀ᵐ p ∂(euclideanBridge N s Y U).prod (euclideanBridge N t U Z),
        ∀ x : ContainerPath N, prefixPath N s t x = p.1 →
          suffixPath N s t x = p.2 →
          vectorArea N x₀ x = vectorArea N x₀ p.1 + vectorArea N x₀ p.2 := by
  have h := Measure.ae_ae_of_ae_bind
    (measurable_split_bridge_kernel N s t Y Z).aemeasurable
    (ae_split_area_for_every_join harea N s t Y Z x₀)
  filter_upwards [h] with U hU
  exact ae_of_ae_map measurable_prodMk_left.aemeasurable hU

end SFLean.Full.W.SLW006
