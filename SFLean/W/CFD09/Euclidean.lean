module

public import SFLean.W.CFD09.Weight

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CFD09
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.W.PATH011 SFLean.Full.W.AFD09

def containerField (N : ℕ) (U : Set R3) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (X Y : Start N) : ℝ≥0∞ :=
  ∫⁻ x, containerWeight N U r u W x ∂euclideanBridge N u X Y

theorem containerField_eq (N : ℕ) (U : Set R3) (hU : IsOpen U) (r : ℝ)
    (u : Duration) (W : R3 → ℝ) (X Y : Start N) :
    containerField N U r u W X Y = fieldKernel (.container U) N r u.val W X Y := by
  have hd : duration u.val = u := by
    apply Subtype.ext
    simp [duration, u.property]
  rw [fieldKernel, ← lintegral_indicator
    (SFLean.Full.W.F2SAN006.survival_open (.container U) N r hU).measurableSet,
    freeBridge, hd]
  rfl

theorem measurable_containerField (N : ℕ) (U : Set R3) (hU : IsOpen U)
    (r : ℝ) (u : Duration) (W : R3 → ℝ) (hm : Measurable W)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (fun p : Start N × Start N => containerField N U r u W p.1 p.2) :=
  (Measure.measurable_lintegral (measurable_containerWeight N U hU r u W hm hW)).comp
    (SFLean.Full.W.PATH024.measurable_euclideanBridge N u)

theorem containerField_split (N : ℕ) (U : Set R3) (hU : IsOpen U)
    (r : ℝ) (s t : Duration) (W : R3 → ℝ) (hm : Measurable W)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (X Z : Start N) :
    containerField N U r (addDuration s t) W X Z =
      ∫⁻ Y, containerField N U r s W X Y * containerField N U r t W Y Z
        ∂configurationLebesgue N := by
  let F : Start N × (Path N × Path N) → ℝ≥0∞ :=
    fun q => containerWeight N U r s W q.2.1 * containerWeight N U r t W q.2.2
  let K := fun Y => ((euclideanBridge N s X Y).prod
    (euclideanBridge N t Y Z)).map (Prod.mk Y)
  have hs := measurable_containerWeight N U hU r s W hm hW
  have ht := measurable_containerWeight N U hU r t W hm hW
  have hF : Measurable F := (hs.comp measurable_snd.fst).mul (ht.comp measurable_snd.snd)
  have hK : Measurable K := SFLean.Full.W.PATH012.measurable_family_attach
    (SFLean.Full.W.PATH012.measurable_family_prod
      (SFLean.Full.W.PATH024.measurable_euclideanBridge N s).of_uncurry_left
      (SFLean.Full.W.PATH024.measurable_euclideanBridge N t).of_uncurry_right
      (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N s X Y)
      (fun Y => SFLean.Full.W.PATH012.euclideanBridge_finite N t Y Z))
    (fun Y => by
      let := SFLean.Full.W.PATH012.euclideanBridge_finite N s X Y
      let := SFLean.Full.W.PATH012.euclideanBridge_finite N t Y Z
      infer_instance)
  calc
    _ = ∫⁻ q, F q ∂(euclideanBridge N (addDuration s t) X Z).map
        (splitEuclidean N s t) := by
      rw [lintegral_map hF (SFLean.Full.W.PATH012.continuous_splitEuclidean N s t).measurable]
      exact lintegral_congr fun x => containerWeight_split N U r s t W hm hW x
    _ = ∫⁻ q, F q ∂(configurationLebesgue N).bind K := by
      rw [SFLean.Full.W.PATH018.euclidean_split]
      rfl
    _ = ∫⁻ Y, ∫⁻ q, F q ∂K Y ∂configurationLebesgue N :=
      Measure.lintegral_bind hK.aemeasurable hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro Y
      let := SFLean.Full.W.PATH012.euclideanBridge_finite N s X Y
      let := SFLean.Full.W.PATH012.euclideanBridge_finite N t Y Z
      rw [lintegral_map hF measurable_prodMk_left]
      exact lintegral_prod_mul hs.aemeasurable ht.aemeasurable

theorem containerField_coordinates (N : ℕ) (U : Set R3) (hU : IsOpen U)
    (r : ℝ) (u : Duration) (W : R3 → ℝ) (hm : Measurable W)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (X Y : Start N) :
    containerField N U r u W X Y = endpointWeight N u X Y *
      ∫⁻ b, containerWeight N U r u W (affinePaths N u X Y b) ∂coordinateLaw N := by
  rw [containerField, euclideanBridge, lintegral_smul_measure,
    normalized_bridge_coordinates,
    lintegral_map (measurable_containerWeight N U hU r u W hm hW)
      (continuous_affinePaths N u X Y).measurable]
  rfl

theorem containerField_reverse (N : ℕ) (U : Set R3) (hU : IsOpen U)
    (r : ℝ) (u : Duration) (W : R3 → ℝ) (hm : Measurable W)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (X Y : Start N) :
    containerField N U r u W X Y = containerField N U r u W Y X := by
  rw [containerField_coordinates N U hU r u W hm hW,
    containerField_coordinates N U hU r u W hm hW]
  have hw : endpointWeight N u X Y = endpointWeight N u Y X := by
    unfold endpointWeight heatDensity
    simp_rw [norm_sub_rev (Y _) (X _)]
  rw [hw]
  congr 1
  have hF : Measurable (fun b => containerWeight N U r u W (affinePaths N u Y X b)) :=
    (measurable_containerWeight N U hU r u W hm hW).comp
      (continuous_affinePaths N u Y X).measurable
  rw [← (reverseCoordinates_preserving N).lintegral_comp hF]
  apply lintegral_congr
  intro b
  have he : affinePaths N u Y X (reverseCoordinates N b) =
      reversePath (affinePaths N u X Y b) := by
    ext t i c
    exact congrArg (fun Z => Z i c) (SFLean.Full.W.SLW039.affinePaths_reverse N u X Y b t)
  rw [he, containerWeight_reverse N U r u W hm hW]

theorem containerField_permute (N : ℕ) (U : Set R3) (hU : IsOpen U)
    (r : ℝ) (u : Duration) (W : R3 → ℝ) (hm : Measurable W)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (X Y : Start N) (π : Equiv.Perm (Fin N)) :
    containerField N U r u W (fun i => X (π i)) (fun i => Y (π i)) =
      containerField N U r u W X Y := by
  rw [containerField_coordinates N U hU r u W hm hW,
    containerField_coordinates N U hU r u W hm hW, endpointWeight_permute]
  congr 1
  have hF : Measurable (fun b => containerWeight N U r u W
      (affinePaths N u (fun i => X (π i)) (fun i => Y (π i)) b)) :=
    (measurable_containerWeight N U hU r u W hm hW).comp
      (continuous_affinePaths N u (fun i => X (π i)) (fun i => Y (π i))).measurable
  rw [← (permuteCoordinates_preserving N π).lintegral_comp hF]
  exact lintegral_congr fun b => containerWeight_permute N U r u W hm hW π
    (affinePaths N u X Y b)

end SFLean.Full.W.CFD09
