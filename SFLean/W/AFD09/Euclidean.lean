module

public import SFLean.W.AFD09.WeightSymmetry

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD09
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.W.PATH011

def euclideanField (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (X Y : Start N) : ℝ≥0∞ :=
  ∫⁻ x, bridgeWeight N L r u W x ∂euclideanBridge N u X Y

theorem measurable_euclideanField (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) :
    Measurable (fun p : Start N × Start N => euclideanField N L r u W p.1 p.2) :=
  (Measure.measurable_lintegral (measurable_bridgeWeight N L r u W hm hW)).comp
    (SFLean.Full.W.PATH024.measurable_euclideanBridge N u)

theorem euclideanField_split (N : ℕ) (L : Length) (r : ℝ) (s t : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (X Z : Start N) :
    euclideanField N L r (addDuration s t) W X Z =
      ∫⁻ Y, euclideanField N L r s W X Y * euclideanField N L r t W Y Z
        ∂configurationLebesgue N := by
  let F : Start N × (Path N × Path N) → ℝ≥0∞ :=
    fun q => bridgeWeight N L r s W q.2.1 * bridgeWeight N L r t W q.2.2
  let K := fun Y => ((euclideanBridge N s X Y).prod
    (euclideanBridge N t Y Z)).map (Prod.mk Y)
  have hs := measurable_bridgeWeight N L r s W hm hW
  have ht := measurable_bridgeWeight N L r t W hm hW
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
      exact lintegral_congr fun x => bridgeWeight_split N L r s t W hm hW x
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

theorem euclideanField_coordinates (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (X Y : Start N) :
    euclideanField N L r u W X Y = endpointWeight N u X Y *
      ∫⁻ b, bridgeWeight N L r u W (affinePaths N u X Y b) ∂coordinateLaw N := by
  rw [euclideanField, euclideanBridge, lintegral_smul_measure,
    normalized_bridge_coordinates, lintegral_map (measurable_bridgeWeight N L r u W hm hW)
      (continuous_affinePaths N u X Y).measurable]
  rfl

theorem euclideanField_reverse (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (X Y : Start N) : euclideanField N L r u W X Y = euclideanField N L r u W Y X := by
  rw [euclideanField_coordinates N L r u W hm hW,
    euclideanField_coordinates N L r u W hm hW]
  have hw : endpointWeight N u X Y = endpointWeight N u Y X := by
    unfold endpointWeight heatDensity
    simp_rw [norm_sub_rev (Y _) (X _)]
  rw [hw]
  congr 1
  have hF : Measurable (fun b => bridgeWeight N L r u W (affinePaths N u Y X b)) :=
    (measurable_bridgeWeight N L r u W hm hW).comp
    (continuous_affinePaths N u Y X).measurable
  rw [← (reverseCoordinates_preserving N).lintegral_comp hF]
  apply lintegral_congr
  intro b
  have he : affinePaths N u Y X (reverseCoordinates N b) = reversePath (affinePaths N u X Y b) := by
    ext t i c
    change Y i c + t.val * (X i c - Y i c) +
      Real.sqrt (2*u.val) * b (i,c) (OAI.HardSphere.Wiener.reverseTime t) =
      X i c + (1-t.val) * (Y i c - X i c) +
      Real.sqrt (2*u.val) * b (i,c) (OAI.HardSphere.Wiener.reverseTime t)
    ring
  rw [he, bridgeWeight_reverse N L r u W hm hW]

theorem euclideanField_shift (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (hp : ∀ x (k : Fin 3 → ℤ), W (x+L.val • integerVector k) = W x)
    (X Y : Start N) (k : Sector N) :
    euclideanField N L r u W (liftedEndpoint N L X k) (liftedEndpoint N L Y k) =
      euclideanField N L r u W X Y := by
  rw [euclideanField_coordinates N L r u W hm hW,
    euclideanField_coordinates N L r u W hm hW]
  have hw : endpointWeight N u (liftedEndpoint N L X k) (liftedEndpoint N L Y k) =
      endpointWeight N u X Y := by
    unfold endpointWeight
    congr 1
    funext i
    congr 2
    ext c
    change Y i c + L.val*(k i c : ℝ) - (X i c+L.val*(k i c : ℝ)) = Y i c-X i c
    ring
  rw [hw]
  congr 1
  apply lintegral_congr
  intro b
  have he : affinePaths N u (liftedEndpoint N L X k) (liftedEndpoint N L Y k) b =
      shiftPath L k (affinePaths N u X Y b) := by
    ext t i c
    change X i c+L.val*(k i c : ℝ)+t.val*(Y i c+L.val*(k i c : ℝ)-
      (X i c+L.val*(k i c : ℝ)))+Real.sqrt (2*u.val)*b (i,c) t =
      X i c+t.val*(Y i c-X i c)+Real.sqrt (2*u.val)*b (i,c) t+L.val*(k i c : ℝ)
    ring
  rw [he, bridgeWeight_shift N L r u W hm hW hp]

theorem euclideanField_permute (N : ℕ) (L : Length) (r : ℝ) (u : Duration)
    (W : R3 → ℝ) (hm : Measurable W) (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1)
    (X Y : Start N) (π : Equiv.Perm (Fin N)) :
    euclideanField N L r u W (fun i => X (π i)) (fun i => Y (π i)) =
      euclideanField N L r u W X Y := by
  rw [euclideanField_coordinates N L r u W hm hW,
    euclideanField_coordinates N L r u W hm hW, endpointWeight_permute]
  congr 1
  have hF : Measurable (fun b => bridgeWeight N L r u W
      (affinePaths N u (fun i => X (π i)) (fun i => Y (π i)) b)) :=
    (measurable_bridgeWeight N L r u W hm hW).comp
    (continuous_affinePaths N u (fun i => X (π i)) (fun i => Y (π i))).measurable
  rw [← (permuteCoordinates_preserving N π).lintegral_comp hF]
  exact lintegral_congr fun b => bridgeWeight_permute N L r u W hm hW π
    (affinePaths N u X Y b)

end SFLean.Full.W.AFD09
