module

public import SFLean.W.AFD09.Torus
public import SFLean.W.CMM25.Initial

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.RESID314
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

def pathWeight (g : Geometry) (N : ℕ) (r : ℝ) (s : Duration)
    (V : R3 → ℝ) (x : Path N) : ℝ≥0∞ :=
  (survival g N r).indicator
    (fun x => ENNReal.ofReal (Real.exp (s.val * timePotential V x))) x

def euclideanField (g : Geometry) (N : ℕ) (r : ℝ) (s : Duration)
    (V : R3 → ℝ) (X Y : Start N) : ℝ≥0∞ :=
  ∫⁻ x, pathWeight g N r s V x ∂euclideanBridge N s X Y

theorem measurable_pathWeight (g : Geometry) (N : ℕ) (r : ℝ) (s : Duration)
    (hg : IsOpen (physicalRegion g)) {V : R3 → ℝ} (hV : boundedField g V) :
    Measurable (pathWeight g N r s V) :=
  ((AMM25.measurable_timePotential hV).const_mul s.val).exp.ennreal_ofReal.indicator
    (F2SAN006.survival_open g N r hg).measurableSet

theorem measurable_euclideanField (g : Geometry) (N : ℕ) (r : ℝ) (s : Duration)
    (hg : IsOpen (physicalRegion g)) {V : R3 → ℝ} (hV : boundedField g V) :
    Measurable (fun p : Start N × Start N => euclideanField g N r s V p.1 p.2) :=
  (Measure.measurable_lintegral (measurable_pathWeight g N r s hg hV)).comp
    (PATH024.measurable_euclideanBridge N s)

theorem pathWeight_split (g : Geometry) (N : ℕ) (r : ℝ) (s t : Duration)
    {V : R3 → ℝ} (hV : boundedField g V) (x : Path N) :
    pathWeight g N r (addDuration s t) V x =
      pathWeight g N r s V (splitEuclidean N s t x).2.1 *
        pathWeight g N r t V (splitEuclidean N s t x).2.2 := by
  classical
  have hs : x ∈ survival g N r ↔
      (splitEuclidean N s t x).2.1 ∈ survival g N r ∧
      (splitEuclidean N s t x).2.2 ∈ survival g N r :=
    SLW031.split_allTimes_iff N (SFLean.Full.Thermal.Slab.allowed g N r) s t x
  by_cases hx : x ∈ survival g N r
  · obtain ⟨h₁, h₂⟩ := hs.mp hx
    simp only [pathWeight, indicator_of_mem hx, indicator_of_mem h₁,
      indicator_of_mem h₂, addDuration]
    rw [AFD09.timePotential_split V hV.1 hV.2.1, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
  · rcases not_and_or.mp (mt hs.mpr hx) with h₁ | h₂
    · simp [pathWeight, indicator_of_notMem hx, indicator_of_notMem h₁]
    · simp [pathWeight, indicator_of_notMem hx, indicator_of_notMem h₂]

theorem euclidean_marked_split (g : Geometry) (N : ℕ) (r : ℝ) (s t : Duration)
    (hg : IsOpen (physicalRegion g)) {V : R3 → ℝ} (hV : boundedField g V)
    (X Z : Start N) (F : Start N → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x, F (x (prefixTime s t oneTime)) * pathWeight g N r (addDuration s t) V x
      ∂euclideanBridge N (addDuration s t) X Z) =
    ∫⁻ Y, F Y * (euclideanField g N r s V X Y * euclideanField g N r t V Y Z)
      ∂configurationLebesgue N := by
  let H : SplitSpace N → ℝ≥0∞ := fun p =>
    F p.1 * (pathWeight g N r s V p.2.1 * pathWeight g N r t V p.2.2)
  let K := fun Y => ((euclideanBridge N s X Y).prod
    (euclideanBridge N t Y Z)).map (Prod.mk Y)
  have hs := measurable_pathWeight g N r s hg hV
  have ht := measurable_pathWeight g N r t hg hV
  have hH : Measurable H :=
    (hF.comp measurable_fst).mul ((hs.comp measurable_snd.fst).mul
      (ht.comp measurable_snd.snd))
  have hK : Measurable K := PATH012.measurable_family_attach
    (PATH012.measurable_family_prod
      (PATH024.measurable_euclideanBridge N s).of_uncurry_left
      (PATH024.measurable_euclideanBridge N t).of_uncurry_right
      (fun Y => PATH012.euclideanBridge_finite N s X Y)
      (fun Y => PATH012.euclideanBridge_finite N t Y Z))
    (fun Y => by
      let := PATH012.euclideanBridge_finite N s X Y
      let := PATH012.euclideanBridge_finite N t Y Z
      infer_instance)
  calc
    _ = ∫⁻ p, H p ∂(euclideanBridge N (addDuration s t) X Z).map
        (splitEuclidean N s t) := by
      rw [lintegral_map hH (PATH012.continuous_splitEuclidean N s t).measurable]
      exact lintegral_congr fun x => congrArg (F (x (prefixTime s t oneTime)) * ·)
        (pathWeight_split g N r s t hV x)
    _ = ∫⁻ p, H p ∂(configurationLebesgue N).bind K := by
      rw [PATH018.euclidean_split]
      rfl
    _ = ∫⁻ Y, ∫⁻ p, H p ∂K Y ∂configurationLebesgue N :=
      Measure.lintegral_bind hK.aemeasurable hH.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro Y
      let := PATH012.euclideanBridge_finite N s X Y
      let := PATH012.euclideanBridge_finite N t Y Z
      rw [lintegral_map hH measurable_prodMk_left]
      change (∫⁻ p, F Y * (pathWeight g N r s V p.1 * pathWeight g N r t V p.2)
        ∂(euclideanBridge N s X Y).prod (euclideanBridge N t Y Z)) = _
      have hp : Measurable (fun p : Path N × Path N =>
          pathWeight g N r s V p.1 * pathWeight g N r t V p.2) :=
        (hs.comp measurable_fst).mul (ht.comp measurable_snd)
      rw [lintegral_const_mul _ hp,
        lintegral_prod_mul hs.aemeasurable ht.aemeasurable]
      rfl

theorem euclideanField_permute (g : Geometry) (N : ℕ) (r : ℝ) (s : Duration)
    (hg : IsOpen (physicalRegion g)) {V : R3 → ℝ} (hV : boundedField g V)
    (X Y : Start N) (π : Equiv.Perm (Fin N)) :
    euclideanField g N r s V (fun i => X (π i)) (fun i => Y (π i)) =
      euclideanField g N r s V X Y := by
  classical
  cases g with
  | torus L => exact AFD09.euclideanField_permute N L r s V hV.1 hV.2.1 X Y π
  | container U =>
    have hw := measurable_pathWeight (.container U) N r s hg hV
    have coordinates (A B : Start N) : euclideanField (.container U) N r s V A B =
        endpointWeight N s A B * ∫⁻ b,
          pathWeight (.container U) N r s V (PATH011.affinePaths N s A B b)
            ∂PATH011.coordinateLaw N := by
      rw [euclideanField, euclideanBridge, lintegral_smul_measure,
        PATH011.normalized_bridge_coordinates,
        lintegral_map hw (PATH011.continuous_affinePaths N s A B).measurable]
      rfl
    rw [coordinates, coordinates, PATH011.endpointWeight_permute]
    congr 1
    have hF : Measurable (fun b => pathWeight (.container U) N r s V
        (PATH011.affinePaths N s (fun i => X (π i)) (fun i => Y (π i)) b)) :=
      hw.comp (PATH011.continuous_affinePaths N s (fun i => X (π i))
        (fun i => Y (π i))).measurable
    rw [← (PATH011.permuteCoordinates_preserving N π).lintegral_comp hF]
    apply lintegral_congr
    intro b
    have he : PATH011.affinePaths N s (fun i => X (π i)) (fun i => Y (π i))
        (PATH011.permuteCoordinates N π b) =
        AFD09.permutePath π (PATH011.affinePaths N s X Y b) := rfl
    rw [he]
    have hsurv (x : Path N) : AFD09.permutePath π x ∈ survival (.container U) N r ↔
        x ∈ survival (.container U) N r := by
      simp_rw [F2SAN006.survival_container]
      change (∀ u, (fun i => x u (π i)) ∈ containerAllowed N F2SAN006.unitLength r U) ↔ _
      simp_rw [SLW039.containerAllowed_permute]
      rfl
    simp only [pathWeight, Set.indicator,
      AFD09.timePotential_permute V hV.1 hV.2.1]
    simp only [hsurv]

end SFLean.Full.W.RESID314
