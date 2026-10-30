module

public import SFLean.Full.Defs.Paths.Gaussian
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.PATH012
open SFLean.Full.Defs.Paths

theorem measurableSet_fundamentalCube (N : ℕ) (L : Length) :
    MeasurableSet (fundamentalCube N L) := by
  simp only [fundamentalCube, setOf_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun c =>
    measurableSet_Ico.preimage (by fun_prop : Measurable (fun X : Start N => X i c))

def tileIndex (N : ℕ) (L : Length) (X : Start N) : Sector N :=
  fun i c => ⌊X i c / L.val⌋

theorem measurable_tileIndex (N : ℕ) (L : Length) : Measurable (tileIndex N L) := by
  unfold tileIndex
  fun_prop

theorem liftedEndpoint_eq_add (N : ℕ) (L : Length) (k : Sector N) :
    liftedEndpoint N L (k := k) = fun Y => Y + (fun i => L.val • integerVector (k i)) := rfl

theorem tileIndex_liftedEndpoint (N : ℕ) (L : Length) (Y : Start N)
    (hY : Y ∈ fundamentalCube N L) (k : Sector N) :
    tileIndex N L (liftedEndpoint N L Y k) = k := by
  ext i c
  apply Int.floor_eq_iff.mpr
  have h := hY i c
  change (k i c : ℝ) ≤ (Y i c + L.val * (k i c : ℝ)) / L.val ∧
    (Y i c + L.val * (k i c : ℝ)) / L.val < (k i c : ℝ) + 1
  constructor
  · apply (le_div_iff₀ L.property).2
    nlinarith [h.1]
  · apply (div_lt_iff₀ L.property).2
    nlinarith [h.2]

theorem tile_eq_image (N : ℕ) (L : Length) (k : Sector N) :
    tileIndex N L ⁻¹' {k} = liftedEndpoint N L (k := k) '' fundamentalCube N L := by
  ext X
  constructor
  · intro hX
    have hk : tileIndex N L X = k := hX
    let Y : Start N := fun i => X i - L.val • integerVector (k i)
    refine ⟨Y, ?_, ?_⟩
    · intro i c
      have hf := Int.floor_le (X i c / L.val)
      have hg := Int.lt_floor_add_one (X i c / L.val)
      have hki : ⌊X i c / L.val⌋ = k i c := congrFun (congrFun hk i) c
      rw [hki] at hf hg
      change 0 ≤ X i c - L.val * (k i c : ℝ) ∧
        X i c - L.val * (k i c : ℝ) < L.val
      constructor
      · nlinarith [(le_div_iff₀ L.property).1 hf]
      · nlinarith [(div_lt_iff₀ L.property).1 hg]
    · ext i c
      change X i c - L.val * (k i c : ℝ) + L.val * (k i c : ℝ) = X i c
      ring
  · rintro ⟨Y, hY, rfl⟩
    exact tileIndex_liftedEndpoint N L Y hY k

theorem configurationLebesgue_tiling (N : ℕ) (L : Length) :
    Measure.sum (fun k : Sector N =>
      (startLaw N L).map (liftedEndpoint N L (k := k))) = configurationLebesgue N := by
  letI : Measure.IsAddLeftInvariant euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  letI : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  letI : Measure.IsAddRightInvariant (configurationLebesgue N) := by
    unfold configurationLebesgue
    infer_instance
  have htile (k : Sector N) :
      (startLaw N L).map (liftedEndpoint N L (k := k)) =
        (configurationLebesgue N).restrict (tileIndex N L ⁻¹' {k}) := by
    let f := Homeomorph.addRight (fun i => L.val • integerVector (k i))
    have hf : MeasurePreserving f (configurationLebesgue N) (configurationLebesgue N) :=
      measurePreserving_add_right _ _
    rw [tile_eq_image]
    change ((configurationLebesgue N).restrict (fundamentalCube N L)).map f =
      (configurationLebesgue N).restrict (f '' fundamentalCube N L)
    have he := f.measurableEmbedding.restrict_map (configurationLebesgue N)
      (f '' fundamentalCube N L)
    rw [hf.map_eq, f.injective.preimage_image] at he
    exact he.symm
  simp_rw [htile]
  have hdis : Pairwise (fun k l : Sector N =>
      Disjoint (tileIndex N L ⁻¹' {k}) (tileIndex N L ⁻¹' {l})) := by
    intro k l hkl
    exact (disjoint_singleton.mpr hkl).preimage _
  have hcover : (⋃ k : Sector N, tileIndex N L ⁻¹' {k}) = univ := by
    ext X
    simp
  rw [← Measure.restrict_iUnion hdis (fun k =>
    (measurable_tileIndex N L) (measurableSet_singleton k)), hcover, Measure.restrict_univ]

theorem lintegral_configuration_tiling (N : ℕ) (L : Length) (f : Start N → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ X, f X ∂configurationLebesgue N) =
      ∑' k : Sector N, ∫⁻ Y, f (liftedEndpoint N L Y k) ∂startLaw N L := by
  rw [← configurationLebesgue_tiling N L, lintegral_sum_measure]
  apply tsum_congr
  intro k
  exact lintegral_map hf (by unfold liftedEndpoint; fun_prop)

end SFLean.Full.W.PATH012
