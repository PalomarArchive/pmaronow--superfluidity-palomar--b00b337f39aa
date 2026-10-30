module

public import SFLean.Full.Contrib.AMM.Model
public import SFLean.W.F2SAN007.ColorBounds
public import SFLean.W.PATH012.Tiling
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped BigOperators ENNReal
open SFLean.Full.Contrib.AMM SFLean.Full.Thermal.Sandwich

namespace SFLean.Full.W.AMM22

theorem path_colorBounds (P : SFLean.Full.Fix2.SAND.PathJob) (hP : P.Valid) :
    ColorBounds P.geometry := by
  have hd := SFLean.Full.W.F2SAN005.continuous_distanceTo P.q.geometry P.sites
  have hpair : IsOpen {xy : SFLean.Full.Defs.Paths.R3 × SFLean.Full.Defs.Paths.R3 |
      P.geometry.pairAllowed xy.1 xy.2} := by
    apply isOpen_lt continuous_const
    change Continuous (fun xy : SFLean.Full.Defs.Paths.R3 × SFLean.Full.Defs.Paths.R3 =>
      SFLean.Full.Thermal.Slab.distance P.q.geometry xy.1 xy.2)
    cases P.q.geometry <;> unfold SFLean.Full.Thermal.Slab.distance
      SFLean.Full.Defs.Paths.torusDistance SFLean.Full.Defs.Paths.project <;> fun_prop
  refine ⟨SFLean.Full.W.F2SAN005.geometry_weight_nonneg P hP, ?_, ?_, ?_,
    (SFLean.Full.W.F2SAN005.originalAllowed_open P hP).measurableSet, ?_⟩
  · intro n
    exact (continuous_const.max
      (continuous_const.min (continuous_const.sub hd))).measurable
  · intro n
    exact ⟨1, fun x => by
      change |max 0 (min 1 (_ - _))| ≤ (1 : ℝ)
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)⟩
  · intro n x hx
    exact SFLean.Full.W.F2SAN005.cutoff_eq_zero_of_not_mem
      P.q.geometry P.sites n x hx
  · intro σ
    exact (SFLean.Full.W.F2SAN007.colorAllowed_isOpen P.geometry
      (SFLean.Full.W.F2SAN006.valid_region_open P hP)
      (fun n => SFLean.Full.W.F2SAN005.neighborhood_open P.q.geometry P.sites n)
      hpair σ).measurableSet

theorem configurationLaw_permutation (N : ℕ) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun X : SFLean.Full.Defs.Paths.Start N => fun i => X (π i))
      (SFLean.Full.Defs.Paths.configurationLebesgue N)
      (SFLean.Full.Defs.Paths.configurationLebesgue N) := by
  let : SigmaFinite SFLean.Full.Defs.Paths.euclideanLebesgue := by
    unfold SFLean.Full.Defs.Paths.euclideanLebesgue
    infer_instance
  have h := measurePreserving_piCongrLeft
    (fun _ : Fin N => SFLean.Full.Defs.Paths.euclideanLebesgue) π.symm
  convert h using 1
  · funext X i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  · rfl
  · rfl

theorem positionLaw_permutation (g : SFLean.Full.Thermal.Slab.Geometry)
    (N : ℕ) (π : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun X : SFLean.Full.Defs.Paths.Start N => fun i => X (π i))
      (SFLean.Full.Thermal.Slab.positionLaw g N)
      (SFLean.Full.Thermal.Slab.positionLaw g N) := by
  cases g with
  | container U => exact configurationLaw_permutation N π
  | torus L =>
      have he : (fun X : SFLean.Full.Defs.Paths.Start N => fun i => X (π i)) ⁻¹'
          SFLean.Full.Defs.Paths.fundamentalCube N L =
          SFLean.Full.Defs.Paths.fundamentalCube N L := by
        ext X
        constructor
        · intro h i c
          simpa using h (π.symm i) c
        · intro h i c
          exact h (π i) c
      simpa only [he, SFLean.Full.Thermal.Slab.positionLaw,
        SFLean.Full.Defs.Paths.startLaw] using (configurationLaw_permutation N π).restrict_preimage
        (SFLean.Full.W.PATH012.measurableSet_fundamentalCube N L)

theorem path_law_sfinite (P : SFLean.Full.Fix2.SAND.PathJob) : SFinite P.law := by
  let : SFinite P.geometry.law :=
    SFLean.Full.W.F2SAN006.positionLaw_sfinite P.q.geometry P.q.N
  infer_instance

theorem hilbertBasis_index_countable {H B : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [TopologicalSpace.SeparableSpace H]
    (b : HilbertBasis B ℂ H) : Countable B := by
  let s : Set B := ⋃ n : ℕ,
    Function.support (fun i => ‖inner ℂ (b i) (TopologicalSpace.denseSeq H n)‖ ^ 2)
  have hs : s.Countable := Set.countable_iUnion (fun n => by
    have hp := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) (b.repr
      (TopologicalSpace.denseSeq H n))
    simpa [HilbertBasis.repr_apply_apply] using hp.summable.countable_support)
  have hmem (i : B) : i ∈ s := by
    by_contra hi
    have hz (n : ℕ) : inner ℂ (b i) (TopologicalSpace.denseSeq H n) = 0 := by
      have hni : i ∉ Function.support
          (fun k => ‖inner ℂ (b k) (TopologicalSpace.denseSeq H n)‖ ^ 2) := by
        intro h
        exact hi (Set.mem_iUnion.mpr ⟨n, h⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (not_not.mp hni))
    have hself : inner ℂ (b i) (b i) = 0 :=
      (TopologicalSpace.denseRange_denseSeq H).induction_on
        (p := fun x : H => inner ℂ (b i) x = 0) (b i)
        (isClosed_eq (continuous_const.inner continuous_id) continuous_const) hz
    exact b.orthonormal.ne_zero i (inner_self_eq_zero.mp hself)
  exact Set.countable_univ_iff.mp (hs.mono (fun i _ => hmem i))

theorem path_l2_basis (P : SFLean.Full.Fix2.SAND.PathJob) :
    ∃ (B : Type) (_ : Countable B), Nonempty (HilbertBasis B ℂ (Lp ℂ 2 P.law)) := by
  let : SFinite P.law := path_law_sfinite P
  let : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℂ 2 P.law) := inferInstance
  obtain ⟨B, b, _⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 P.law)
  exact ⟨B, hilbertBasis_index_countable b, ⟨b⟩⟩

end SFLean.Full.W.AMM22
