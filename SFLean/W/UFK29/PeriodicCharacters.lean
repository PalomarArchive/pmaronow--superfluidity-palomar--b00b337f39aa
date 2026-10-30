module

public import SFLean.W.HFKA06.PeriodicCore
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology BigOperators ContDiff ComplexConjugate ENNReal
open Algebra Submodule

namespace SFLean.Full.W.UFK29

open Operators Contrib.BHYP

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Operators.Length)

theorem circleLaw_eq_volume [Fact (0 < L.val)] :
    Operators.circleLaw L = (MeasureTheory.volume : Measure (AddCircle L.val)) := by
  change (Measure.map (fun x : ℝ => (x : AddCircle L.val))
    (Operators.realLebesgue.restrict (Ico 0 L.val))) = _
  rw [show Operators.realLebesgue = (MeasureTheory.volume : Measure ℝ) from rfl,
    restrict_Ico_eq_restrict_Ioc]
  simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq

omit [DecidableEq ι] in
theorem periodicLaw_eq_volume [Fact (0 < L.val)] :
    periodicLaw ι L = (MeasureTheory.volume : Measure (Periodic ι L)) := by
  simp only [periodicLaw, circleLaw_eq_volume]
  rfl

def character (k : ι → ℤ) : Periodic ι L → ℂ := fun x => ∏ i, fourier (k i) (x i)

def characterMap (k : ι → ℤ) : C(Periodic ι L, ℂ) where
  toFun := character ι L k
  continuous_toFun := by
    unfold character
    fun_prop

omit [DecidableEq ι] in
theorem character_neg (k : ι → ℤ) (x : Periodic ι L) :
    character ι L (-k) x = star (character ι L k x) := by
  simp [character, Pi.neg_apply]

omit [DecidableEq ι] in
theorem character_add (k m : ι → ℤ) (x : Periodic ι L) :
    character ι L (k + m) x = character ι L k x * character ι L m x := by
  simp [character, Pi.add_apply, ← Finset.prod_mul_distrib]

theorem character_single (i : ι) (x : Periodic ι L) :
    character ι L (Pi.single i 1) x = fourier 1 (x i) := by
  unfold character
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

def characterSubalgebra : StarSubalgebra ℂ C(Periodic ι L, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (characterMap ι L))
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range (characterMap ι L)) ≤
      star (Algebra.adjoin ℂ (Set.range (characterMap ι L)))
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, rfl⟩
    refine Algebra.subset_adjoin ⟨-k, ?_⟩
    ext x
    simp [characterMap, character_neg]

omit [DecidableEq ι] in
theorem characterSubalgebra_eq_span :
    (characterSubalgebra ι L).toSubalgebra.toSubmodule =
      Submodule.span ℂ (Set.range (characterMap ι L)) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine .trans (fun x => Submonoid.closure_induction (fun _ => id) ⟨0, ?_⟩ ?_) subset_span
  · ext x
    simp [characterMap, character, ContinuousMap.one_apply]
  · rintro _ _ _ _ ⟨k, rfl⟩ ⟨m, rfl⟩
    refine ⟨k + m, ?_⟩
    ext x
    exact character_add ι L k m x

theorem characterSubalgebra_separates : (characterSubalgebra ι L).SeparatesPoints := by
  classical
  letI : Fact (0 < L.val) := ⟨L.property⟩
  intro x y hxy
  rw [Ne, funext_iff, not_forall] at hxy
  obtain ⟨i, hi⟩ := hxy
  refine ⟨_, ⟨characterMap ι L (Pi.single i 1),
    Algebra.subset_adjoin ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  change character ι L (Pi.single i 1) x ≠ character ι L (Pi.single i 1) y
  rw [character_single ι L i, character_single ι L i]
  intro h
  apply hi
  apply AddCircle.injective_toCircle L.property.ne'
  apply Subtype.coe_injective
  simpa only [fourier_one] using h

theorem characterSpan_dense :
    (Submodule.span ℂ (Set.range (characterMap ι L))).topologicalClosure = ⊤ := by
  letI : Fact (0 < L.val) := ⟨L.property⟩
  letI : CompactSpace (Periodic ι L) := Pi.compactSpace
  rw [← characterSubalgebra_eq_span ι L]
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      (characterSubalgebra ι L) (characterSubalgebra_separates ι L))

def characterLp (k : ι → ℤ) : PeriodicL2 ι L := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (0 < L.val) := ⟨L.property⟩
  letI : CompactSpace (Periodic ι L) := Pi.compactSpace
  letI : IsFiniteMeasure (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  letI : Measure.WeaklyRegular (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  exact ContinuousMap.toLp 2 (periodicLaw ι L) ℂ (characterMap ι L k)

theorem characterLp_span_dense :
    (Submodule.span ℂ (Set.range (characterLp ι L))).topologicalClosure = ⊤ := by
  letI : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  letI : Fact (0 < L.val) := ⟨L.property⟩
  letI : CompactSpace (Periodic ι L) := Pi.compactSpace
  letI : IsFiniteMeasure (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  letI : Measure.WeaklyRegular (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  letI : IsFiniteMeasure (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  letI : Measure.WeaklyRegular (periodicLaw ι L) := by
    rw [periodicLaw_eq_volume ι L]
    infer_instance
  have hchar : characterLp ι L = fun k =>
      (ContinuousMap.toLp 2 (periodicLaw ι L) ℂ (characterMap ι L k)) := by
    funext k
    rfl
  rw [hchar]
  simpa only [map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp,
    Function.comp_def] using
    (ContinuousMap.toLp_denseRange ℂ (periodicLaw ι L) ℂ
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).topologicalClosure_map_submodule
        (characterSpan_dense ι L)

end SFLean.Full.W.UFK29
