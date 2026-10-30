module

public import SFLean.W.THW045.Counts
public import SFLean.W.THW056.SpatialMeasurability
public import SFLean.W.THW061.ColorEnergy
public import SFLean.Full.Contrib.AFD.Penalty

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD38
open Thermal.Energy Thermal.Spatial

theorem distance_nonneg (g : Geometry) (x y : Point) : 0 ≤ distance g x y := by
  cases g <;> exact Real.sqrt_nonneg _

theorem distanceTo_nonneg (g : Geometry) (A : Finset Site) (x : Point) :
    0 ≤ distanceTo g A x := by
  unfold distanceTo
  split_ifs with hA
  · exact le_rfl
  · apply le_csInf
    · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hA
      exact ⟨distance g x (sitePoint v), v, hv, rfl⟩
    · rintro d ⟨v, hv, rfl⟩
      exact distance_nonneg g x (sitePoint v)

def cellSum {j : ℕ} (g : Geometry) (w : Site → ℝ) (X : Config j) : ℝ :=
  ∑' v : Site, w v * (cellCount g Finset.univ v X : ℝ) *
    ((cellCount g Finset.univ v X : ℝ)-1)

theorem cellSum_labels {j : ℕ} (g : Geometry) (w : Site → ℝ) (X : Config j) :
    cellSum g w X = ∑ i : Fin j, w (cellIndex g (X i)) *
      ((cellCount g Finset.univ (cellIndex g (X i)) X : ℝ)-1) := by
  let I := Finset.univ.image (fun i : Fin j => cellIndex g (X i))
  have hfinite : cellSum g w X = ∑ v ∈ I,
      w v * (cellCount g Finset.univ v X : ℝ) *
        ((cellCount g Finset.univ v X : ℝ)-1) := by
    apply tsum_eq_sum
    intro v hv
    rw [THW045.cellCount_eq_zero_of_not_mem_image Finset.univ X v hv]
    simp
  rw [hfinite]
  calc
    _ = ∑ v ∈ I, ∑ i ∈ Finset.univ.filter (fun i : Fin j => cellIndex g (X i) = v),
        w v * ((cellCount g Finset.univ v X : ℝ)-1) := by
      simp only [Finset.sum_const, nsmul_eq_mul, cellCount]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ = ∑ v ∈ I, ∑ i ∈ Finset.univ.filter (fun i : Fin j => cellIndex g (X i) = v),
        w (cellIndex g (X i)) * ((cellCount g Finset.univ (cellIndex g (X i)) X : ℝ)-1) := by
      apply Finset.sum_congr rfl
      intro v hv
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_image_of_mem _ hi) _

theorem cellSum_nonneg {j : ℕ} (g : Geometry) (w : Site → ℝ)
    (hw : ∀ v, 0 ≤ w v) (X : Config j) : 0 ≤ cellSum g w X := by
  rw [cellSum_labels]
  apply Finset.sum_nonneg
  intro i _
  apply mul_nonneg (hw _)
  have hh := THW045.cellCount_pos_of_mem g Finset.univ X (Finset.mem_univ i)
  have hh' : (1 : ℝ) ≤ cellCount g Finset.univ (cellIndex g (X i)) X := by
    exact_mod_cast hh
  linarith

theorem cellSum_le {j : ℕ} (g : Geometry) (w : Site → ℝ)
    (hw : ∀ v, w v ≤ 1) (X : Config j) : cellSum g w X ≤ (j : ℝ)^2 := by
  rw [cellSum_labels]
  calc
    _ ≤ ∑ _i : Fin j, (j : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hh := THW045.cellCount_pos_of_mem g Finset.univ X (Finset.mem_univ i)
      have hh' : (1 : ℝ) ≤ cellCount g Finset.univ (cellIndex g (X i)) X := by
        exact_mod_cast hh
      have hc : (cellCount g Finset.univ (cellIndex g (X i)) X : ℝ) ≤ j := by
        have hnat : cellCount g Finset.univ (cellIndex g (X i)) X ≤ j := by
          simpa using THW045.cellCount_le_card g Finset.univ (cellIndex g (X i)) X
        exact_mod_cast hnat
      nlinarith [hw (cellIndex g (X i))]
    _ = _ := by simp [sq]

theorem cellSum_measurable {α : Type*} [MeasurableSpace α] (g : Geometry)
    {j : ℕ} (w : α → Site → ℝ) (X : α → Config j)
    (hw : ∀ v, Measurable (fun z => w z v)) (hX : Measurable X) :
    Measurable (fun z => cellSum g (w z) (X z)) := by
  unfold cellSum
  apply Measurable.tsum
  intro v
  have hc : Measurable (fun z => (cellCount g Finset.univ v (X z) : ℝ)) :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (THW056.measurable_cellCount g Finset.univ v)).comp hX
  exact ((hw v).mul hc).mul (hc.sub_const 1)

theorem integrable_cellSum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (g : Geometry) {j : ℕ} (w : α → Site → ℝ)
    (X : α → Config j) (hw : ∀ v, Measurable (fun z => w z v))
    (hX : Measurable X) (hbound : ∀ z v, 0 ≤ w z v ∧ w z v ≤ 1) :
    Integrable (fun z => cellSum g (w z) (X z)) μ := by
  apply (integrable_const ((j : ℝ)^2)).mono'
    (cellSum_measurable g w X hw hX).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (cellSum_nonneg g _ (fun v => (hbound z v).1) _)]
  exact cellSum_le g _ (fun v => (hbound z v).2) _

end SFLean.Full.W.AFD38
