module

public import SFLean.Full.NCRI.GeometryEasy
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LNX021
open SFLean.Full.NCRI

lemma cell_eq_coordinate_preimage (v : Cell) :
    cell v = (WithLp.ofLp : R3 → Fin 3 → ℝ) ⁻¹'
      (Set.univ.pi (fun c => Ico ((v c : ℝ) - 1/2) ((v c : ℝ) + 1/2))) := by
  ext x
  simp only [cell, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico]
  exact forall_congr' fun c => by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma cell_measurable (v : Cell) : MeasurableSet (cell v) := by
  change MeasurableSet {x : R3 | ∀ c, x c - (v c : ℝ) ∈ Ico (-1/2 : ℝ) (1/2)}
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro c
  exact measurableSet_Ico.preimage (by fun_prop)

lemma cell_measure (v : Cell) : leb (cell v) = 1 := by
  have hmp : MeasurePreserving (WithLp.ofLp : R3 → Fin 3 → ℝ) leb
      (Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))) := by
    simpa only [leb, SFLean.Full.Defs.Paths.euclideanLebesgue,
      OrthonormalBasis.addHaar_eq_volume, MeasureTheory.volume_pi] using
      (PiLp.volume_preserving_ofLp (ι := Fin 3))
  rw [cell_eq_coordinate_preimage]
  rw [hmp.measure_preimage (MeasurableSet.univ_pi fun _ => measurableSet_Ico).nullMeasurableSet]
  rw [Measure.pi_pi]
  norm_num [Real.volume_Ico]

lemma cell_radius (v : Cell) {x : R3} (hx : x ∈ cell v) :
    dist x (center v) ≤ Real.sqrt 3/2 := by
  have hcoord : ∀ c : Fin 3, (x c - (v c : ℝ)) ^ 2 ≤ (1/2 : ℝ)^2 := by
    intro c
    have hc := hx c
    change -1/2 ≤ x c - (v c : ℝ) ∧ x c - (v c : ℝ) < 1/2 at hc
    nlinarith [sq_nonneg (x c - (v c : ℝ) - 1/2),
      mul_nonneg (by linarith : 0 ≤ x c - (v c : ℝ) + 1/2)
        (by linarith : 0 ≤ 1/2 - (x c - (v c : ℝ)))]
  have hsq : ‖x - center v‖ ^ 2 ≤ (3 : ℝ)/4 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hs := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Fin 3))) => hcoord c)
    norm_num [NCRI.center] at hs ⊢
    exact hs
  rw [dist_eq_norm]
  have hsqrt : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  nlinarith [norm_nonneg (x - center v)]

lemma cells_disjoint (v w : Cell) (hvw : v ≠ w) : Disjoint (cell v) (cell w) := by
  apply Set.disjoint_left.mpr
  intro x hxv hxw
  apply hvw
  funext c
  have hv := hxv c
  have hw := hxw c
  change -1/2 ≤ x c - (v c : ℝ) ∧ x c - (v c : ℝ) < 1/2 at hv
  change -1/2 ≤ x c - (w c : ℝ) ∧ x c - (w c : ℝ) < 1/2 at hw
  have hlt : (v c : ℝ) < (w c : ℝ) + 1 := by linarith
  have hgt : (w c : ℝ) < (v c : ℝ) + 1 := by linarith
  have hvw' : v c < w c + 1 := by exact_mod_cast hlt
  have hwv' : w c < v c + 1 := by exact_mod_cast hgt
  omega

theorem CellGeometryStatement_holds : SFLean.Full.NCRI.CellGeometryStatement := by
  exact ⟨fun v => ⟨cell_measurable v, cell_measure v, fun _ hx => cell_radius v hx⟩,
    cells_disjoint⟩

lemma cell_subset_of_interior {U : Set R3} {R : ℝ} {v : Cell}
    (hv : interior U R v) (hR : Real.sqrt 3/2 < R) : cell v ⊆ U := by
  intro x hx
  exact interior_closedBall hv hR (Metric.mem_closedBall.mpr (cell_radius v hx))

theorem InteriorCountStatement_holds : SFLean.Full.NCRI.InteriorCountStatement := by
  intro U hU R hR A hA
  have hradius : Real.sqrt 3/2 < R := by
    have hs : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  have hsub : (⋃ v ∈ A, cell v) ⊆ U := by
    intro x hx
    obtain ⟨v, hv, hx⟩ := Set.mem_iUnion₂.mp hx
    exact cell_subset_of_interior (hA v hv) hradius hx
  have hd : Set.PairwiseDisjoint (A : Set Cell) cell := by
    intro v _ w _ hvw
    exact cells_disjoint v w hvw
  have hm : leb (⋃ v ∈ A, cell v) = (A.card : ℝ≥0∞) := by
    rw [measure_biUnion_finset hd (fun v _ => cell_measurable v)]
    simp [cell_measure]
  have hle : (A.card : ℝ≥0∞) ≤ leb U := by
    rw [← hm]
    exact measure_mono hsub
  have hfinite : leb U ≠ ⊤ := (container_volume U hU).2.1
  have hreal := ENNReal.toReal_mono hfinite hle
  simpa [size] using hreal

end SFLean.Full.W.LNX021
