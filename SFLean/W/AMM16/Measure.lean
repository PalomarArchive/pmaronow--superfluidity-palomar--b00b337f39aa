module

public import SFLean.W.AMM16.Geometry
public import SFLean.W.PATH028.Haar
public import SFLean.W.PATH030.StartLaw
public import Mathlib.MeasureTheory.Group.AddCircle

@[expose] public section

noncomputable section
open Classical Set MeasureTheory
open scoped BigOperators ENNReal

namespace SFLean.Full.W.AMM16
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem container_evaluation (U : Set R3) :
    MeasurePreserving (fun X : Start 1 => X 0) (positionLaw (.container U) 1)
      euclideanLebesgue := measurePreserving_piUnique _

theorem torus_evaluation (L : Length) :
    MeasurePreserving (fun X : Start 1 => X 0) (positionLaw (.torus L) 1)
      (euclideanLebesgue.restrict {x | ∀ c, x c ∈ Ico 0 L.val}) := by
  change MeasurePreserving _ (startLaw 1 L) _
  rw [SFLean.Full.W.PATH030.startLaw_pi]
  exact measurePreserving_piUnique _

def coordinateCell (v : Site) : Set (Fin 3 → ℝ) :=
  univ.pi (fun c => Ico ((v c : ℝ)-1/2) ((v c : ℝ)+1/2))

theorem coordinateCell_measurable (v : Site) : MeasurableSet (coordinateCell v) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem coordinateCell_mass (v : Site) :
    (Measure.pi (fun _ : Fin 3 => (MeasureTheory.volume : Measure ℝ)))
      (coordinateCell v) = 1 := by
  rw [coordinateCell, Measure.pi_pi]
  simp [Real.volume_Ico]
  norm_num

theorem container_cell_mass (U : Set R3) (v : Site) :
    (positionLaw (.container U) 1) {X | inCell (.container U) v (X 0)} = 1 := by
  have hc : MeasurePreserving (WithLp.ofLp : R3 → Fin 3 → ℝ)
      euclideanLebesgue (Measure.pi (fun _ : Fin 3 => (MeasureTheory.volume : Measure ℝ))) := by
    simpa only [euclideanLebesgue, OrthonormalBasis.addHaar_eq_volume, ← volume_pi] using
      PiLp.volume_preserving_ofLp (Fin 3)
  have he : {X : Start 1 | inCell (.container U) v (X 0)} =
      (fun X : Start 1 => WithLp.ofLp (X 0)) ⁻¹' coordinateCell v := by
    ext X
    simp only [inCell, coordinateCell, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ico]
    exact forall_congr' fun c => by constructor <;> intro h <;>
      constructor <;> linarith [h.1, h.2]
  rw [he]
  exact ((hc.comp (container_evaluation U)).measure_preimage
    (coordinateCell_measurable v).nullMeasurableSet).trans (coordinateCell_mass v)

def torusCellBox (L : Length) (v : Site) : Set (Torus L) :=
  univ.pi (fun c => Metric.closedBall ((v c : ℝ) : AddCircle L.val) (1/2))

theorem torusCellBox_measurable (L : Length) (v : Site) :
    MeasurableSet (torusCellBox L v) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_closedBall)

theorem torusCellBox_mass (L : Length) (v : Site) :
    (Measure.pi (fun _ : Fin 3 => SFLean.Full.W.PATH028.circleLebesgue L))
      (torusCellBox L v) ≤ 1 := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  change (Measure.pi (fun _ : Fin 3 => (MeasureTheory.volume : Measure (AddCircle L.val))))
    (torusCellBox L v) ≤ 1
  rw [torusCellBox, Measure.pi_pi]
  simp only [AddCircle.volume_closedBall]
  norm_num
  exact pow_le_one₀ (by positivity) (min_le_right _ _)

theorem torus_cell_subset (L : Length) (v : Site) (x : R3)
    (hx : inCell (.torus L) v x) : project L x ∈ torusCellBox L v := by
  apply mem_univ_pi.mpr
  intro c
  let d := QuotientAddGroup.equivIcoMod L.property (-L.val/2)
    ((x c-(v c : ℝ) : ℝ) : AddCircle L.val)
  have he : ((d.val : ℝ) : AddCircle L.val) =
      ((x c-(v c : ℝ) : ℝ) : AddCircle L.val) :=
    (QuotientAddGroup.equivIcoMod L.property (-L.val/2)).symm_apply_apply _
  have hd : |d.val| ≤ (1/2 : ℝ) := by
    apply abs_le.mpr
    exact ⟨by simpa only [neg_div] using (hx c).1, (hx c).2.le⟩
  change dist ((x c : ℝ) : AddCircle L.val) ((v c : ℝ) : AddCircle L.val) ≤ 1/2
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← he]
  exact (show ‖(d.val : AddCircle L.val)‖ ≤ |d.val| from
    QuotientAddGroup.norm_mk_le_norm).trans hd

theorem torus_cell_mass (L : Length) (v : Site) :
    (positionLaw (.torus L) 1) {X | inCell (.torus L) v (X 0)} ≤ 1 := by
  calc
    _ ≤ (positionLaw (.torus L) 1)
        ((fun X : Start 1 => project L (X 0)) ⁻¹' torusCellBox L v) :=
      measure_mono (fun _ h => torus_cell_subset L v _ h)
    _ = _ := ((SFLean.Full.W.PATH028.project_preserving L).comp (torus_evaluation L)).measure_preimage
      (torusCellBox_measurable L v).nullMeasurableSet
    _ ≤ 1 := torusCellBox_mass L v

theorem cell_mass_le_one (g : Geometry) (v : Site) :
    (positionLaw g 1) {X | inCell g v (X 0)} ≤ 1 := by
  cases g with
  | container U => exact (container_cell_mass U v).le
  | torus L => exact torus_cell_mass L v

end SFLean.Full.W.AMM16
