module

public import SFLean.Full.Torus.Vocabulary
public import SFLean.Full.ThermalLocal.Trials

@[expose] public section

/-! Numerical local requirements and source-relative Euclidean cell representatives. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

/-- These local requirements do not assert the thermal estimates. -/
def SpatialLocalConditionsV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  sc.Basic ∧ sc.ℓ ≤ 1 ∧ SFLean.Full.ThermalLocal.regularityThreshold ≤ sc.Creg

/-- The representative of the target center in the chart centered at the source. -/
def targetCenterV2 (p : SlabParams) (v w : Cell p) : R3 :=
  WithLp.toLp 2 (fun c =>
    if (p.K.val : ℝ)/2 < (w c).val-(v c).val then (w c).val-(p.K.val : ℝ)
    else if ((w c).val : ℝ)-(v c).val < -(p.K.val : ℝ)/2 then
      (w c).val+(p.K.val : ℝ) else (w c).val)

/-- The unit target box uses the same chart as the source endpoint. -/
def targetBoxV2 (p : SlabParams) (v w : Cell p) : Set R3 :=
  {u | ∀ c, targetCenterV2 p v w c-1/2 ≤ u c ∧ u c < targetCenterV2 p v w c+1/2}

theorem spatial_basic_v2 {sc : SFLean.Skeleton.Spatial} (h : SpatialLocalConditionsV2 sc) :
    sc.Basic := h.1

theorem targetCenter_self_v2 (p : SlabParams) (v : Cell p) :
    targetCenterV2 p v v = cellCenter p v := by
  have hK : (0 : ℝ) < p.K.val := Nat.cast_pos.mpr p.K.property
  ext c
  simp [targetCenterV2, cellCenter, show ¬ (p.K.val : ℝ)/2 < 0 by linarith,
    show ¬ (0 : ℝ) < -(p.K.val : ℝ)/2 by linarith]

theorem targetBox_self_v2 (p : SlabParams) (v : Cell p) :
    targetBoxV2 p v v = cellBox p v := by
  simp only [targetBoxV2, targetCenter_self_v2, cellBox]

theorem targetCenter_projects_v2 (p : SlabParams) (v w : Cell p) :
    project (side p) (targetCenterV2 p v w) = project (side p) (cellCenter p w) := by
  funext c
  dsimp [project, targetCenterV2, cellCenter]
  split_ifs <;> simp [side, AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_period]

theorem targetCenter_wrap_v2 (p : SlabParams) (hK : 3 ≤ p.K.val)
    (v w : Cell p) (c : Fin 3) (hv : (v c).val = 0) (hw : (w c).val+1 = p.K.val) :
    targetCenterV2 p v w c = -1 := by
  have hKr : (3 : ℝ) ≤ p.K.val := by exact_mod_cast hK
  have hwr : ((w c).val : ℝ) = (p.K.val : ℝ)-1 := by
    have he : ((w c).val : ℝ)+1 = p.K.val := by exact_mod_cast hw
    linarith
  have hlt : (p.K.val : ℝ)/2 < (w c).val-(v c).val := by
    rw [hv,hwr]
    norm_num
    linarith
  change (if (p.K.val : ℝ)/2 < (w c).val-(v c).val then _ else _) = -1
  rw [if_pos hlt,hwr]
  ring

end SFLean.Full.Fix2.LTOR
