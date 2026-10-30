module

public import SFLean.Full.Torus.Events
public import SFLean.Full.Fix2.LTOR.Spatial

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Fix2.LTOR
open SFLean.Full.Defs.Paths SFLean.Full.Torus

def TorusSupplyStatementV2 (sc : SFLean.Skeleton.Spatial) : Prop :=
  SpatialLocalConditionsV2 sc ∧
  ∀ b ∈ Ioo (0 : ℝ) 1, ∃ H > 0, ∃ tbar ∈ Ioc (0 : ℝ) 1,
    ∀ t ∈ Ioc (0 : ℝ) tbar, ∃ D0 > 2, TorusJointAt sc b H t D0

theorem supply_local_conditions_v2 (sc : SFLean.Skeleton.Spatial)
    (h : TorusSupplyStatementV2 sc) : SpatialLocalConditionsV2 sc := h.1

def pMinusV2 (p : SlabParams) (E : Exposed p) (i : Row p) (u : R3) : ℝ≥0∞ :=
  (normalizedHalfBridge p (nearestLift p (cellCenter p (anchor p E i)) (E.1.1 i)) u)
    {b | minusSuccess p E i (minusExtension p b)}

def pPlusV2 (p : SlabParams) (E : Exposed p) (j : Row p) (u : R3) : ℝ≥0∞ :=
  if ‖nearestLift p u (E.1.2 j)-u‖ ≤ 20 then
    (normalizedHalfBridge p u (nearestLift p u (E.1.2 j)))
      {b | plusSuccess p E j (plusExtension p b)} else 0
/-- Definition 9.7 (`def:slab-access`), every one of seven unit target cells. -/

def accessibleV2 (p : SlabParams) (E : Exposed p) (i j : Row p) : Prop :=
  ∀ w ∈ targets p (anchor p E i),
    ENNReal.ofReal (0.99 : ℝ) ≤ (euclideanLebesgue.restrict (targetBoxV2 p (anchor p E i) w))
      {u | ENNReal.ofReal (0.9 : ℝ) ≤ pMinusV2 p E i u * pPlusV2 p E j u}

def accessibleCountV2 (p : SlabParams) (z : Marked p) (a : ℕ) (v : Cell p) : ℕ :=
  ((groupRows p z.2 a v).filter (fun i => accessibleV2 p (expose p z) i (z.1.2.1.val i))).card

def vulnerableV2 (p : SlabParams) (mst a : ℕ) (z : Marked p) : Finset (Cell p) :=
  Finset.univ.filter (fun v => accessibleCountV2 p z a v < mst+2)

def badV2 (p : SlabParams) (mst a : ℕ) (z : Marked p) : Finset (Cell p) :=
  Finset.univ.filter (fun v => accessibleCountV2 p z a v < mst)

/-- The single shared spatial witness is selected with its actual supply estimate. -/
def SharedSpatialSupplyStatementV2 : Prop :=
  ∃ sc : SFLean.Skeleton.Spatial, TorusSupplyStatementV2 sc

end SFLean.Full.Fix2.LTOR
