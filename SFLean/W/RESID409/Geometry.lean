module

public import SFLean.Full.Contrib.RESID409.Residuals
public import SFLean.W.PATH013.Domains
public import SFLean.W.PATH028.Haar
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

noncomputable section
open Set MeasureTheory

namespace SFLean.Full.W.RESID409
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Contrib.RESID409
open SFLean.Full.Thermal.Energy

theorem labelled_law (q : SUPT.Job) (J : ℕ) :
    let R := SUPT.torusCharts (SUPT.length q)
    (labelledGeometry q J).law =
      (Measure.pi (fun _ : Fin J => (Fix2.SAND.flatLaw 3).restrict R.cell)).map
        (fun y => fun i => R.project (y i)) := by
  let : Fact (0 < (SUPT.length q).val) := ⟨(SUPT.length q).property⟩
  have hp := measurePreserving_pi
    (fun _ : Fin J => Defs.Paths.euclideanLebesgue.restrict
      {x : Defs.Paths.R3 | ∀ c, x c ∈ Ico 0 (SUPT.length q).val})
    (fun _ : Fin J => Measure.pi (fun _ : Fin 3 => PATH028.circleLebesgue (SUPT.length q)))
    (fun _ => PATH028.project_preserving (SUPT.length q))
  change THW003.quotientLaw J (SUPT.length q) = _
  rw [THW003.quotientLaw, MeasureTheory.volume_pi]
  convert hp.map_eq.symm using 1
  rfl

theorem labelled_deck_isometry : LabelledDeckIsometryStatement := by
  intro q
  dsimp only
  intro u v huv
  refine ⟨IsometryEquiv.addRight (v - u), ?_, ?_⟩
  · change u + (v - u) = v
    abel
  · intro z
    ext c
    change ((z c + (v c - u c) : ℝ) : AddCircle (SUPT.length q).val) = (z c : AddCircle (SUPT.length q).val)
    have he : (u c : AddCircle (SUPT.length q).val) = (v c : AddCircle (SUPT.length q).val) :=
      congrFun huv c
    rw [AddCircle.coe_add, AddCircle.coe_sub, ← he, sub_self, add_zero]

theorem labelled_geometric_realization (hlocal : LabelledLocalChartStatement)
    (q : SUPT.Job) (J : ℕ) :
    Fix2.SAND.GeometricRealization (labelledGeometry q J) (SUPT.torusCharts (SUPT.length q)) := by
  let : Fact (0 < (SUPT.length q).val) := ⟨(SUPT.length q).property⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hlocal q, labelled_deck_isometry q, labelled_law q J,
    isOpen_univ, fun n => Fin.elim0 n, ?_, ?_⟩
  · change Measurable (Defs.Paths.project (SUPT.length q))
    exact (PATH028.project_preserving (SUPT.length q)).measurable
  · change Measurable (fun x => Defs.Paths.representative 1 (SUPT.length q) (fun _ => x) 0)
    exact (measurable_pi_apply 0).comp ((PATH012.measurable_representative 1
      (SUPT.length q)).comp (measurable_pi_iff.mpr fun _ => measurable_id))
  · change MeasurableSet {x : Defs.Paths.R3 | ∀ c, x c ∈ Ico 0 (SUPT.length q).val}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun c => (by fun_prop : Measurable (fun x : Defs.Paths.R3 => x c)) measurableSet_Ico
  · intro x
    constructor
    · intro c
      change (QuotientAddGroup.equivIcoMod (SUPT.length q).property 0 (x c)).val ∈ _
      simpa using (QuotientAddGroup.equivIcoMod (SUPT.length q).property 0 (x c)).property
    · ext c
      exact AddCircle.coe_equivIco
  · intro y hy
    ext c
    change (AddCircle.equivIco (SUPT.length q).val 0
      ((y c : ℝ) : AddCircle (SUPT.length q).val)).val = y c
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (by simpa using hy c))
  · change IsOpen {xy : Defs.Paths.Torus (SUPT.length q) × Defs.Paths.Torus (SUPT.length q) |
        radius (energy q) < Defs.Paths.torusDistance (SUPT.length q) xy.1 xy.2}
    apply isOpen_lt continuous_const
    unfold Defs.Paths.torusDistance
    fun_prop
  · change IsCompact (closure ((univ : Set (Defs.Paths.Torus (SUPT.length q))) ∪
      ⋃ n : Fin 0, Fin.elim0 n))
    simpa using (isCompact_univ : IsCompact (univ : Set (Defs.Paths.Torus (SUPT.length q))))

end SFLean.Full.W.RESID409
