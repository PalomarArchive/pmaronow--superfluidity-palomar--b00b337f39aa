module

public import SFLean.W.LNX015.Transfer

@[expose] public section

/- The seven target cells and transfer of the midpoint success mass. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.W.LNX015
open SFLean.Full.NCRI

def pointCell (v : Cell) : Set OAI.HardSphere.GaussianPacking.Point :=
  Set.pi univ (fun c => Ico ((v c : ℝ)-1/2) ((v c : ℝ)+1/2))

lemma pointCell_measurable (v : Cell) : MeasurableSet (pointCell v) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Ico)

lemma preimage_pointCell (v : Cell) : toPoint ⁻¹' pointCell v = cell v := by
  ext x
  simp only [mem_preimage, pointCell, Set.mem_univ_pi, cell, mem_setOf_eq, mem_Ico, toPoint]
  constructor <;> intro h c <;> specialize h c <;> constructor <;> linarith [h.1, h.2]

lemma pointCell_mass (v : Cell) : pointLebesgue (pointCell v) = 1 := by
  norm_num [pointLebesgue, pointCell, Measure.pi_pi]

lemma toPoint_measurable : Measurable toPoint := by unfold toPoint; fun_prop

lemma cell_measurable (v : Cell) : MeasurableSet (cell v) := by
  rw [←preimage_pointCell]
  exact (pointCell_measurable v).preimage toPoint_measurable

lemma cell_mass (v : Cell) : leb (cell v) = 1 := by
  rw [←preimage_pointCell, ←Measure.map_apply toPoint_measurable (pointCell_measurable v),
    leb_map_toPoint, pointCell_mass]

lemma mem_pointCell {v : Cell} {u : R3} (hu : u ∈ cell v) : toPoint u ∈ pointCell v := by
  change u ∈ toPoint ⁻¹' pointCell v
  rwa [preimage_pointCell]

def targetCells (v : Cell) : Fin 7 → Cell :=
  ![v, (fun j => v j + if j = 0 then 1 else 0), (fun j => v j - if j = 0 then 1 else 0),
    (fun j => v j + if j = 1 then 1 else 0), (fun j => v j - if j = 1 then 1 else 0),
    (fun j => v j + if j = 2 then 1 else 0), (fun j => v j - if j = 2 then 1 else 0)]

lemma target_iff_enumerated (v w : Cell) : target v w ↔ ∃ j : Fin 7, targetCells v j = w := by
  simp [target, targetCells, Fin.exists_fin_succ, eq_comm] <;> tauto

lemma pointCell_near (v w : Cell) (htarget : target v w)
    (u : OAI.HardSphere.GaussianPacking.Point) (hu : u ∈ pointCell w) :
    ‖u-toPoint (center v)‖ ≤ 3 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr
  intro c
  have huw : |u c-(w c : ℝ)| ≤ 1/2 := by
    have hc := hu c (mem_univ c)
    rw [abs_le]
    constructor <;> linarith [hc.1, hc.2]
  have hwv : |(w c : ℝ)-(v c : ℝ)| ≤ 1 := by
    rcases htarget with rfl | ⟨j, rfl | rfl⟩
    · simp
    · by_cases hc : c = j <;> simp [hc]
    · by_cases hc : c = j <;> simp [hc]
  have hd := abs_sub_le (u c) (w c : ℝ) (v c : ℝ)
  change |u c-(v c : ℝ)| ≤ 3
  linarith

lemma donor_useful_implies_useful (s : Spatial) (D α t : ℝ) (L : Length) (hL : 50 < L.val)
    (hm : 0 < meshCount D α t) (hr : 0 < α/D)
    (hR : D^(1/12 : ℝ)*(α/D) < L.val/2) (hS : closeScale s D/8 < L.val/2)
    (w : Time) (hw : OAI.HardSphere.Wiener.prefixTime OAI.HardSphere.Bridge.midpointTime w =
      clampTime (D⁻¹/(2*t)))
    {N : ℕ} (v : Cell) (x : ConfigurationPath N) (i : Fin N)
    (hgood : OAI.HardSphere.Bridge.StrongExcept ⌈t/(α/D)^2⌉₊ t (α/D)
      (D^(1/12 : ℝ)) s.Creg (closeScale s D/8) w
      (toPoint (x 0 i)) (toPoint (x 1 i)) (toPoint (center v))
      (fun j => projectPath L (particle x j)) i (fun j => pointCell (targetCells v j))) :
    useful s D α t v x i := by
  intro v' hv'
  obtain ⟨j, hj⟩ := (target_iff_enumerated v v').mp hv'
  let E := OAI.HardSphere.Bridge.SuccessExcept ⌈t/(α/D)^2⌉₊ (α/D)
    (D^(1/12 : ℝ)) s.Creg (closeScale s D/8) w (toPoint (center v))
    (fun k => projectPath L (particle x k)) i
  have hE : MeasurableSet E := OAI.HardSphere.Bridge.successExcept_measurable ..
  let G := {u | ENNReal.ofReal (9/10 : ℝ) ≤
    OAI.HardSphere.Bridge.trialKernel t (toPoint (x 0 i)) (toPoint (x 1 i)) u E}
  have hG : MeasurableSet G := measurableSet_le measurable_const
    ((OAI.HardSphere.Bridge.trialKernel t (toPoint (x 0 i)) (toPoint (x 1 i))).measurable_coe hE)
  have hg := hgood j
  change ENNReal.ofReal (99/100 : ℝ) ≤ (pointLebesgue.restrict (pointCell (targetCells v j))) G at hg
  rw [hj, ←leb_map_toPoint, Measure.restrict_map toPoint_measurable (pointCell_measurable v'),
    preimage_pointCell, Measure.map_apply toPoint_measurable hG,
    Measure.restrict_apply' (cell_measurable v')] at hg
  apply hg.trans
  apply measure_mono
  intro u hu
  refine ⟨hu.2, hu.1.trans ?_⟩
  rw [←trial_map_toPoint, Measure.map_apply toPointPath_continuous.measurable hE]
  exact measure_mono (donor_success_subset s D α t L hL hm hr hR hS w hw v x i)

end SFLean.Full.W.LNX015
