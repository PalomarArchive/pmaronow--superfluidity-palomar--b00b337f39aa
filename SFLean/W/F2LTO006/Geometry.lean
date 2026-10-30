module

public import SFLean.Full.Fix2.LTOR.MassNodes
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Lean.Elab.Tactic.Omega
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.W.F2LTO006
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem measurable_box (a : R3) :
    MeasurableSet {u : R3 | ∀ c, a c-1/2 ≤ u c ∧ u c < a c+1/2} := by
  simp only [ofPred_forall]
  apply MeasurableSet.iInter
  intro c
  exact (measurableSet_le measurable_const (by fun_prop : Measurable (fun u : R3 => u c))).inter
    (measurableSet_lt (by fun_prop : Measurable (fun u : R3 => u c)) measurable_const)

theorem box_measure (a : R3) :
    euclideanLebesgue {u : R3 | ∀ c, a c-1/2 ≤ u c ∧ u c < a c+1/2} = 1 := by
  have hm := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage (measurable_box a).nullMeasurableSet
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume] at hm
  change _ = euclideanLebesgue _ at hm
  rw [← hm]
  rw [MeasureTheory.volume_pi]
  have hb : WithLp.toLp 2 ⁻¹' {u : R3 | ∀ c, a c-1/2 ≤ u c ∧ u c < a c+1/2} =
      Set.pi univ (fun c => Ico (a c-1/2) (a c+1/2)) := by ext x; simp
  rw [hb]
  change (Measure.pi (fun _ : Fin 3 => (MeasureTheory.volume : Measure ℝ)))
    (Set.pi univ (fun c => Ico (a c-1/2) (a c+1/2))) = 1
  rw [Measure.pi_pi]
  norm_num [Real.volume_Ico, show ∀ x : ℝ, x+1/2-(x-1/2) = 1 by intro x; ring]

theorem center_coordinate_bound (p : SlabParams) (hK : 2000 ≤ p.K.val)
    (v w : Cell p) (hn : v = w ∨ face p v w) (c : Fin 3) :
    |targetCenterV2 p v w c - cellCenter p v c| ≤ 1 := by
  have hKr : (2000 : ℝ) ≤ p.K.val := by exact_mod_cast hK
  have hcases : (v c).val = (w c).val ∨ (v c).val+1 = (w c).val ∨
      (w c).val+1 = (v c).val ∨
      ((v c).val = 0 ∧ (w c).val+1 = p.K.val) ∨
      ((w c).val = 0 ∧ (v c).val+1 = p.K.val) := by
    rcases hn with rfl | ⟨d, hd, he⟩
    · exact Or.inl rfl
    · by_cases hc : c = d
      · subst d
        have hv := (v c).isLt
        have hw := (w c).isLt
        unfold Nat.dist at hd
        omega
      · exact Or.inl (congrArg Fin.val (he c hc))
  have hv : (0 : ℝ) ≤ (v c).val := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ (w c).val := Nat.cast_nonneg _
  have hvK : ((v c).val : ℝ) < p.K.val := by exact_mod_cast (v c).isLt
  have hwK : ((w c).val : ℝ) < p.K.val := by exact_mod_cast (w c).isLt
  change |(if (p.K.val : ℝ)/2 < (w c).val-(v c).val then ((w c).val : ℝ)-(p.K.val : ℝ)
    else if ((w c).val : ℝ)-(v c).val < -(p.K.val : ℝ)/2 then
      ((w c).val : ℝ)+(p.K.val : ℝ) else (w c).val) - (v c).val| ≤ 1
  rcases hcases with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · have hr : ((v c).val : ℝ) = (w c).val := by exact_mod_cast h
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · have hr : ((v c).val : ℝ)+1 = (w c).val := by exact_mod_cast h
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · have hr : ((w c).val : ℝ)+1 = (v c).val := by exact_mod_cast h
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · have hr : ((w c).val : ℝ)+1 = p.K.val := by exact_mod_cast h'
    rw [h]
    norm_num only [Nat.cast_zero, sub_zero]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · have hr : ((v c).val : ℝ)+1 = p.K.val := by exact_mod_cast h'
    rw [h]
    norm_num only [Nat.cast_zero, zero_sub]
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith

theorem nearest_in_cell (p : SlabParams) (hK : 2000 ≤ p.K.val)
    (v : Cell p) (x : Torus (side p)) (hx : inCell p v x) (c : Fin 3) :
    |nearestLift p (cellCenter p v) x c - cellCenter p v c| ≤ 1/2 := by
  obtain ⟨d, hd, hxd⟩ := hx c
  have hKr : (2000 : ℝ) ≤ p.K.val := by exact_mod_cast hK
  have hd' : d ∈ Ico (-((side p).val/2)) (-((side p).val/2)+(side p).val) := by
    dsimp [side]
    constructor <;> linarith [hd.1, hd.2]
  have heq : x c - (cellCenter p v c : AddCircle (side p).val) = (d : AddCircle (side p).val) := by
    rw [hxd]
    simp [cellCenter]
  change |((cellCenter p v c + _ : ℝ) - cellCenter p v c)| ≤ _
  rw [add_sub_cancel_left]
  change |((QuotientAddGroup.equivIcoMod (side p).property (-((side p).val/2)))
    (x c - (cellCenter p v c : AddCircle (side p).val))).val| ≤ _
  rw [heq, QuotientAddGroup.equivIcoMod_coe]
  change |toIcoMod (side p).property (-((side p).val/2)) d| ≤ _
  rw [(toIcoMod_eq_self _).mpr hd', abs_le]
  constructor <;> linarith [hd.1, hd.2]

theorem norm_le_four {x : R3} (hx : ∀ c, |x c| ≤ 2) : ‖x‖ ≤ 4 := by
  have hs : ‖x‖^2 ≤ 12 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      ∑ c : Fin 3, (x c)^2 ≤ ∑ _c : Fin 3, (2 : ℝ)^2 :=
        Finset.sum_le_sum fun c _ => by
          have h := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (hx c)
          simpa only [sq_abs] using h
      _ = 12 := by norm_num
  nlinarith [norm_nonneg x]

theorem target_geometry (p : SlabParams) (hK : 2000 ≤ p.K.val)
    (v w : Cell p) (hn : v = w ∨ face p v w)
    (x : Torus (side p)) (hx : inCell p v x)
    (u : R3) (hu : u ∈ targetBoxV2 p v w) :
    u ∈ Metric.closedBall (cellCenter p v) 400 ∧
      ‖u-nearestLift p (cellCenter p v) x‖ ≤ 20 := by
  have hcu : ∀ c, |u c-cellCenter p v c| ≤ 3/2 := by
    intro c
    have hb := center_coordinate_bound p hK v w hn c
    have ht := hu c
    rw [abs_le] at hb ⊢
    constructor <;> linarith [ht.1, ht.2]
  constructor
  · rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_le_four fun c => by
      change |u c-cellCenter p v c| ≤ 2
      linarith [hcu c]).trans (by norm_num)
  · apply le_trans (norm_le_four ?_) (by norm_num)
    intro c
    change |u c-nearestLift p (cellCenter p v) x c| ≤ 2
    have ha := nearest_in_cell p hK v x hx c
    have hb := hcu c
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith

theorem heat_lower (t : Duration) (d : R3) (hd : ‖d‖ ≤ 20) :
    (4*Real.pi*t.val)^(-3/2 : ℝ)*Real.exp (-100/t.val) ≤ heatDensity t d := by
  have ht := t.property
  unfold heatDensity
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
  apply Real.exp_le_exp.mpr
  have hsq : ‖d‖^2 ≤ 400 := by nlinarith [norm_nonneg d]
  apply (le_div_iff₀ (by positivity : 0 < 4*t.val)).mpr
  have hcancel : (-100/t.val)*(4*t.val) = (-400 : ℝ) := by field_simp; ring
  rw [hcancel]
  linarith

end SFLean.Full.W.F2LTO006
