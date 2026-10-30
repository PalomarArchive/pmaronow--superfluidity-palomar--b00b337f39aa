module

public import SFLean.W.F2LTO010.TrialLaw
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2LTO010
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

theorem targetBox_measurable (p : SlabParams) (v w : Cell p) :
    MeasurableSet (targetBoxV2 p v w) := by
  unfold targetBoxV2
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro c
  have hc : Measurable (fun u : R3 => u c) :=
    (show Continuous (fun u : R3 => u c) by fun_prop).measurable
  exact (measurableSet_le measurable_const hc).inter
    (measurableSet_lt hc measurable_const)

theorem targetBox_mass (p : SlabParams) (v w : Cell p) :
    euclideanLebesgue (targetBoxV2 p v w) = 1 := by
  have hm := (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
    (targetBox_measurable p v w).nullMeasurableSet
  rw [euclideanLebesgue, (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume, ←hm]
  have he : (WithLp.toLp 2) ⁻¹' targetBoxV2 p v w =
      Set.pi Set.univ (fun c => Ico (targetCenterV2 p v w c-1/2)
        (targetCenterV2 p v w c+1/2)) := by
    ext u
    simp [targetBoxV2]
  rw [he, Real.volume_pi_Ico]
  have hd (c : Fin 3) :
      (targetCenterV2 p v w c+1/2)-(targetCenterV2 p v w c-1/2) = 1 := by ring
  simp only [hd, ENNReal.ofReal_one, Finset.prod_const_one]

theorem nearestLift_coord_abs (p : SlabParams) (v : R3) (x : Torus (side p)) (c : Fin 3) :
    |nearestLift p v x c-v c| = dist (x c) (project (side p) v c) := by
  letI : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have he : -(side p).val/2 = -((side p).val/2) := by ring
  have h := OAI.HardSphere.Bridge.nearestLift_coord (side p) (fun j => v j) x c
  simp only [OAI.HardSphere.Bridge.nearestLift, AddCircle.equivIco] at h
  rw [he] at h
  simpa [SFLean.Full.Torus.nearestLift, project, OAI.HardSphere.Bridge.projectPoint] using h

theorem nearestLift_norm (p : SlabParams) (v : R3) (x : Torus (side p)) :
    ‖nearestLift p v x-v‖ = torusDistance (side p) x (project (side p) v) := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, PiLp.sub_apply,
    nearestLift_coord_abs, torusDistance]

theorem source_start_bound (p : SlabParams) (s : SlabSample p) (v : Cell p) (i : Row p)
    (hi : sourceEligible p s v i) :
    ‖nearestLift p (cellCenter p v) (s.1.1 i)-cellCenter p v‖ ≤ 3 := by
  rw [nearestLift_norm]
  have hb (c : Fin 3) : dist (s.1.1 i c) (project (side p) (cellCenter p v) c) ≤ 1/2 := by
    obtain ⟨u,hu,hx⟩ := hi.1 c
    change dist (s.1.1 i c) (((v c).val : ℝ) : AddCircle (side p).val) ≤ 1/2
    rw [hx, dist_eq_norm, ←AddCircle.coe_sub]
    simp only [add_sub_cancel_left]
    exact (QuotientAddGroup.norm_mk_le_norm (m := u)).trans
      (by rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hu.1,hu.2.le⟩)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  calc
    _ ≤ ∑ _c : Fin 3, (1/2 : ℝ)^2 := Finset.sum_le_sum
      (fun c _ => pow_le_pow_left₀ dist_nonneg (hb c) 2)
    _ ≤ (3 : ℝ)^2 := by norm_num

theorem source_end_bound (p : SlabParams) (s : SlabSample p) (v : Cell p) (i : Row p)
    (hi : sourceEligible p s v i) :
    ‖nearestLift p (cellCenter p v) (s.1.2 (s.2.1.val i))-cellCenter p v‖ ≤ 3 := by
  rw [nearestLift_norm]
  exact hi.2.1

theorem adjacent_values (K a b : ℕ) (ha : a < K) (hb : b < K)
    (h : min (Nat.dist a b) (K-Nat.dist a b) = 1) :
    b = a+1 ∨ a = b+1 ∨ (a = 0 ∧ b+1 = K) ∨ (b = 0 ∧ a+1 = K) := by
  by_cases hab : a ≤ b
  · rw [Nat.dist_eq_sub_of_le hab] at h
    omega
  · rw [Nat.dist_comm, Nat.dist_eq_sub_of_le (by omega : b ≤ a)] at h
    omega

theorem targetCenter_coord_bound (p : SlabParams) (hK : 3 ≤ p.K.val) (v w : Cell p)
    (hw : w ∈ targets p v) (c : Fin 3) : |targetCenterV2 p v w c-cellCenter p v c| ≤ 1 := by
  classical
  have hKr : (3 : ℝ) ≤ p.K.val := by exact_mod_cast hK
  have hcoord : (w c).val = (v c).val ∨
      (w c).val = (v c).val+1 ∨ (v c).val = (w c).val+1 ∨
      ((v c).val = 0 ∧ (w c).val+1 = p.K.val) ∨
      ((w c).val = 0 ∧ (v c).val+1 = p.K.val) := by
    rcases (Finset.mem_filter.mp hw).2 with rfl | ⟨d,hd,hrest⟩
    · exact Or.inl rfl
    · by_cases he : c = d
      · subst d
        exact Or.inr (adjacent_values p.K.val _ _ (v c).isLt (w c).isLt hd)
      · exact Or.inl (congrArg Fin.val (hrest c he).symm)
  change |(if (p.K.val : ℝ)/2 < (w c).val-(v c).val then (w c).val-(p.K.val : ℝ)
    else if ((w c).val : ℝ)-(v c).val < -(p.K.val : ℝ)/2 then
      (w c).val+(p.K.val : ℝ) else (w c).val)-(v c).val| ≤ 1
  rcases hcoord with he | he | he | ⟨hz,he⟩ | ⟨hz,he⟩
  · have he' : ((w c).val : ℝ) = (v c).val := by exact_mod_cast he
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  · have he' : ((w c).val : ℝ) = (v c).val+1 := by exact_mod_cast he
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  · have he' : ((v c).val : ℝ) = (w c).val+1 := by exact_mod_cast he
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  · have he' : ((w c).val : ℝ)+1 = p.K.val := by exact_mod_cast he
    have hz' : ((v c).val : ℝ) = 0 := by exact_mod_cast hz
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  · have he' : ((v c).val : ℝ)+1 = p.K.val := by exact_mod_cast he
    have hz' : ((w c).val : ℝ) = 0 := by exact_mod_cast hz
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem targetBox_bound (p : SlabParams) (hK : 3 ≤ p.K.val) (v w : Cell p)
    (hw : w ∈ targets p v) (u : R3) (hu : u ∈ targetBoxV2 p v w) :
    ‖u-cellCenter p v‖ ≤ 3 := by
  have hb (c : Fin 3) : |u c-cellCenter p v c| ≤ 3/2 := by
    have ht := abs_le.mp (targetCenter_coord_bound p hK v w hw c)
    exact abs_le.mpr ⟨by linarith [(hu c).1],by linarith [(hu c).2]⟩
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  calc
    _ ≤ ∑ _c : Fin 3, (3/2 : ℝ)^2 := Finset.sum_le_sum (fun c _ => by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
        pow_le_pow_left₀ (abs_nonneg _) (hb c) 2)
    _ ≤ (3 : ℝ)^2 := by norm_num

def nextIndex (p : SlabParams) (i : Fin p.K.val) : Fin p.K.val :=
  if h : i.val+1 < p.K.val then ⟨i.val+1,h⟩ else ⟨0,p.K.property⟩

def previousIndex (p : SlabParams) (i : Fin p.K.val) : Fin p.K.val :=
  if h : 0 < i.val then ⟨i.val-1,by omega⟩
  else ⟨p.K.val-1,by have := p.K.property; omega⟩

theorem adjacent_index (p : SlabParams) (a b : Fin p.K.val)
    (h : min (Nat.dist a.val b.val) (p.K.val-Nat.dist a.val b.val) = 1) :
    b = nextIndex p a ∨ b = previousIndex p a := by
  rcases adjacent_values p.K.val a.val b.val a.isLt b.isLt h with
    he | he | ⟨hz,he⟩ | ⟨hz,he⟩
  · left
    apply Fin.ext
    dsimp [nextIndex]
    split_ifs <;> dsimp <;> omega
  · right
    apply Fin.ext
    dsimp [previousIndex]
    split_ifs <;> dsimp <;> omega
  · right
    apply Fin.ext
    dsimp [previousIndex]
    split_ifs <;> dsimp <;> omega
  · left
    apply Fin.ext
    dsimp [nextIndex]
    split_ifs <;> dsimp <;> omega

theorem targets_card_le (p : SlabParams) (v : Cell p) : (targets p v).card ≤ 7 := by
  classical
  let F : Fin 3 × Bool → Cell p := fun cb =>
    Function.update v cb.1 (if cb.2 then nextIndex p (v cb.1) else previousIndex p (v cb.1))
  have hsub : targets p v ⊆ insert v (Finset.univ.image F) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with rfl | ⟨c,hc,hrest⟩
    · exact Finset.mem_insert_self _ _
    · rcases adjacent_index p (v c) (w c) hc with he | he
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_image.mpr
        refine ⟨(c,true),Finset.mem_univ _,?_⟩
        funext j
        by_cases hj : j = c
        · subst j
          simp [F,he]
        · simp [F,hj,hrest j hj]
      · apply Finset.mem_insert_of_mem
        apply Finset.mem_image.mpr
        refine ⟨(c,false),Finset.mem_univ _,?_⟩
        funext j
        by_cases hj : j = c
        · subst j
          simp [F,he]
        · simp [F,hj,hrest j hj]
  calc
    _ ≤ (insert v (Finset.univ.image F)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image F).card+1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin 3 × Bool)).card+1 :=
      Nat.add_le_add_right Finset.card_image_le _
    _ = 7 := by simp

end SFLean.Full.W.F2LTO010
