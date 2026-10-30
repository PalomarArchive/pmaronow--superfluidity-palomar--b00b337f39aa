module

public import SFLean.W.F2LTO011.Sources

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.F2LTO011

open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

def coordinateBox (p : SlabParams) (v w : Cell p) : Set (Fin 3 → ℝ) :=
  Set.pi univ (fun c => Ico (targetCenterV2 p v w c-1/2) (targetCenterV2 p v w c+1/2))

theorem coordinateBox_measurable (p : SlabParams) (v w : Cell p) :
    MeasurableSet (coordinateBox p v w) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem coordinates_preserving : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ))
    euclideanLebesgue (volume : Measure (Fin 3 → ℝ)) := by
  simpa only [euclideanLebesgue, OrthonormalBasis.addHaar_eq_volume] using
    PiLp.volume_preserving_ofLp (Fin 3)

theorem targetBox_preimage (p : SlabParams) (v w : Cell p) :
    targetBoxV2 p v w = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' coordinateBox p v w := by
  ext u
  simp only [targetBoxV2,coordinateBox,mem_ofPred_eq,mem_preimage,mem_pi,mem_univ,true_implies]
  rfl

theorem targetBox_measurable (p : SlabParams) (v w : Cell p) :
    MeasurableSet (targetBoxV2 p v w) := by
  rw [targetBox_preimage]
  exact (coordinateBox_measurable p v w).preimage coordinates_preserving.measurable

theorem coordinateBox_volume (p : SlabParams) (v w : Cell p) :
    (volume : Measure (Fin 3 → ℝ)) (coordinateBox p v w) = 1 := by
  rw [coordinateBox,Real.volume_pi_Ico]
  have hd (c : Fin 3) :
      (targetCenterV2 p v w c+1/2)-(targetCenterV2 p v w c-1/2) = 1 := by ring
  simp only [hd,ENNReal.ofReal_one,Finset.prod_const_one]

theorem targetBox_volume (p : SlabParams) (v w : Cell p) :
    euclideanLebesgue (targetBoxV2 p v w) = 1 := by
  rw [targetBox_preimage,
    coordinates_preserving.measure_preimage (coordinateBox_measurable p v w).nullMeasurableSet,
    coordinateBox_volume]

theorem targetCenter_coordinate_bound (p : SlabParams) (hp : standing p) (v w : Cell p)
    (hw : w ∈ targets p v) (c : Fin 3) :
    |targetCenterV2 p v w c-cellCenter p v c| ≤ 1 := by
  have hK : (2000 : ℝ) ≤ p.K.val := by exact_mod_cast hp.2.2.1
  have hd : min (Nat.dist (v c).val (w c).val)
      (p.K.val-Nat.dist (v c).val (w c).val) ≤ 1 := by
    rcases (Finset.mem_filter.mp hw).2 with rfl | ⟨j,hj,hother⟩
    · simp
    · by_cases hc : c = j
      · simpa [hc] using hj.le
      · rw [hother c hc]
        simp
  have hdist : Nat.dist (v c).val (w c).val < p.K.val := by
    have hv := (v c).isLt
    have hw := (w c).isLt
    unfold Nat.dist
    omega
  have hcast : (Nat.dist (v c).val (w c).val : ℝ) =
      |((w c).val : ℝ)-(v c).val| := by
    rcases le_total (v c).val (w c).val with h | h
    · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,abs_of_nonneg]
      exact sub_nonneg.mpr (Nat.cast_le.mpr h)
    · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,abs_of_nonpos]
      · ring
      · exact sub_nonpos.mpr (Nat.cast_le.mpr h)
  have habs : |((w c).val : ℝ)-(v c).val| ≤ 1 ∨
      |((w c).val : ℝ)-(v c).val| = (p.K.val : ℝ)-1 := by
    have hh : Nat.dist (v c).val (w c).val ≤ 1 ∨
        Nat.dist (v c).val (w c).val+1 = p.K.val := by omega
    rcases hh with hh | hh
    · left
      rw [←hcast]
      exact_mod_cast hh
    · right
      rw [←hcast]
      have he : (Nat.dist (v c).val (w c).val : ℝ)+1 = p.K.val := by exact_mod_cast hh
      linarith
  simp only [targetCenterV2,cellCenter,PiLp.toLp_apply]
  rcases habs with habs | habs
  · have hh := abs_le.mp habs
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
  · rcases le_total (((w c).val : ℝ)-(v c).val) 0 with h | h
    · rw [abs_of_nonpos h] at habs
      split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
    · rw [abs_of_nonneg h] at habs
      split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith

theorem coordinateBox_near (p : SlabParams) (hp : standing p) (v w : Cell p)
    (hw : w ∈ targets p v) (u : Fin 3 → ℝ) (hu : u ∈ coordinateBox p v w) :
    ‖u-(fun c => ((v c).val : ℝ))‖ ≤ 3 := by
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)).mpr
  intro c
  have ht := abs_le.mp (targetCenter_coordinate_bound p hp v w hw c)
  dsimp [cellCenter] at ht
  have hb := mem_univ_pi.mp hu c
  change |u c-(v c).val| ≤ 3
  apply abs_le.mpr
  constructor <;> linarith [ht.1,ht.2,hb.1,hb.2]

def nextIndex (p : SlabParams) (a : Fin p.K.val) : Fin p.K.val :=
  ⟨if a.val+1 < p.K.val then a.val+1 else 0, by split_ifs with h; exact h; exact p.K.property⟩

def prevIndex (p : SlabParams) (a : Fin p.K.val) : Fin p.K.val :=
  ⟨if a.val = 0 then p.K.val-1 else a.val-1, by
    have ha := a.isLt
    have hK := p.K.property
    split_ifs <;> omega⟩

theorem targets_card_le (p : SlabParams) (v : Cell p) : (targets p v).card ≤ 7 := by
  let neighbor : Fin 3 × Bool → Cell p := fun q =>
    Function.update v q.1 (if q.2 then nextIndex p (v q.1) else prevIndex p (v q.1))
  have hsub : targets p v ⊆ insert v (Finset.univ.image neighbor) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with rfl | ⟨c,hd,hother⟩
    · exact Finset.mem_insert_self _ _
    · have hv := (v c).isLt
      have hw := (w c).isLt
      have hK := p.K.property
      have htwo : w c = nextIndex p (v c) ∨ w c = prevIndex p (v c) := by
        simp only [Fin.ext_iff,nextIndex,prevIndex]
        unfold Nat.dist at hd
        split_ifs <;> omega
      apply Finset.mem_insert_of_mem
      rcases htwo with hnext | hprev
      · apply Finset.mem_image.mpr
        refine ⟨(c,true),Finset.mem_univ _,?_⟩
        change Function.update v c (nextIndex p (v c)) = w
        ext j
        by_cases hj : j = c
        · subst j
          simp [hnext]
        · simp [hj,hother j hj]
      · apply Finset.mem_image.mpr
        refine ⟨(c,false),Finset.mem_univ _,?_⟩
        change Function.update v c (prevIndex p (v c)) = w
        ext j
        by_cases hj : j = c
        · subst j
          simp [hprev]
        · simp [hj,hother j hj]
  calc
    _ ≤ (insert v (Finset.univ.image neighbor)).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.image neighbor).card+1 := Finset.card_insert_le _ _
    _ ≤ (Finset.univ : Finset (Fin 3 × Bool)).card+1 :=
      Nat.add_le_add_right (Finset.card_image_le) 1
    _ = 7 := by norm_num

end SFLean.Full.W.F2LTO011
