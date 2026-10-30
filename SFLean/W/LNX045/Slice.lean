module

public import SFLean.W.LNX045.RowLaw

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical

namespace SFLean.Full.W.LNX045

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem cellDistance_comm (v w : Cell) : cellDistance v w = cellDistance w v := by
  unfold cellDistance
  congr 1
  funext c
  rw [show v c - w c = -(w c - v c) by omega, Int.natAbs_neg]

theorem pass_swap (p : Parameters) (E : Exposed p) (i k : Row p) (w z : Path) :
    pass p E i k w z ↔ pass p E k i z w := by
  simp only [pass, cellDistance_comm (anchor p E k), dist_comm]

theorem pairCheck_update_iff (p : Parameters) (E : Exposed p) (i : Row p)
    (hi : i ∈ rows p E) (z : Row p → Path) (w : Path) :
    pairCheck p E (Function.update z i w) ↔
      (∀ a ∈ rows p E, ∀ b ∈ rows p E, a < b → a ≠ i → b ≠ i →
        pass p E a b (z a) (z b)) ∧
      (∀ k ∈ rows p E, k ≠ i → pass p E i k w (z k)) := by
  constructor
  · intro h
    constructor
    · intro a ha b hb hab hai hbi
      simpa only [Function.update_of_ne hai, Function.update_of_ne hbi] using h a ha b hb hab
    · intro k hk hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · have hh := h k hk i hi hlt
        have hh' : pass p E k i (z k) w := by
          simpa only [Function.update_self, Function.update_of_ne hki] using hh
        exact (pass_swap p E k i (z k) w).1 hh'
      · simpa only [Function.update_self, Function.update_of_ne hki] using h i hi k hk hgt
  · rintro ⟨hout, hin⟩ a ha b hb hab
    by_cases hai : a = i
    · subst a
      simpa only [Function.update_self, Function.update_of_ne hab.ne'] using hin b hb hab.ne'
    · by_cases hbi : b = i
      · subst b
        have hh := (pass_swap p E i a w (z a)).1 (hin a ha hai)
        simpa only [Function.update_self, Function.update_of_ne hai] using hh
      · simpa only [Function.update_of_ne hai, Function.update_of_ne hbi] using
          hout a ha b hb hab hai hbi

theorem sourceRowRaw_eq_coordinate_slice (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) (hi : i ∈ rows p E) (z : Row p → Path)
    (hz : ∀ a ∈ rows p E, ∀ b ∈ rows p E, a < b → a ≠ i → b ≠ i →
      pass p E a b (z a) (z b)) :
    (referenceRow p E π i).restrict {w | pairCheck p E (Function.update z i w)} =
      sourceRowRaw p i (E, (⟨π, π.bijective⟩, z)) := by
  simp only [referenceRow, if_pos hi, sourceRowRaw]
  congr 1
  ext w
  exact (pairCheck_update_iff p E i hi z w).trans (and_iff_right hz)

theorem sourceRowRaw_update_self (p : Parameters) (i : Row p) (E : Exposed p)
    (π : SFLean.Full.Defs.Paths.PermCode p.N) (z : Row p → Path) (w : Path) :
    sourceRowRaw p i (E, (π, Function.update z i w)) = sourceRowRaw p i (E, (π, z)) := by
  unfold sourceRowRaw
  congr 1
  ext u
  simp only [mem_setOf_eq]
  constructor <;> intro h k hk hki <;> simpa only [Function.update_of_ne hki] using h k hk hki

theorem sourceRowLaw_update_self (p : Parameters) (i : Row p) (E : Exposed p)
    (π : SFLean.Full.Defs.Paths.PermCode p.N) (z : Row p → Path) (w : Path) :
    sourceRowLaw p i (E, (π, Function.update z i w)) = sourceRowLaw p i (E, (π, z)) := by
  unfold sourceRowLaw
  rw [sourceRowRaw_update_self]

theorem pathOf_reconstruct (p : Parameters) (E : Exposed p) (π : Equiv.Perm (Row p))
    (z : Row p → Path) (i : Row p) : pathOf p (reconstruct p E π z).1 i = z i := by
  ext t
  rfl

theorem eligible_reconstruct_update_iff (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) (z : Row p → Path) (w : Path)
    (hz : z i ∈ permitted p E i (π i)) (hw : w ∈ permitted p E i (π i)) (k : Row p) :
    eligible p (reconstruct p E π (Function.update z i w)).1 k ↔
      eligible p (reconstruct p E π z).1 k := by
  by_cases hki : k = i
  · subst k
    simp only [SFLean.Full.NCRI.Local.eligible, pathOf_reconstruct, Function.update_self]
    change (_ ∧ _ ∧ halfMinus p (E.1.1 i) w ∧ halfPlus p (E.1.2 (π i)) w) ↔
      (_ ∧ _ ∧ halfMinus p (E.1.1 i) (z i) ∧ halfPlus p (E.1.2 (π i)) (z i))
    simp only [hw.1, hw.2.1, hz.1, hz.2.1]
    rfl
  · simp only [SFLean.Full.NCRI.Local.eligible, pathOf_reconstruct, Function.update_of_ne hki]
    rfl

theorem expose_reconstruct_update (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) (hi : i ∈ rows p E) (z : Row p → Path) (w : Path)
    (hz : z i ∈ permitted p E i (π i)) (hw : w ∈ permitted p E i (π i)) :
    expose p (reconstruct p E π (Function.update z i w)) = expose p (reconstruct p E π z) := by
  classical
  unfold expose
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · funext k
    exact congrArg (fun P : Prop => decide P)
      (propext (eligible_reconstruct_update_iff p E π i z w hz hw k))
  ·
    funext k
    change (if k ∈ rows p E then Sum.inl () else
        Sum.inr (π k, pathOf p (reconstruct p E π (Function.update z i w)).1 k)) =
      (if k ∈ rows p E then Sum.inl () else
        Sum.inr (π k, pathOf p (reconstruct p E π z).1 k))
    by_cases hk : k ∈ rows p E
    · simp only [if_pos hk]
    · have hki : k ≠ i := by rintro rfl; exact hk hi
      simp only [if_neg hk, pathOf_reconstruct, Function.update_of_ne hki]

theorem sourceKey_reconstruct_update (p : Parameters) (E : Exposed p)
    (π : Equiv.Perm (Row p)) (i : Row p) (hi : i ∈ rows p E) (z : Row p → Path) (w : Path)
    (hz : z i ∈ permitted p E i (π i)) (hw : w ∈ permitted p E i (π i)) :
    sourceKey p i (reconstruct p E π (Function.update z i w)) =
      sourceKey p i (reconstruct p E π z) := by
  unfold sourceKey
  refine Prod.ext (expose_reconstruct_update p E π i hi z w hz hw) (Prod.ext rfl ?_)
  funext k
  by_cases hki : k = i
  · simp only [hki, ite_true]
  · simp only [if_neg hki, pathOf_reconstruct, Function.update_of_ne hki]

end SFLean.Full.W.LNX045
