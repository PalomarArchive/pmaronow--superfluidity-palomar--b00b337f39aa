module

public import SFLean.Full.Torus.SamplingNodes
public import SFLean.W.LTX058.Lists

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX058
open SFLean.Full.Torus

theorem listChoices_eq_image (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (hk : p.m * p.M ≤ (eligibleRows p s v).card) :
    listChoices p s v =
      (prefixChoices (eligibleRows p s v) (p.m * p.M)).image LabelList.mk := by
  ext L
  simp [listChoices, hk, prefixChoices, List.mem_map]

theorem listChoices_card (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (hk : p.m * p.M ≤ (eligibleRows p s v).card) :
    (listChoices p s v).card = (prefixChoices (eligibleRows p s v) (p.m * p.M)).card := by
  rw [listChoices_eq_image p s v hk]
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg LabelList.entries h)

theorem listChoices_fiber_card (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (hk : p.m * p.M ≤ (eligibleRows p s v).card) (d : ℕ) (U : Finset (Row p)) :
    ((listChoices p s v).filter (fun L => block d p.M L.entries = U)).card =
      ((prefixChoices (eligibleRows p s v) (p.m * p.M)).filter
        (fun l => block d p.M l = U)).card := by
  rw [listChoices_eq_image p s v hk, Finset.filter_image]
  exact Finset.card_image_of_injective _ (fun _ _ h => congrArg LabelList.entries h)

theorem listLaw_block (p : SlabParams) (s : SlabSample p) (v : Cell p) (d : ℕ)
    (U : Finset (Row p)) :
    (listLaw p s v) {L | block d p.M L.entries = U} =
      ((listChoices p s v).card : ℝ≥0∞)⁻¹ *
        (((listChoices p s v).filter (fun L => block d p.M L.entries = U)).card : ℝ≥0∞) := by
  unfold listLaw
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp only [smul_eq_mul, Measure.dirac_apply, Set.indicator_apply, Set.mem_ofPred_eq,
    Pi.one_apply]
  congr 1
  simp only [Finset.sum_boole]

theorem listLaw_block_uniform (p : SlabParams) (s : SlabSample p) (v : Cell p)
    (hk : p.m * p.M ≤ (eligibleRows p s v).card) (d : ℕ)
    (hbound : d + p.M ≤ p.m * p.M) (U : Finset (Row p))
    (hU : U ⊆ eligibleRows p s v) (hc : U.card = p.M) :
    (listLaw p s v) {L | block d p.M L.entries = U} =
      (Nat.choose (eligibleRows p s v).card p.M : ℝ≥0∞)⁻¹ := by
  let C := prefixChoices (eligibleRows p s v) (p.m * p.M)
  let F := C.filter (fun l => block d p.M l = U)
  have hcount : C.card = Nat.choose (eligibleRows p s v).card p.M * F.card :=
    prefix_card_eq_mul_fiber (eligibleRows p s v) (p.m * p.M) hk d p.M hbound U hU hc
  have hC : C.card ≠ 0 := Finset.card_ne_zero.mpr (prefixChoices_nonempty _ _)
  have hF : F.card ≠ 0 := by
    intro hf
    rw [hf, mul_zero] at hcount
    exact hC hcount
  rw [listLaw_block, listChoices_card p s v hk, listChoices_fiber_card p s v hk]
  change (C.card : ℝ≥0∞)⁻¹ * (F.card : ℝ≥0∞) = _
  rw [hcount, Nat.cast_mul,
    ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hF) (by simp), mul_one]

theorem BlockUniformStatement_holds : SFLean.Full.Torus.BlockUniformStatement := by
  intro p _ s v hk a ha U hU hc
  have ha' := Finset.mem_Icc.mp ha
  have hbound : (a - 1) * p.M + p.M ≤ p.m * p.M := by
    calc
      (a - 1) * p.M + p.M = (a - 1 + 1) * p.M := by rw [Nat.add_mul, one_mul]
      _ = a * p.M := by rw [Nat.sub_add_cancel ha'.1]
      _ ≤ p.m * p.M := Nat.mul_le_mul_right p.M ha'.2
  exact listLaw_block_uniform p s v hk ((a - 1) * p.M) hbound U hU hc

end SFLean.Full.W.LTX058
