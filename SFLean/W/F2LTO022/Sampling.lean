module

public import SFLean.W.F2LTO022.Deterministic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.W.F2LTO022
open SFLean.Full.Defs.Paths SFLean.Full.Torus SFLean.Full.Fix2.LTOR

/-- Lists at all cells are sampled from their named probability product law. -/
theorem allocationLaw_probability (p : SlabParams) (s : SlabSample p) :
    IsProbabilityMeasure (allocationLaw p s) := by
  have := fun v => listLaw_probability p s v
  unfold allocationLaw
  infer_instance

/-- Shortages in distinct cells factor conditionally on the slab sample. -/
theorem allocation_shortage_product (p : SlabParams) (H : ℝ) (s : SlabSample p)
    (A : Finset (Cell p)) (g : Cell p → ℕ) :
    (allocationLaw p s) {L | ∀ v ∈ A, shortageV2 p H s L (g v) v} =
      ∏ v ∈ A, (allocationLaw p s) {L | shortageV2 p H s L (g v) v} := by
  have := fun v => listLaw_probability p s v
  let F : Cell p → Set (LabelList p) := fun v =>
    {l | shortageV2 p H s (fun _ => l) (g v) v}
  have hset : {L | ∀ v ∈ A, shortageV2 p H s L (g v) v} = (↑A : Set (Cell p)).pi F := by
    ext L
    rfl
  have hsingle (v : Cell p) :
      (allocationLaw p s) {L | shortageV2 p H s L (g v) v} = listLaw p s v (F v) := by
    have hs : {L | shortageV2 p H s L (g v) v} = ({v} : Set (Cell p)).pi F := by
      ext L
      simp only [Set.mem_pi, Set.mem_singleton_iff, Set.mem_ofPred_eq, forall_eq]
      rfl
    rw [hs]
    exact (by simpa only [allocationLaw, Finset.coe_singleton, Finset.prod_singleton] using
      (Measure.pi_pi_finset (listLaw p s) F {v}))
  rw [hset]
  change (Measure.pi (listLaw p s)) ((↑A : Set (Cell p)).pi F) = _
  rw [Measure.pi_pi_finset]
  exact Finset.prod_congr rfl (fun v _ => (hsingle v).symm)

/-- The one-cell sampling bound gives the required joint shortage estimate. -/
theorem conditional_cell_product : ConditionalCellProductStatementV2 := by
  intro hshort huniform hhyper p hp H hH huse hbudget s hs A hcert g hg
  rw [allocation_shortage_product]
  calc
    _ ≤ ∏ _v ∈ A, ENNReal.ofReal (Real.exp (-qu p H * p.M / 8)) := by
      apply Finset.prod_le_prod
      intro v hv
      exact hshort huniform hhyper p hp H hH huse hbudget s hs v (hcert v hv) (g v) (hg v hv)
    _ = ENNReal.ofReal (Real.exp (-qu p H * p.M / 8) ^ A.card) := by
      rw [Finset.prod_const, ENNReal.ofReal_pow (Real.exp_pos _).le]

end SFLean.Full.W.F2LTO022
