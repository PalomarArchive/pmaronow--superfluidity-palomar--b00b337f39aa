module

public import SFLean.Full.Slabs.Observables
public import SFLean.Full.Slabs.Refinements

@[expose] public section

/-! Elementary nodes: finite time bookkeeping, the absent remainder, and the
standard Borel/singleton conditions needed by the corrected L2 entry point.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths

def PhysicalSpacesStatement : Prop := Physical fun N X _ _ _ =>
  StandardBorelSpace (Config N X) ∧ MeasurableSingletonClass (Config N X) ∧
    StandardBorelSpace (Slab N X)

def ExtendedSpacesStatement : Prop := Physical fun N X _ _ _ =>
  ∀ β δ : Duration,
    StandardBorelSpace (Unit ⊕ Slab N X) ∧
    StandardBorelSpace (Cuts N X β δ) ∧ StandardBorelSpace (Decomposed N X β δ)

theorem physical_spaces : PhysicalSpacesStatement := by
  constructor
  · intro N L a _
    haveI : Fact (0 < L.val) := ⟨L.property⟩
    haveI : StandardBorelSpace (Torus L) := inferInstance
    exact ⟨StandardBorelSpace.pi_countable, inferInstance, StandardBorelSpace.prod⟩
  · intro N L a Ω x₀ _
    exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem sum_fin_last {J n : ℕ} (hJ : J = n+1) (f : Fin J → ℝ) :
    (∑ j, f j) = (∑ i : Fin n, f ⟨i.val, by omega⟩) + f ⟨n, by omega⟩ := by
  subst J
  exact Fin.sum_univ_castSucc f

theorem sum_fin_cast {J n : ℕ} (hJ : J = n) (f : Fin J → ℝ) :
    (∑ j, f j) = ∑ i : Fin n, f ⟨i.val, by omega⟩ := by
  subst J
  rfl

theorem schedule : ScheduleStatement := by
  intro β δ hle
  have hn : 1 ≤ fullCount β δ := by
    exact (Nat.one_le_floor_iff _).2 ((le_div_iff₀ δ.property).2 (by simpa using hle))
  have hfloor : (fullCount β δ : ℝ) * δ.val ≤ β.val :=
    (le_div_iff₀ δ.property).mp (Nat.floor_le (div_nonneg β.property.le δ.property.le))
  have hfloorlt : β.val < ((fullCount β δ : ℝ) + 1) * δ.val :=
    (div_lt_iff₀ δ.property).mp (Nat.lt_floor_add_one (β.val / δ.val))
  have hnonneg : 0 ≤ remainder β δ := sub_nonneg.mpr hfloor
  have hlt : remainder β δ < δ.val := by unfold remainder; nlinarith
  refine ⟨hn, hnonneg, hlt, ?_, ?_, ?_⟩
  · by_cases hr : 0 < remainder β δ
    · have hJ : slabCount β δ = fullCount β δ + 1 := by simp [slabCount, hr]
      rw [sum_fin_last hJ]
      have hsum : (∑ j : Fin (fullCount β δ),
          (slabDuration β δ ⟨j.val, by omega⟩).val) = (fullCount β δ : ℝ) * δ.val := by
        simp [slabDuration, Fin.isLt]
      rw [hsum]
      simp only [slabDuration, lt_self_iff_false, ite_false, hr, dite_true]
      unfold remainder
      ring
    · have hz : remainder β δ = 0 := le_antisymm (le_of_not_gt hr) hnonneg
      have hJ : slabCount β δ = fullCount β δ := by simp [slabCount, hr]
      rw [sum_fin_cast hJ]
      have hsum : (∑ j : Fin (fullCount β δ),
          (slabDuration β δ ⟨j.val, by omega⟩).val) = (fullCount β δ : ℝ) * δ.val := by
        simp [slabDuration, Fin.isLt]
      rw [hsum]
      unfold remainder at hz
      linarith
  · intro j
    simp [slabDuration, fullIndex, j.isLt]
  · intro hr
    simp [slabCount, hr]

theorem sum_split : SumSplitStatement := by
  intro N X _ _ G β δ v w
  by_cases hr : 0 < remainder β δ
  · have hJ : slabCount β δ = fullCount β δ + 1 := by simp [slabCount, hr]
    rw [sum_fin_last hJ]
    simp [fullPiece, fullIndex, scalarRemainder, remainderPiece, hr]
  · have hJ : slabCount β δ = fullCount β δ := by simp [slabCount, hr]
    rw [sum_fin_cast hJ]
    simp [fullPiece, fullIndex, scalarRemainder, remainderPiece, hr]

theorem one_slab_probability_of_marginal
    (hP : DecomposedProbabilityStatement) (hmarg : FullSlabMarginalStatement) :
    OneSlabProbabilityStatement := by
  constructor
  · intro N L a hs β δ hlt
    have hn := (schedule β δ hlt.le).1
    haveI := hP.1 N L a hs β δ hlt.le
    rw [← hmarg.1 N L a hs β δ hlt ⟨0, by omega⟩]
    infer_instance
  · intro N L a Ω x₀ hs β δ hlt
    have hn := (schedule β δ hlt.le).1
    haveI := hP.2 N L a Ω x₀ hs β δ hlt.le
    rw [← hmarg.2 N L a Ω x₀ hs β δ hlt ⟨0, by omega⟩]
    infer_instance

end SFLean.Full.Slabs
