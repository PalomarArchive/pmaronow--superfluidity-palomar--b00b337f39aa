module

public import SFLean.Full.Fix2.SAND.Paths
public import SFLean.W.F2SAN009.Gaussian

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.F2SAN009
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Fix2.SAND

theorem freeBridge_set_ne_top (g : Geometry) (N : ℕ) (u : ℝ) (X Y : Start N)
    (s : Set (Path N)) : freeBridge g N u X Y s ≠ ⊤ := by
  exact ne_top_of_le_ne_top (freeBridge_mass_ne_top g N u X Y) (measure_mono (subset_univ s))

theorem symmetricKernel_ne_top (g : Geometry) (N : ℕ) (r u : ℝ) (X Y : Start N) :
    symmetricKernel g N r u X Y ≠ ⊤ := by
  unfold symmetricKernel
  apply ENNReal.mul_ne_top
  · apply ENNReal.inv_ne_top.mpr
    exact_mod_cast Nat.factorial_ne_zero N
  · apply ENNReal.sum_ne_top.mpr
    intro pi _
    exact freeBridge_set_ne_top g N u X (fun i => Y (pi i)) (survival g N r)

def markBound (P : PathJob) : ℝ≥0∞ :=
  (1 + ENNReal.ofReal (Real.exp (|P.lam| * P.sites.card))) ^ P.q.N

theorem markBound_ne_top (P : PathJob) : markBound P ≠ ⊤ := by
  simp [markBound]

theorem weight_le_markBound (P : PathJob) (w : Path P.q.N) : P.weight w ≤ markBound P := by
  unfold PathJob.weight markBound
  calc
    _ ≤ ∏ _i : Fin P.q.N, (1 + ENNReal.ofReal (Real.exp (|P.lam| * P.sites.card))) := by
      apply Finset.prod_le_prod
      intro i _
      have hv : (visitsTo P.q.geometry P.sites (particle w i) : ℝ) ≤ P.sites.card := by
        exact_mod_cast Finset.card_filter_le P.sites (fun v => visits P.q.geometry v (particle w i))
      have he : P.lam * visitsTo P.q.geometry P.sites (particle w i) ≤
          |P.lam| * P.sites.card :=
        mul_le_mul (le_abs_self P.lam) hv (Nat.cast_nonneg _) (abs_nonneg _)
      have hb : ENNReal.ofReal (Real.exp
          (P.lam * visitsTo P.q.geometry P.sites (particle w i)) - 1) ≤
          ENNReal.ofReal (Real.exp (|P.lam| * P.sites.card)) := by
        apply ENNReal.ofReal_le_ofReal
        exact (sub_le_self _ zero_le_one).trans (Real.exp_le_exp.mpr he)
      by_cases h : pathEvent P.s P.q P.event (particle w i) ∧
          exitCount (particle w i) ≤ P.nstar
      · simpa only [ite_eq_left h, mul_one] using add_le_add le_rfl hb
      · simp [h]
    _ = _ := by simp

theorem testedENN_ne_top (P : PathJob) (X Y : Start P.q.N) : P.testedENN X Y ≠ ⊤ := by
  unfold PathJob.testedENN
  apply ne_top_of_le_ne_top _ (lintegral_mono (weight_le_markBound P))
  rw [lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_ne_top (markBound_ne_top P)
    (freeBridge_set_ne_top P.q.geometry P.q.N (delta P.q) X Y
      (survival P.q.geometry P.q.N (radius P.q)))

theorem sectorENN_ne_top (P : PathJob) (t : ℝ)
    (σ : SFLean.Full.Thermal.Sandwich.Assignment P.q.N (P.nstar + 1))
    (X Y : Start P.q.N) : P.sectorENN t σ X Y ≠ ⊤ := by
  have (i : Fin P.q.N) : IsFiniteMeasure
      (freeBridge P.q.geometry 1
        (SFLean.Full.Thermal.Sandwich.kineticCoefficient 3 σ i * t)
          (fun _ => X i) (fun _ => Y i)) :=
    ⟨lt_top_iff_ne_top.mpr (freeBridge_mass_ne_top _ _ _ _ _)⟩
  unfold PathJob.sectorENN
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

theorem kernelFinite (P : PathJob) : P.KernelFinite := by
  refine ⟨Filter.Eventually.of_forall (fun xy => testedENN_ne_top P xy.1 xy.2),
    Filter.Eventually.of_forall (fun xy =>
      symmetricKernel_ne_top P.q.geometry P.q.N (radius P.q)
        (beta P.q - delta P.q) xy.1 xy.2), ?_⟩
  intro σ
  exact Filter.Eventually.of_forall (fun xy => sectorENN_ne_top P (delta P.q) σ xy.1 xy.2)

theorem PathKernelFinitenessStatementV2_holds (P : PathJob) :
    SFLean.Full.Fix2.SAND.PathKernelFinitenessStatementV2 P := by
  intro _
  exact kernelFinite P

end SFLean.Full.W.F2SAN009
