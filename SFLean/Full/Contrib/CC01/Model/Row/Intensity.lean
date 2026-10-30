module

public import SFLean.Full.Contrib.CC01.Model.Concrete.RowFacts
public import SFLean.W.LNX045.RowLaw
public import SFLean.W.SGW021.Strata
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

def occurrence {N : ℕ} (side : Bool) (m : Move N) (k : ℕ) : (R3 × R3) × Path :=
  ((rowStart (m,k),rowEnd side (m,k)),
    particle (if side then destination m else source m) (routeLabel m k))

theorem measurable_occurrence {N : ℕ} (side : Bool) (k : ℕ) :
    Measurable (fun m : Move N => occurrence side m k) := by
  have he : Measurable (fun m : Move N => (rowStart (m,k),rowEnd side (m,k))) :=
    (Concrete.measurable_rowEndpoints (N := N) side).comp
      (measurable_id.prodMk measurable_const)
  have hl : Measurable (fun m : Move N => routeLabel m k) :=
    (measurable_pi_apply k).comp measurable_snd.snd.snd
  have hp : Measurable (fun q : ConfigurationPath N × Fin N => particle q.1 q.2) :=
    measurable_from_prod_countable_left fun i => (SFLean.Full.W.LNX045.continuous_particle N i).measurable
  have hc : Measurable (fun m : Move N => if side then destination m else source m) := by
    cases side
    · exact measurable_fst.fst
    · exact measurable_fst.snd
  exact he.prodMk (hp.comp (hc.prodMk hl))

def occurrenceMeasure {N : ℕ} (side : Bool) (m : Move N) : Measure ((R3 × R3) × Path) :=
  ∑ k ∈ Finset.range (routeLength m), Measure.dirac (occurrence side m k)

theorem measurable_fixedOccurrences {N : ℕ} (side : Bool) (n : ℕ) :
    Measurable (fun m : Move N =>
      ∑ k ∈ Finset.range n, Measure.dirac (occurrence side m k)) := by
  exact Finset.measurable_sum _ fun k _ =>
    Measure.measurable_dirac.comp (measurable_occurrence side k)

theorem measurable_occurrenceMeasure {N : ℕ} (side : Bool) :
    Measurable (occurrenceMeasure (N := N) side) := by
  exact SFLean.Full.W.SGW021.measurable_countable_selection routeLength
    (fun n => measurableSet_eq_fun measurable_snd.fst measurable_const)
    (fun (n : ℕ) (m : Move N) => ∑ k ∈ Finset.range n, Measure.dirac (occurrence side m k))
    (measurable_fixedOccurrences side)

theorem occurrence_integral {N : ℕ} (side : Bool) (m : Move N) (f : R3 × Path → ℝ) :
    (∫ z, f (z.1.1,z.2) ∂occurrenceMeasure side m) = rowSum side f m := by
  rw [occurrenceMeasure, integral_finsetSum_measure (fun k _ =>
    (integrable_dirac (by simp) : Integrable (fun z : (R3 × R3) × Path => f (z.1.1,z.2))
      (Measure.dirac (occurrence side m k))))]
  · simp only [integral_dirac, occurrence, rowSum, rowStart]

theorem intensity_integral {N : ℕ} (M : Measure (Move N)) (side : Bool)
    (f : R3 × Path → ℝ)
    (hf : Integrable (fun z : (R3 × R3) × Path => f (z.1.1,z.2))
      (Concrete.rowIntensity M side)) :
    Integrable (rowSum side f) M ∧
      (∫ m, rowSum side f m ∂M) =
        ∫ z, f (z.1.1,z.2) ∂Concrete.rowIntensity M side := by
  let κ : Kernel (Move N) ((R3 × R3) × Path) :=
    ⟨occurrenceMeasure side, measurable_occurrenceMeasure side⟩
  have hi : Integrable (fun z : (R3 × R3) × Path => f (z.1.1,z.2))
      ((κ ∘ₖ Kernel.const Unit M) ()) := hf
  have hint := hi.integral_comp
  have heq := ProbabilityTheory.Kernel.integral_comp hi
  change Integrable (fun x => ∫ y, f (y.1.1,y.2) ∂occurrenceMeasure side x) M at hint
  change (∫ z, f (z.1.1,z.2) ∂Concrete.rowIntensity M side) =
    ∫ x, ∫ y, f (y.1.1,y.2) ∂occurrenceMeasure side x ∂M at heq
  simpa only [occurrence_integral] using And.intro hint heq.symm

theorem intensity_mass {N : ℕ} (M : Measure (Move N)) (side : Bool) :
    Concrete.rowIntensity M side univ =
      ∫⁻ m, ENNReal.ofReal (lengthReal m) ∂M := by
  change (M.bind (occurrenceMeasure side)) univ = _
  rw [Measure.bind_apply MeasurableSet.univ
    (measurable_occurrenceMeasure side).aemeasurable]
  congr 1
  funext m
  simp [occurrenceMeasure, lengthReal, ENNReal.ofReal_natCast]

theorem intensity_finite {N : ℕ} (M : Measure (Move N)) (side : Bool)
    (h : Integrable lengthReal M) : IsFiniteMeasure (Concrete.rowIntensity M side) := by
  constructor
  rw [intensity_mass]
  have he : (fun m : Move N => ENNReal.ofReal (lengthReal m)) =
      fun m => ‖lengthReal m‖ₑ := by
    funext m
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg]
    exact Nat.cast_nonneg _
  rw [he]
  exact h.hasFiniteIntegral

end SFLean.Full.Contrib.CC01.Model.Row
