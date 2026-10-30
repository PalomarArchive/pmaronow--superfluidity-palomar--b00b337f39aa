module

public import SFLean.Full.Contrib.CC01.Model.Leaves
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Concrete
open SFLean.Full.NCRI

/-- The actual endpoint/path intensity of all selected route occurrences. -/
def rowIntensity {N : ℕ} (M : Measure (Move N)) (side : Bool) :
    Measure ((R3 × R3) × Path) :=
  M.bind (fun m => ∑ k ∈ Finset.range (routeLength m),
    Measure.dirac ((rowStart (m,k), rowEnd side (m,k)),
      particle (if side then destination m else source m) (routeLabel m k)))

def endpointKernel (J : Measure ((R3 × R3) × Path)) : Kernel (R3 × R3) Path :=
  if h : IsFiniteMeasure J then J.condKernel else Kernel.const _ (Measure.dirac 0)

/-- A concrete measurable section storing a row's two endpoints. -/
def endpointEnvironment (N : ℕ) (hN : 0 < N) (z : R3 × R3) : RowEnvironment N :=
  (((⟨fun t _ => (1-t.val) • z.1 + t.val • z.2, by fun_prop⟩,
      ⟨fun t _ => (1-t.val) • z.1 + t.val • z.2, by fun_prop⟩),
    (0, (fun _ _ => 0), fun _ => ⟨0,hN⟩)), 0)

theorem measurable_rowEndpoints {N : ℕ} (side : Bool) :
    Measurable (fun e : RowEnvironment N => (rowStart e, rowEnd side e)) := by
  have hl : Measurable (fun e : RowEnvironment N => routeLabel e.1 e.2) := by
    unfold routeLabel
    have hm : Measurable (fun z : (ℕ → Fin N) × ℕ => z.1 z.2) :=
      measurable_from_prod_countable_left fun i => measurable_pi_apply i
    exact hm.comp (measurable_fst.snd.snd.snd.prodMk measurable_snd)
  have hs : Measurable (fun e : RowEnvironment N => source e.1 0) :=
    (ContinuousMap.measurable_eval 0).comp measurable_fst.fst.fst
  have ht : Measurable (fun e : RowEnvironment N =>
      (if side then destination e.1 else source e.1) 1) := by
    cases side
    · change Measurable (fun e : RowEnvironment N => e.1.1.1 (1 : Time))
      exact (ContinuousMap.measurable_eval (1 : Time)).comp measurable_fst.fst.fst
    · change Measurable (fun e : RowEnvironment N => e.1.1.2 (1 : Time))
      exact (ContinuousMap.measurable_eval (1 : Time)).comp measurable_fst.fst.snd
  have hev : Measurable (fun z : (Fin N → R3) × Fin N => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact (hev.comp (hs.prodMk hl)).prodMk (hev.comp (ht.prodMk hl))

def scaleKernel {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (r : ℝ≥0∞) (κ : Kernel A B) : Kernel A B :=
  ⟨fun a => r • κ a, Measure.measurable_of_measurable_coe _ (by
    intro s hs
    simp only [Measure.smul_apply, smul_eq_mul]
    exact measurable_const.mul (κ.measurable_coe hs))⟩

/-- Disintegrate at the endpoints; the fixed mass retains the printed lower bound. -/
def endpointRows {N : ℕ} (hN : 0 < N) (M : Measure (Move N))
    (side : Bool) (zminus : ℝ) : RowMixture N where
  outer := ((rowIntensity M side).map Prod.fst).map (endpointEnvironment N hN)
  conditional := (endpointKernel (rowIntensity M side)).comap
    (fun e => (rowStart e, rowEnd side e)) (measurable_rowEndpoints side)
  raw := scaleKernel (ENNReal.ofReal (zminus/2))
    ((endpointKernel (rowIntensity M side)).comap
      (fun e => (rowStart e, rowEnd side e)) (measurable_rowEndpoints side))

def emptyRows (N : ℕ) : RowMixture N where
  outer := 0
  conditional := Kernel.const _ (Measure.dirac 0)
  raw := 0

end SFLean.Full.Contrib.CC01.Model.Concrete
