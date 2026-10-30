module

public import SFLean.Full.Thermal.Slab.FreePaths

@[expose] public section

/-! Stopping-grid foundation for the exit-tail argument.
The strong Markov step is an explicit proof job, rather than an implicit input.
-/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

def stoppedPath (z : SinglePath) (a : Time) : SinglePath :=
  ⟨fun u => z (clampTime (min u.val a.val)), by unfold clampTime; fun_prop⟩
def futurePath (z : SinglePath) (a : Time) : SinglePath :=
  ⟨fun u => z (clampTime (a.val+(1-a.val)*u.val)), by unfold clampTime; fun_prop⟩
def firstExitStop (z : SinglePath) : Time := clampTime (min (exitTime z 1) (1/2))
abbrev pastInfo (a : Time) : MeasurableSpace SinglePath :=
  MeasurableSpace.comap (fun z => stoppedPath z a) inferInstance
def gridExitStop (m : ℕ) (z : SinglePath) : Time :=
  clampTime ((⌈(2:ℝ)^m*(firstExitStop z).val⌉₊:ℝ)/(2:ℝ)^m)
def DeterministicMarkovStatement : Prop :=
  ∀ u : ℝ, 0 < u → ∀ y (a : Time) (f g : SinglePath → ℝ≥0∞),
    Measurable f → Measurable g →
    (∫⁻ z, f (stoppedPath z a)*g (futurePath z a) ∂motion u y) =
      ∫⁻ z, f (stoppedPath z a)*
        (∫⁻ w, g w ∂motion (u*(1-a.val)) (z a)) ∂motion u y
def ExitStopAdaptedStatement : Prop :=
  Measurable firstExitStop ∧ ∀ a : Time,
    @MeasurableSet SinglePath (pastInfo a) {z | firstExitStop z ≤ a}
def GridExitMarkovStatement : Prop :=
  ∀ m : ℕ, ∀ u : ℝ, 0 < u → ∀ y (f : Time × SinglePath → ℝ≥0∞)
    (g : SinglePath → ℝ≥0∞), Measurable f → Measurable g →
    (∫⁻ z, f (gridExitStop m z, stoppedPath z (gridExitStop m z))*
      g (futurePath z (gridExitStop m z)) ∂motion u y) =
    ∫⁻ z, f (gridExitStop m z, stoppedPath z (gridExitStop m z))*
      (∫⁻ w, g w ∂motion (u*(1-(gridExitStop m z).val)) (z (gridExitStop m z))) ∂motion u y
def ExitStopApproximationStatement : Prop :=
  ∀ z : SinglePath,
    Filter.Tendsto (fun m => gridExitStop m z) Filter.atTop (nhds (firstExitStop z)) ∧
    Filter.Tendsto (fun m => stoppedPath z (gridExitStop m z)) Filter.atTop
      (nhds (stoppedPath z (firstExitStop z))) ∧
    Filter.Tendsto (fun m => futurePath z (gridExitStop m z)) Filter.atTop
      (nhds (futurePath z (firstExitStop z)))
def StrongMarkovExitStatement : Prop :=
  ∀ u : ℝ, 0 < u → ∀ y (f : Time × SinglePath → ℝ≥0∞)
    (g : SinglePath → ℝ≥0∞), Measurable f → Measurable g →
    (∫⁻ z, f (firstExitStop z, stoppedPath z (firstExitStop z))*
      g (futurePath z (firstExitStop z)) ∂motion u y) =
    ∫⁻ z, f (firstExitStop z, stoppedPath z (firstExitStop z))*
      (∫⁻ w, g w ∂motion (u*(1-(firstExitStop z).val)) (z (firstExitStop z))) ∂motion u y
def GridMarkovFromDeterministicStatement : Prop :=
  DeterministicMarkovStatement → ExitStopAdaptedStatement → GridExitMarkovStatement
def ExitMarkovFromGridStatement : Prop :=
  FreeLawProbabilityStatement → GridExitMarkovStatement → ExitStopApproximationStatement →
    StrongMarkovExitStatement

theorem strongMarkovExit_assembly (hprob : FreeLawProbabilityStatement)
    (hdet : DeterministicMarkovStatement) (hadapt : ExitStopAdaptedStatement)
    (happrox : ExitStopApproximationStatement) (hgrid : GridMarkovFromDeterministicStatement)
    (hlimit : ExitMarkovFromGridStatement) : StrongMarkovExitStatement :=
  hlimit hprob (hgrid hdet hadapt) happrox

end SFLean.Full.Thermal.Slab
