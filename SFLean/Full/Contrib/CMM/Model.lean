module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import SFLean.Full.Contrib.SUPC.Scales

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.CMM
open SFLean.Full.Defs.Paths (R3 Time)

/-- Shared data: the actual native job, with either physical geometry. -/
abbrev Application := Fix2.SAND.PathJob
abbrev Original (a : Application) := AMM.originalSymmetric a
abbrev Colored (a : Application) := AMM.colorSymmetric a

def originalInclusion (a : Application) :
    Original a →ₗᵢ[ℂ] Thermal.Sandwich.OriginalLabelled a.geometry :=
  (AMM.originalSymmetric a).subtypeₗᵢ

def colorInclusion (a : Application) :
    Colored a →ₗᵢ[ℂ] Thermal.Sandwich.ColoredLabelled a.geometry :=
  (AMM.colorSymmetric a).subtypeₗᵢ

/-- Only maps on the fixed configuration carriers, with no logical fields. -/
structure ColorMaps (a : Application) where
  labelled : Thermal.Sandwich.OriginalLabelled a.geometry →L[ℂ]
    Thermal.Sandwich.ColoredLabelled a.geometry
  V : Original a →L[ℂ] Colored a
  U : Original a →ₗᵢ[ℂ] Colored a
  A : Colored a →L[ℂ] Colored a

def MapsLinked (a : Application) (M : ColorMaps a) : Prop :=
  Thermal.Sandwich.ColorMapFormula a.geometry M.labelled ∧
  M.A.IsSymmetric ∧ M.V = (Thermal.Sandwich.multiplier M.A 1).comp M.U.toContinuousLinearMap ∧
  (colorInclusion a).toContinuousLinearMap.comp M.V =
    M.labelled.comp (originalInclusion a).toContinuousLinearMap ∧
  ∀ f σ, ∀ᵐ X ∂a.geometry.law.restrict
      (Thermal.Sandwich.colorAllowed a.geometry σ),
    ((colorInclusion a) (M.A f) σ) X =
      (Thermal.Sandwich.totalColorLog a.geometry X : ℂ) *
        ((colorInclusion a) f σ) X

def gradientValue (a : Application) (X : SFLean.Full.Defs.Paths.Start a.q.N) : ℝ :=
  ∑ i, 3*‖fderiv ℝ (Thermal.Slab.colorNormalization a.constants a.q
    a.event a.lam (a.sites) a.nstar) (X i)‖^2

def GradientLinked (a : Application) (G : Colored a →L[ℂ] Colored a) : Prop :=
  G.IsPositive ∧ ∀ f σ, ∀ᵐ X ∂a.geometry.law.restrict
      (Thermal.Sandwich.colorAllowed a.geometry σ),
    ((colorInclusion a) (G f) σ) X =
      (gradientValue a X : ℂ) * ((colorInclusion a) f σ) X

def OriginalHeatLinked (a : Application) {I : Type}
    (K : Thermal.Sandwich.Hamiltonian (Original a) I) : Prop :=
  Thermal.Sandwich.HeatRegular K ∧ ∀ u : ℝ, 0 < u →
    Thermal.Sandwich.RealKernelRepresents a.law
      ((originalInclusion a).toContinuousLinearMap.comp
        ((Thermal.Sandwich.heat K u).comp (originalInclusion a).toContinuousLinearMap.adjoint))
      (fun X Y => (Thermal.Slab.symmetricKernel a.q.geometry a.q.N
        (Thermal.Slab.radius a.q) u X Y).toReal)

def ColorHeatLinked (a : Application)
    (D : Fix2.SAND.SectorData (d := 3) a.geometry) {J : Type}
    (K : Thermal.Sandwich.Hamiltonian (Colored a) J) : Prop :=
  Thermal.Sandwich.HeatRegular K ∧
    Thermal.Sandwich.FormRestriction K (SFLean.Full.W.SDX035.finiteSumHamiltonian D.K)
      (colorInclusion a) ∧
    Thermal.Sandwich.FormProjectionCommutation
      (SFLean.Full.W.SDX035.finiteSumHamiltonian D.K)
      ((colorInclusion a).toContinuousLinearMap.comp
        (colorInclusion a).toContinuousLinearMap.adjoint)

def slabData (a : Application) (M : ColorMaps a) {I J : Type}
    (K₀ : Thermal.Sandwich.Hamiltonian (Original a) I)
    (K L : Thermal.Sandwich.Hamiltonian (Colored a) J)
    (G : Colored a →L[ℂ] Colored a) :
    Thermal.Sandwich.SlabData (Original a) (Colored a) I J :=
  ⟨K₀, ⟨K, L, M.A, G, Thermal.Slab.delta a.q⟩,
    M.V, M.U, Thermal.Slab.beta a.q, a.moment⟩

def mixedFieldKernel (a : Application) (W : R3 → ℝ) (u : ℝ)
    (σ : Thermal.Sandwich.Assignment a.q.N (a.nstar+1))
    (X Y : SFLean.Full.Defs.Paths.Start a.q.N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-u*Thermal.Sandwich.sectorGap a.geometry σ)) *
    ∫⁻ w in {w | ∀ v : Time,
      (fun i => Thermal.Slab.canonical a.q.geometry (w i v 0)) ∈
        Thermal.Sandwich.colorAllowed a.geometry σ},
      ENNReal.ofReal (Real.exp (u*Thermal.Slab.timePotential W
        (SFLean.Full.W.F2SAN005.assemblePaths a.q.N w)))
      ∂Measure.pi (fun i => Thermal.Slab.freeBridge a.q.geometry 1
        (Thermal.Sandwich.kineticCoefficient 3 σ i*u) (fun _ => X i) (fun _ => Y i))

def coloredLoop (a : Application) (W : R3 → ℝ) : ℝ≥0∞ :=
  (a.q.N.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ X, ∑ π : Equiv.Perm (Fin a.q.N),
      ∑ σ : Thermal.Sandwich.Assignment a.q.N (a.nstar+1),
        if (∀ i, σ (π i) = σ i) then
          mixedFieldKernel a W (Thermal.Slab.beta a.q) σ X (fun i => X (π i))
        else 0
      ∂Thermal.Slab.positionLaw a.q.geometry a.q.N

def occupationTotal (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1)) : ℕ :=
  ∑ n, (o n).val

def occupationAssignment (a : Application) (o : Fin (a.nstar+1) → Fin (a.q.N+1))
    (i : Fin a.q.N) : Option (Fin (a.nstar+1)) :=
  if h : ∃ n : Fin (a.nstar+1),
    a.q.N-occupationTotal a o + (∑ m ∈ Finset.univ.filter (· < n), (o m).val) ≤ i.val ∧
    i.val < a.q.N-occupationTotal a o +
      (∑ m ∈ Finset.univ.filter (· ≤ n), (o m).val)
  then some (Classical.choose h) else none

def occupationLoop (a : Application) (W : R3 → ℝ)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) : ℝ≥0∞ :=
  (((a.q.N-occupationTotal a o).factorial : ℝ≥0∞) *
    ∏ n, ((o n).val.factorial : ℝ≥0∞))⁻¹ *
    ∫⁻ X, ∑ π : Equiv.Perm (Fin a.q.N),
      if (∀ i, occupationAssignment a o (π i) = occupationAssignment a o i) then
        mixedFieldKernel a W (Thermal.Slab.beta a.q)
          (occupationAssignment a o) X (fun i => X (π i)) else 0
      ∂Thermal.Slab.positionLaw a.q.geometry a.q.N

def field (a : Application) : R3 → ℝ :=
  Thermal.Slab.colorField a.constants a.q a.event a.lam (a.sites) a.nstar

abbrev auxiliaryTrace := AMM.auxiliaryTrace
abbrev cycleTerm := AMM.cycleTerm
abbrev cycleProduct := AMM.cycleProduct
abbrev coefficient := AMM.coefficient

end SFLean.Full.Contrib.CMM
