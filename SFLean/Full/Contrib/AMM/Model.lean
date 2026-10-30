module

public import SFLean.Full.Contrib.SUPT.Scales
public import SFLean.Full.Fix2.SAND.Assembly
public import SFLean.Full.Fix2.SAND.Domain
public import SFLean.Full.Fix2.THM2.Trace
public import SFLean.W.F2SAN005.Domination
public import SFLean.W.F2SAN006.Identity
public import SFLean.W.F2SAN009.Finiteness
public import SFLean.W.SDX035.OperatorRealization

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.Contrib.AMM
open SFLean.Full.Challenge.V2.Stiffness (SpatialData)
open SFLean.Full.Defs.Paths (R3 Time)

def siteEmbedding (q : SUPT.Job) : (Fin 3 → Fin q.K.val) ↪ Thermal.Slab.Site where
  toFun v c := (v c).val
  inj' := by
    intro v w h
    funext c
    apply Fin.ext
    have hc : ((v c).val : ℤ) = ((w c).val : ℤ) := congrFun h c
    exact_mod_cast hc

def sites (q : SUPT.Job) (A : Finset (Fin 3 → Fin q.K.val)) :
    Finset Thermal.Slab.Site := A.map (siteEmbedding q)

/-- The data of one finite color truncation on a SUPT job. -/
structure Application where
  s : SpatialData
  q : SUPT.Job
  k : Thermal.Slab.KernelConstants
  E : Thermal.Slab.Event
  lam : ℝ
  A : Finset (Fin 3 → Fin q.K.val)
  nstar : ℕ

def Application.pathJob (a : Application) : Fix2.SAND.PathJob :=
  ⟨SUPT.spatial a.s, a.k, SUPT.native a.q, a.E, sites a.q a.A, a.lam, a.nstar⟩

def Application.Valid (a : Application) : Prop :=
  SUPT.GoodSpatial a.s ∧ SUPT.InRange a.s 3 a.q ∧ a.pathJob.Valid

def projected (q : SUPT.Job) := SFLean.Full.Defs.Paths.projectedPath q.N (SUPT.length q)

abbrev originalSymmetric (P : Fix2.SAND.PathJob) :
    Submodule ℂ (Thermal.Sandwich.OriginalLabelled P.geometry) :=
  (Submodule.span ℂ {f | ∀ π : Equiv.Perm (Fin P.q.N),
    ∀ᵐ X ∂P.law, f (fun i => X (π i)) = f X}).topologicalClosure

abbrev colorSymmetric (P : Fix2.SAND.PathJob) :
    Submodule ℂ (Thermal.Sandwich.ColoredLabelled P.geometry) :=
  (Submodule.span ℂ {f | ∀ π : Equiv.Perm (Fin P.q.N), ∀ σ,
    ∀ᵐ X ∂P.geometry.law.restrict (Thermal.Sandwich.colorAllowed P.geometry σ),
      (f (fun i => σ (π i))) (fun i => X (π i)) = (f σ) X}).topologicalClosure

abbrev Original (a : Application) := originalSymmetric a.pathJob
abbrev Colored (a : Application) := colorSymmetric a.pathJob

def originalInclusion (a : Application) :
    Original a →ₗᵢ[ℂ] Thermal.Sandwich.OriginalLabelled a.pathJob.geometry :=
  (originalSymmetric a.pathJob).subtypeₗᵢ

def colorInclusion (a : Application) :
    Colored a →ₗᵢ[ℂ] Thermal.Sandwich.ColoredLabelled a.pathJob.geometry :=
  (colorSymmetric a.pathJob).subtypeₗᵢ

/-- Only maps on the fixed configuration carriers, with no logical fields. -/
structure ColorMaps (a : Application) where
  labelled : Thermal.Sandwich.OriginalLabelled a.pathJob.geometry →L[ℂ]
    Thermal.Sandwich.ColoredLabelled a.pathJob.geometry
  V : Original a →L[ℂ] Colored a
  U : Original a →ₗᵢ[ℂ] Colored a
  A : Colored a →L[ℂ] Colored a

def MapsLinked (a : Application) (M : ColorMaps a) : Prop :=
  Thermal.Sandwich.ColorMapFormula a.pathJob.geometry M.labelled ∧
  M.A.IsSymmetric ∧ M.V = (Thermal.Sandwich.multiplier M.A 1).comp M.U.toContinuousLinearMap ∧
  (colorInclusion a).toContinuousLinearMap.comp M.V =
    M.labelled.comp (originalInclusion a).toContinuousLinearMap ∧
  ∀ f σ, ∀ᵐ X ∂a.pathJob.geometry.law.restrict
      (Thermal.Sandwich.colorAllowed a.pathJob.geometry σ),
    ((colorInclusion a) (M.A f) σ) X =
      (Thermal.Sandwich.totalColorLog a.pathJob.geometry X : ℂ) *
        ((colorInclusion a) f σ) X

def gradientValue (a : Application) (X : SFLean.Full.Defs.Paths.Start a.q.N) : ℝ :=
  ∑ i, 3*‖fderiv ℝ (Thermal.Slab.colorNormalization a.k (SUPT.native a.q)
    a.E a.lam (sites a.q a.A) a.nstar) (X i)‖^2

def GradientLinked (a : Application) (G : Colored a →L[ℂ] Colored a) : Prop :=
  G.IsPositive ∧ ∀ f σ, ∀ᵐ X ∂a.pathJob.geometry.law.restrict
      (Thermal.Sandwich.colorAllowed a.pathJob.geometry σ),
    ((colorInclusion a) (G f) σ) X =
      (gradientValue a X : ℂ) * ((colorInclusion a) f σ) X

def OriginalHeatLinked (a : Application) {I : Type}
    (K : Thermal.Sandwich.Hamiltonian (Original a) I) : Prop :=
  Thermal.Sandwich.HeatRegular K ∧ ∀ u : ℝ, 0 < u →
    Thermal.Sandwich.RealKernelRepresents a.pathJob.law
      ((originalInclusion a).toContinuousLinearMap.comp
        ((Thermal.Sandwich.heat K u).comp (originalInclusion a).toContinuousLinearMap.adjoint))
      (fun X Y => (Thermal.Slab.symmetricKernel (SUPT.native a.q).geometry a.q.N
        (Thermal.Slab.radius (SUPT.native a.q)) u X Y).toReal)

def ColorHeatLinked (a : Application)
    (D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry) {J : Type}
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
  ⟨K₀, ⟨K, L, M.A, G, Thermal.Slab.delta (SUPT.native a.q)⟩,
    M.V, M.U, Thermal.Slab.beta (SUPT.native a.q), a.pathJob.moment⟩

def mixedFieldKernel (a : Application) (W : R3 → ℝ) (u : ℝ)
    (σ : Thermal.Sandwich.Assignment a.q.N (a.nstar+1))
    (X Y : SFLean.Full.Defs.Paths.Start a.q.N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-u*Thermal.Sandwich.sectorGap a.pathJob.geometry σ)) *
    ∫⁻ w in {w | ∀ v : Time,
      (fun i => Thermal.Slab.canonical (SUPT.native a.q).geometry (w i v 0)) ∈
        Thermal.Sandwich.colorAllowed a.pathJob.geometry σ},
      ENNReal.ofReal (Real.exp (u*Thermal.Slab.timePotential W
        (SFLean.Full.W.F2SAN005.assemblePaths a.q.N w)))
      ∂Measure.pi (fun i => Thermal.Slab.freeBridge (SUPT.native a.q).geometry 1
        (Thermal.Sandwich.kineticCoefficient 3 σ i*u) (fun _ => X i) (fun _ => Y i))

def coloredLoop (a : Application) (W : R3 → ℝ) : ℝ≥0∞ :=
  (a.q.N.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ X, ∑ π : Equiv.Perm (Fin a.q.N),
      ∑ σ : Thermal.Sandwich.Assignment a.q.N (a.nstar+1),
        if (∀ i, σ (π i) = σ i) then
          mixedFieldKernel a W (Thermal.Slab.beta (SUPT.native a.q)) σ X (fun i => X (π i))
        else 0
      ∂Thermal.Slab.positionLaw (SUPT.native a.q).geometry a.q.N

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
        mixedFieldKernel a W (Thermal.Slab.beta (SUPT.native a.q))
          (occupationAssignment a o) X (fun i => X (π i)) else 0
      ∂Thermal.Slab.positionLaw (SUPT.native a.q).geometry a.q.N

def field (a : Application) : R3 → ℝ :=
  Thermal.Slab.colorField a.k (SUPT.native a.q) a.E a.lam (sites a.q a.A) a.nstar

def auxiliaryTrace (q : Thermal.Slab.Parameters) (A : Finset Thermal.Slab.Site)
    (n : ℕ) (u : ℝ) : ℝ≥0∞ :=
  ∫⁻ X, Thermal.Slab.auxiliaryKernel q.geometry A n (3*u) (X 0) (X 0)
    ∂Thermal.Slab.positionLaw q.geometry 1

end SFLean.Full.Contrib.AMM
