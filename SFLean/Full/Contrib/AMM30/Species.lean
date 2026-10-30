module

public import SFLean.W.AMM30.Integration

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.AMM30
open SFLean.Full.Contrib.AMM
open SFLean.Full.W.AMM30
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start)

def speciesKernel (a : Application) (W : R3 → ℝ)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1))) :
    Start (blockSize a o c) → Start (blockSize a o c) → ℝ≥0∞ :=
  match c with
  | none => fun X Y => fieldKernel (SUPT.native a.q).geometry
      (a.q.N-occupationTotal a o) (radius (SUPT.native a.q)) (beta (SUPT.native a.q)) W X Y
  | some n => fun X Y =>
      ENNReal.ofReal (Real.exp (-beta (SUPT.native a.q)*gap a.k (SUPT.native a.q) n*(o n).val)) *
        ∏ i : Fin (o n).val, auxiliaryFieldKernel (SUPT.native a.q).geometry (sites a.q a.A)
          n (beta (SUPT.native a.q)) W (X i) (Y i)

def speciesCanonical (a : Application) (W : R3 → ℝ)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1))) : ℝ≥0∞ :=
  ((blockSize a o c).factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ X, ∑ π : Equiv.Perm (Fin (blockSize a o c)), speciesKernel a W o c X (fun i => X (π i))
      ∂positionLaw (SUPT.native a.q).geometry (blockSize a o c)

def MixedFieldSpeciesStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ W : R3 → ℝ, boundedField (SUPT.native a.q).geometry W →
    ∀ o : Fin (a.nstar+1) → Fin (a.q.N+1), ∀ ho : occupationTotal a o ≤ a.q.N,
    ∀ X Y : Start a.q.N,
    mixedFieldKernel a W (beta (SUPT.native a.q)) (occupationAssignment a o) X Y =
      ∏ c : Option (Fin (a.nstar+1)), speciesKernel a W o c
        (splitStart a o ho X c) (splitStart a o ho Y c)

end SFLean.Full.Contrib.AMM30
