module

public import SFLean.W.CMM30.Integration

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.Contrib.CMM30
open SFLean.Full.Contrib.CMM
open SFLean.Full.W.CMM30
open SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths (R3 Start)

def speciesKernel (a : Application) (W : R3 → ℝ)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1))) :
    Start (blockSize a o c) → Start (blockSize a o c) → ℝ≥0∞ :=
  match c with
  | none => fun X Y => fieldKernel a.q.geometry
      (a.q.N-occupationTotal a o) (radius a.q) (beta a.q) W X Y
  | some n => fun X Y =>
      ENNReal.ofReal (Real.exp (-beta a.q*gap a.constants a.q n*(o n).val)) *
        ∏ i : Fin (o n).val, auxiliaryFieldKernel a.q.geometry (a.sites)
          n (beta a.q) W (X i) (Y i)

def speciesCanonical (a : Application) (W : R3 → ℝ)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (c : Option (Fin (a.nstar+1))) : ℝ≥0∞ :=
  ((blockSize a o c).factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ X, ∑ π : Equiv.Perm (Fin (blockSize a o c)), speciesKernel a W o c X (fun i => X (π i))
      ∂positionLaw a.q.geometry (blockSize a o c)

def MixedFieldSpeciesStatement : Prop :=
  ∀ a : Application, a.Valid → ∀ W : R3 → ℝ, boundedField a.q.geometry W →
    ∀ o : Fin (a.nstar+1) → Fin (a.q.N+1), ∀ ho : occupationTotal a o ≤ a.q.N,
    ∀ X Y : Start a.q.N,
    mixedFieldKernel a W (beta a.q) (occupationAssignment a o) X Y =
      ∏ c : Option (Fin (a.nstar+1)), speciesKernel a W o c
        (splitStart a o ho X c) (splitStart a o ho Y c)

end SFLean.Full.Contrib.CMM30
