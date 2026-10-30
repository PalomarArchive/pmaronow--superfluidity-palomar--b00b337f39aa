module

public import SFLean.Full.Routes.Core
public import OAI.Analysis.HardSphere.Geometry.Vertex

@[expose] public section

noncomputable section
namespace SFLean.Full.W.RTW082
open SFLean.Full.Routes

abbrev donorVertex := OAI.HardSphere.Lattice.Vertex

def integerCoords (x : Vertex) : donorVertex := fun i => intCoord x i

@[simp] theorem ofInt_integerCoords (x : Vertex) : ofInt (integerCoords x) = x := by
  cases x
  rfl

@[simp] theorem integerCoords_ofInt (x : donorVertex) : integerCoords (ofInt x) = x := rfl

theorem integerCoords_injective : Function.Injective integerCoords := by
  intro x y h
  simpa using congrArg ofInt h

theorem ofInt_injective : Function.Injective ofInt := by
  intro x y h
  exact congrArg integerCoords h

end SFLean.Full.W.RTW082
