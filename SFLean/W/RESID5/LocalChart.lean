module

public import SFLean.W.RESID409.Geometry
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Covering.AddCircle

@[expose] public section

noncomputable section
open Set

namespace SFLean.Full.W.RESID5

 theorem finite_product_localHomeomorph {ι : Type*} [Finite ι]
    {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (f : ∀ i, X i → Y i) (hf : ∀ i, IsLocalHomeomorph (f i)) :
    IsLocalHomeomorph (fun (x : ∀ i, X i) i => f i (x i)) := by
  classical
  apply IsLocalHomeomorph.mk
  intro x
  choose e hx he using fun i => hf i (x i)
  refine ⟨OpenPartialHomeomorph.pi e, (fun i _ => hx i), ?_⟩
  intro y hy
  ext i
  exact congrFun (he i) (y i)

 theorem LabelledLocalChartStatement_holds :
    SFLean.Full.Contrib.RESID409.LabelledLocalChartStatement := by
  intro q
  let L := SFLean.Full.Contrib.SUPT.length q
  let : Fact (0 < L.val) := ⟨L.property⟩
  exact (finite_product_localHomeomorph
    (fun _ : Fin 3 => fun x : ℝ => (x : AddCircle L.val))
    (fun _ => AddCircle.isLocalHomeomorph_coe L.val)).comp
      (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isLocalHomeomorph

 theorem LabelledDeckIsometryStatement_holds :
    SFLean.Full.Contrib.RESID409.LabelledDeckIsometryStatement :=
  SFLean.Full.W.RESID409.labelled_deck_isometry

end SFLean.Full.W.RESID5
