module

public import SFLean.W.AMM18.Geometry
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.AMM18
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich (realLaw)

def openCube (N : ℕ) (L : Length) : Set (Start N) :=
  {x | ∀ i c, x i c ∈ Ioo 0 L.val}

theorem openCube_open (N : ℕ) (L : Length) : IsOpen (openCube N L) := by
  simp only [openCube, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun c =>
    isOpen_Ioo.preimage (by fun_prop)

theorem openCube_subset (N : ℕ) (L : Length) : openCube N L ⊆ fundamentalCube N L :=
  fun _ h i c => ⟨(h i c).1.le, (h i c).2⟩

theorem canonical_eq_of_mem_cube {N : ℕ} {L : Length} {x : Start N}
    (hx : x ∈ fundamentalCube N L) :
    (fun i => Thermal.Slab.canonical (.torus L) (x i)) = x := by
  funext i
  apply PiLp.ext
  intro c
  exact congrArg Subtype.val (AddCircle.equivIco_coe_eq (by simpa using hx i c))

theorem openCube_ae (N : ℕ) (L : Length) : ∀ᵐ x ∂startLaw N L, x ∈ openCube N L := by
  have : SigmaFinite realLaw := by unfold realLaw; infer_instance
  have : NullSingletonClass realLaw := by unfold realLaw; infer_instance
  have : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  have hcoord : MeasurePreserving (@WithLp.ofLp 2 (Fin 3 → ℝ)) euclideanLebesgue
      (Measure.pi (fun _ : Fin 3 => realLaw)) := by
    simpa only [euclideanLebesgue, realLaw, OrthonormalBasis.addHaar_eq_volume,
      MeasureTheory.volume_pi] using
      PiLp.volume_preserving_ofLp (Fin 3)
  have hpi : ∀ᵐ y ∂Measure.pi (fun _ : Fin 3 => realLaw), ∀ c : Fin 3, y c ≠ 0 :=
    ae_all_iff.mpr fun c =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 3 => realLaw) (i := c)).eventually
        (Measure.ae_ne realLaw 0)
  have hn : ∀ᵐ y ∂euclideanLebesgue, ∀ c : Fin 3, y c ≠ 0 :=
    hcoord.quasiMeasurePreserving.ae hpi
  have hN : ∀ᵐ x ∂configurationLebesgue N, ∀ i c, x i c ≠ 0 :=
    ae_all_iff.mpr fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin N => euclideanLebesgue) (i := i)).eventually hn
  have hcell : MeasurableSet (fundamentalCube N L) :=
    measurableSet_forall fun i => measurableSet_forall fun c =>
      measurableSet_Ico.preimage (by fun_prop)
  filter_upwards [ae_restrict_mem hcell, ae_restrict_of_ae hN] with x hx h0
  exact fun i c => ⟨lt_of_le_of_ne (hx i c).1 (Ne.symm (h0 i c)), (hx i c).2⟩

end SFLean.Full.W.AMM18
