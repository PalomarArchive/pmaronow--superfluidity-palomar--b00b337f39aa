module

public import SFLean.W.SLW022.BridgePositivity
public import Mathlib.Topology.Order.DenselyOrdered

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.SLW022
open SFLean.Full.Defs.Paths

def openCube (N : ℕ) (L : Length) : Set (Start N) :=
  {X | ∀ i c, X i c ∈ Ioo 0 L.val}

theorem isOpen_openCube (N : ℕ) (L : Length) : IsOpen (openCube N L) := by
  simp only [openCube, ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  apply isOpen_iInter_of_finite
  intro c
  exact isOpen_Ioo.preimage (by fun_prop)

theorem fundamentalCube_subset_closure (N : ℕ) (L : Length) :
    fundamentalCube N L ⊆ closure (openCube N L) := by
  intro X hX
  let S : Set (Fin N → Fin 3 → ℝ) := univ.pi (fun _ => univ.pi (fun _ => Ioo 0 L.val))
  let F : (Fin N → Fin 3 → ℝ) → Start N := fun f i => WithLp.toLp 2 (f i)
  have hF : Continuous F := by fun_prop
  have hXc : (fun i c => X i c) ∈ closure S := by
    apply mem_closure_pi.mpr
    intro i hi
    apply mem_closure_pi.mpr
    intro c hc
    rw [closure_Ioo (ne_of_lt L.property)]
    exact ⟨(hX i c).1, (hX i c).2.le⟩
  have hm := mem_closure_image hF.continuousAt hXc
  apply closure_mono (s := F '' S) (t := openCube N L) ?_ hm
  rintro _ ⟨f, hf, rfl⟩
  intro i c
  exact hf i (mem_univ _) c (mem_univ _)

theorem project_representative (N : ℕ) (L : Length) (Y : Configuration N L) :
    projectConfiguration N L (representative N L Y) = Y := by
  funext i c
  exact (QuotientAddGroup.equivIcoMod L.property 0).symm_apply_apply (Y i c)

theorem representative_mem_cube (N : ℕ) (L : Length) (Y : Configuration N L) :
    representative N L Y ∈ fundamentalCube N L := by
  intro i c
  simpa [representative] using (QuotientAddGroup.equivIcoMod L.property 0 (Y i c)).property

theorem startLaw_open_preimage_positive (N : ℕ) (L : Length)
    (U : Set (Configuration N L)) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < startLaw N L (projectConfiguration N L ⁻¹' U) := by
  have : Measure.IsOpenPosMeasure (configurationLebesgue N) := configuration_open_positive N
  have hp : Continuous (projectConfiguration N L) := by
    unfold projectConfiguration project
    fun_prop
  let V := projectConfiguration N L ⁻¹' U
  have hV : IsOpen V := hU.preimage hp
  obtain ⟨Y, hY⟩ := hne
  have hrep : representative N L Y ∈ V := by
    change projectConfiguration N L (representative N L Y) ∈ U
    rwa [project_representative]
  have hc := fundamentalCube_subset_closure N L (representative_mem_cube N L Y)
  obtain ⟨X, hXV, hXC⟩ := (mem_closure_iff.mp hc) V hV hrep
  have hpos : 0 < configurationLebesgue N (V ∩ openCube N L) :=
    (hV.inter (isOpen_openCube N L)).measure_pos _ ⟨X, hXV, hXC⟩
  apply hpos.trans_le
  rw [startLaw, Measure.restrict_apply hV.measurableSet]
  apply measure_mono
  rintro X ⟨hXV, hXC⟩
  exact ⟨hXV, fun i c => ⟨(hXC i c).1.le, (hXC i c).2⟩⟩

end SFLean.Full.W.SLW022
