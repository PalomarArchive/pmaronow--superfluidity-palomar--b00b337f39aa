module

public import SFLean.W.DEDUP06.Measure
public import SFLean.W.ARM18.Symmetry

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.DEDUP06

open SFLean.Full.Thermal.Energy

theorem tail_quasiPreserving (g : Geometry) (j : ℕ) :
    Measure.QuasiMeasurePreserving (Fin.tail : Config (j+1) → Config j)
      (configLaw g (j+1)) (configLaw g j) := by
  let _ := THW008.pointLaw_sigmaFinite g
  let _ := THW008.configLaw_sigmaFinite g j
  have h : Measure.QuasiMeasurePreserving
      (Prod.fst ∘ (ARM18.insertionEquiv j).symm)
      (configLaw g (j+1)) (configLaw g j) :=
    Measure.quasiMeasurePreserving_fst.comp
      (insertion_preserving g j).symm.quasiMeasurePreserving
  convert h using 1
  funext Y
  simpa only [ARM18.insertionEquiv_apply, Fin.tail_cons, Function.comp_apply] using
    (congrArg Fin.tail ((ARM18.insertionEquiv j).apply_symm_apply Y)).symm

theorem insertion_old_symmetry {g : Geometry} {j : ℕ} {r : ℝ}
    {w : Orbital} {u : Jet g j} {v : Jet g (j+1)}
    (hv : insertionRelation r w u v)
    (hu : ∀ π : Equiv.Perm (Fin j),
      (fun X => u.1 (fun i => X (π i))) =ᵐ[configLaw g j] u.1) :
    ∀ π : Equiv.Perm (Fin j),
      (fun Y => v.1 (Fin.cons (Y 0) (fun i => Fin.tail Y (π i))))
        =ᵐ[configLaw g (j+1)] v.1 := by
  intro π
  have hp := (THW039.measurePreserving_permuteConfig
    g (ARM18.extendPermutation π)).quasiMeasurePreserving.ae hv
  have ht := (tail_quasiPreserving g j).ae (hu π)
  filter_upwards [hp, ht, hv] with Y hpY htY hvY
  rw [ARM18.permute_extend] at hpY
  simp only [Fin.tail_cons, Fin.cons_zero, ARM18.normalizedOrbital_permute] at hpY
  exact hpY.trans (by rw [htY]; exact hvY.symm)

end SFLean.Full.W.DEDUP06
