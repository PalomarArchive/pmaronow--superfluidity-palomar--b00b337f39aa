module

public import SFLean.Full.Contrib.CMM25.Cut

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM25
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab

theorem physicalRegion_isOpen (q : Parameters) (hq : basicRanges q) :
    IsOpen (physicalRegion q.geometry) := by
  have hg := hq.1
  cases hgeo : q.geometry with
  | torus L => exact isOpen_univ
  | container U =>
    simp only [hgeo, geometricRanges] at hg
    exact hg.1

theorem boundedField_canonical {g : Geometry} {W : R3 → ℝ}
    (hW : boundedField g W) (x : R3) : W (canonical g x) = W x := by
  cases g with
  | container U => rfl
  | torus L =>
    have hp : projectConfiguration 1 L (fun _ => x) =
        projectConfiguration 1 L (fun _ => canonical (.torus L) x) := by
      funext i
      exact (F2SAN005.project_canonical L x).symm
    obtain ⟨k, hk⟩ := PATH010.exists_lattice_shift 1 L
      (fun _ => x) (fun _ => canonical (.torus L) x) hp
    have he : canonical (.torus L) x = x + L.val • integerVector (k 0) := by
      have hi := congrFun hk (0 : Fin 1)
      exact hi
    rw [he]
    exact hW.2.2 x (k 0)

theorem measurable_canonical (g : Geometry) : Measurable (canonical g) := by
  cases g with
  | container U => exact measurable_id
  | torus L =>
    let : Fact (0 < L.val) := ⟨L.property⟩
    unfold canonical
    apply (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp
    apply Measurable.of_eval
    intro c
    exact measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIco L.val 0).measurable.comp
        ((AddCircle.continuous_mk' L.val).measurable.comp (by fun_prop)))

theorem measurable_configurationAt (g : Geometry) (J : ℕ) (t : Time) :
    Measurable (fun x : Path J => configurationAt g x t) := by
  apply Measurable.of_eval
  intro i
  exact (measurable_canonical g).comp
    ((measurable_pi_apply i).comp (ContinuousMap.measurable_eval t))

theorem field_sum_configurationAt {g : Geometry} {J : ℕ} {W : R3 → ℝ}
    (hW : boundedField g W) (x : Path J) (t : Time) :
    (∑ i : Fin J, W (configurationAt g x t i)) = ∑ i : Fin J, W (x t i) := by
  apply Finset.sum_congr rfl
  intro i _
  exact boundedField_canonical hW (x t i)

end SFLean.Full.W.CMM25
