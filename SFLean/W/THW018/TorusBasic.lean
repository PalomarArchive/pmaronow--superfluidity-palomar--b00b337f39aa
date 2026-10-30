module

public import SFLean.W.THW018.ScalarCore
public import OAI.Analysis.HardSphere.Cutoffs.SmoothCutoff
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW018
open SFLean.Full.Thermal.Energy

def torusQuotientLaw (L : OAI.HardSphere.Length) (j : ℕ) :
    Measure (OAI.HardSphere.Configuration j L) :=
  (configLaw (.torus L) j).map (OAI.HardSphere.project j L)

theorem torusConfig_finite (L : OAI.HardSphere.Length) (j : ℕ) :
    IsFiniteMeasure (configLaw (.torus L) j) := by
  letI : IsFiniteMeasureOnCompacts realLaw := by dsimp [realLaw]; infer_instance
  letI : IsFiniteMeasure (realLaw.restrict (Ico 0 L.val)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Ico_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
  dsimp [configLaw, pointLaw]
  infer_instance

theorem torusQuotient_finite (L : OAI.HardSphere.Length) (j : ℕ) :
    IsFiniteMeasure (torusQuotientLaw L j) := by
  letI := torusConfig_finite L j
  dsimp [torusQuotientLaw]
  infer_instance

theorem torus_project_measurePreserving (L : OAI.HardSphere.Length) (j : ℕ) :
    MeasurePreserving (OAI.HardSphere.project j L)
      (configLaw (.torus L) j) (torusQuotientLaw L j) :=
  ⟨(OAI.HardSphere.continuous_project j L).measurable, rfl⟩

theorem torus_representative_measurable (L : OAI.HardSphere.Length) (j : ℕ) :
    Measurable (OAI.HardSphere.representative j L) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro c
  exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIco L.val 0).measurable.comp
    ((measurable_pi_apply c).comp (measurable_pi_apply i)))

theorem torus_representative_project_ae (L : OAI.HardSphere.Length) (j : ℕ) :
    (fun X => OAI.HardSphere.representative j L (OAI.HardSphere.project j L X))
      =ᵐ[configLaw (.torus L) j] id := by
  letI : SigmaFinite (realLaw.restrict (Ico 0 L.val)) := by dsimp [realLaw]; infer_instance
  have hreal : (fun x : ℝ => (AddCircle.equivIco L.val 0 (x : AddCircle L.val)).val)
      =ᵐ[realLaw.restrict (Ico 0 L.val)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    have h := AddCircle.equivIco_coe_eq (p := L.val) (a := 0) (by simpa using hx)
    exact congrArg Subtype.val h
  have hpoint := Measure.ae_eq_pi (fun _ : Fin 3 => hreal)
  exact Measure.ae_eq_pi (fun _ : Fin j => hpoint)

theorem torus_representative_measurePreserving (L : OAI.HardSphere.Length) (j : ℕ) :
    MeasurePreserving (OAI.HardSphere.representative j L)
      (torusQuotientLaw L j) (configLaw (.torus L) j) := by
  refine ⟨torus_representative_measurable L j, ?_⟩
  rw [torusQuotientLaw, Measure.map_map (torus_representative_measurable L j)
    (OAI.HardSphere.continuous_project j L).measurable]
  exact (Measure.map_congr (torus_representative_project_ae L j)).trans (Measure.map_id)

def torusPullback (L : OAI.HardSphere.Length) (j : ℕ) :
    Lp ℂ 2 (torusQuotientLaw L j) →ₗᵢ[ℂ] Scalar (.torus L) j :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (torus_project_measurePreserving L j)

theorem torusPullback_surjective (L : OAI.HardSphere.Length) (j : ℕ) :
    Function.Surjective (torusPullback L j) := by
  intro f
  let h := Lp.compMeasurePreserving (OAI.HardSphere.representative j L)
    (torus_representative_measurePreserving L j) f
  refine ⟨h, ?_⟩
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving h (torus_project_measurePreserving L j)
  have h2 := (torus_project_measurePreserving L j).quasiMeasurePreserving.ae_eq
    (Lp.coeFn_compMeasurePreserving f (torus_representative_measurePreserving L j))
  filter_upwards [h1, h2, torus_representative_project_ae L j] with X hX hY hZ
  exact hX.trans (hY.trans (congrArg (fun Y => f Y) hZ))

theorem torus_allowed_project (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ)
    (X : Config j) : X ∈ allowed (.torus L) r j univ ↔
      OAI.HardSphere.project j L X ∈ OAI.HardSphere.allowed j L r := by
  simp only [allowed, physicalRegion, mem_setOf_eq, mem_inter_iff, mem_univ,
    true_and, forall_const, distance, OAI.HardSphere.allowed]
  constructor
  · exact fun h i k hik => h.2 i k (ne_of_lt hik)
  · intro h
    refine ⟨by simp, ?_⟩
    intro i k hik
    rcases lt_or_gt_of_ne hik with hlt | hgt
    · exact h i k hlt
    · have hd := h k i hgt
      have he : OAI.HardSphere.torusDistance L (OAI.HardSphere.project j L X k)
          (OAI.HardSphere.project j L X i) =
          OAI.HardSphere.torusDistance L (OAI.HardSphere.project j L X i)
            (OAI.HardSphere.project j L X k) := by
        simp only [OAI.HardSphere.torusDistance, dist_comm]
      exact he ▸ hd

theorem torus_lift_periodic (L : OAI.HardSphere.Length) (j : ℕ)
    (f : OAI.HardSphere.Configuration j L → ℂ) :
    periodic (.torus L) j (fun X => f (OAI.HardSphere.project j L X)) := by
  intro z X
  apply congrArg f
  funext i c
  change ((X i c + L.val * (z i c : ℝ) : ℝ) : AddCircle L.val) = (X i c : AddCircle L.val)
  rw [AddCircle.coe_add]
  have hz : ((L.val * (z i c : ℝ) : ℝ) : AddCircle L.val) = 0 := by
    rw [mul_comm, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]
  rw [hz, add_zero]

theorem torus_smooth_mem_scalarCore (L : OAI.HardSphere.Length) (r : ℝ) (j : ℕ)
    (f : OAI.HardSphere.Configuration j L → ℂ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun X : Config j => f (OAI.HardSphere.project j L X)))
    (hs : tsupport f ⊆ OAI.HardSphere.allowed j L r)
    (hLp : MemLp f 2 (torusQuotientLaw L j)) :
    torusPullback L j (hLp.toLp f) ∈ scalarCoreSubmodule (.torus L) r j false := by
  letI := torusQuotient_finite L j
  let H := fun X : Config j => f (OAI.HardSphere.project j L X)
  let hH := hLp.comp_measurePreserving (torus_project_measurePreserving L j)
  have hd (p : Direction j) : MemLp (derivative j H p) 2 (configLaw (.torus L) j) := by
    have hdq : MemLp (OAI.HardSphere.coordDerivative j L f p) 2 (torusQuotientLaw L j) :=
      (OAI.HardSphere.continuous_coordDerivative hf p).memLp_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    convert hdq.comp_measurePreserving (torus_project_measurePreserving L j) using 1
    funext X
    exact (OAI.HardSphere.coordDerivative_project f p X).symm
  refine ⟨(hH.toLp H, fun p => (hd p).toLp _), ?_, rfl⟩
  refine ⟨H, hf, torus_lift_periodic L j f, trivial, ?_, by simp, hH, hd, rfl⟩
  intro X hX
  apply (torus_allowed_project L r j X).mpr
  exact hs ((tsupport_comp_subset_preimage f (OAI.HardSphere.continuous_project j L)) hX)

end SFLean.Full.W.THW018
