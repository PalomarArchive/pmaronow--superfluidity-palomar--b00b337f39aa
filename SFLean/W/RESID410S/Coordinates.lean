module

public import SFLean.W.THW003.Identification
public import SFLean.W.WSFK01.Derivatives
public import SFLean.W.RESID410.Support
public import SFLean.Full.Fix2.MAG.Closure

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID410S
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

def regroup (J : ℕ) : Config J ≃L[ℝ] (Fin J → Defs.Paths.R3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x i => WithLp.toLp 2 (x i)
      invFun := fun y i c => y i c
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem regroup_single (J : ℕ) (p : Direction J) :
    regroup J (Pi.single p.1 (Pi.single p.2 1)) =
      Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) := by
  classical
  ext i c
  change ((Pi.single p.1 (Pi.single p.2 (1 : ℝ)) : Config J) i) c =
    ((Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) :
      Fin J → Defs.Paths.R3) i) c
  by_cases hi : i = p.1
  · subst i
    by_cases hc : c = p.2
    · subst c
      simp
    · simp [hc]
  · simp [hi]

theorem liftedDerivative_eq (J : ℕ) (L : Defs.Paths.Length)
    (f : Defs.Paths.Configuration J L → ℂ)
    (hf : ContDiff ℝ ∞ (fun y : Fin J → Defs.Paths.R3 =>
      f (fun i => (SUPT.torusCharts L).project (y i))))
    (p : Direction J) (x : Defs.Paths.Configuration J L) :
    Fix2.SAND.liftedDerivative (SUPT.torusCharts L) f p x =
      OAI.HardSphere.coordDerivative J L f p x := by
  let F := fun y : Fin J → Defs.Paths.R3 =>
    f (fun i => (SUPT.torusCharts L).project (y i))
  have he : (fun y => f (OAI.HardSphere.project J L y)) = F ∘ regroup J := rfl
  unfold OAI.HardSphere.coordDerivative
  rw [he, fderiv_comp _ (hf.differentiable (by simp)).differentiableAt
    (regroup J).differentiableAt, (regroup J).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [show (regroup J).toContinuousLinearMap (Pi.single p.1 (Pi.single p.2 1)) =
    Pi.single p.1 (EuclideanSpace.basisFun (Fin 3) ℝ p.2) from regroup_single J p]
  rfl

def extendJet (q : SUPT.Job) (J : ℕ)
    (z : Thermal.Sandwich.SectorJet (d := 3) (labelledGeometry q J) (uncoloured J)) :
    Jet (energy q).geometry J :=
  (labelledExtension q J (z none), fun p => labelledExtension q J (z (some p)))

def restrictJet (q : SUPT.Job) (J : ℕ) (v : Jet (energy q).geometry J) :
    Thermal.Sandwich.SectorJet (d := 3) (labelledGeometry q J) (uncoloured J) :=
  WithLp.toLp 2 (fun p => match p with
    | none => labelledRestriction q J v.1
    | some p => labelledRestriction q J (v.2 p))

theorem continuous_extendJet (q : SUPT.Job) (J : ℕ) :
    Continuous (extendJet q J) := by
  apply Continuous.prodMk
  · exact (labelledExtension q J).continuous.comp (PiLp.continuous_apply _ _ none)
  · apply continuous_pi
    intro p
    exact (labelledExtension q J).continuous.comp (PiLp.continuous_apply _ _ (some p))

theorem continuous_restrictJet (q : SUPT.Job) (J : ℕ) :
    Continuous (restrictJet q J) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro p
  cases p <;> dsimp only <;> fun_prop

theorem restriction_extension (q : SUPT.Job) (J : ℕ) (z : LabelledSpace q J) :
    labelledRestriction q J (labelledExtension q J z) = z := by
  exact congrArg (fun T : LabelledSpace q J →L[ℂ] LabelledSpace q J => T z)
    (labelledExtension q J).adjoint_comp_self

theorem restrict_extendJet (q : SUPT.Job) (J : ℕ)
    (z : Thermal.Sandwich.SectorJet (d := 3) (labelledGeometry q J) (uncoloured J)) :
    restrictJet q J (extendJet q J z) = z := by
  apply PiLp.ext
  intro p
  cases p <;> exact restriction_extension q J _

theorem extension_toLp (q : SUPT.Job) (J : ℕ)
    (f : Defs.Paths.Configuration J (SUPT.length q) → ℂ)
    (hf : MemLp f 2 ((labelledGeometry q J).law.restrict
      (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))))
    (hg : MemLp f 2 (labelledGeometry q J).law)
    (hz : ∀ x ∉ Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J),
      f x = 0) :
    THW003.scalarTransport J (SUPT.length q)
      (labelledExtension q J (hf.toLp f)) = hg.toLp f := by
  change (THW003.scalarTransport J (SUPT.length q))
    ((THW003.scalarTransport J (SUPT.length q)).symm
      (Challenge.V2.L2Correspondence.zeroExtension (labelledGeometry q J).law
        (Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J))
        (labelledAllowed_measurable q J) (hf.toLp f))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  apply Lp.ext
  have hr := (ae_restrict_iff' (labelledAllowed_measurable q J)).mp hf.coeFn_toLp
  filter_upwards [Challenge.V2.L2Correspondence.zeroExtension_coe _ _
    (labelledAllowed_measurable q J) (hf.toLp f), hr, hg.coeFn_toLp]
    with x he hr hg
  rw [he, hg]
  by_cases hx : x ∈ Thermal.Sandwich.colorAllowed (labelledGeometry q J) (uncoloured J)
  · rw [indicator_of_mem hx, hr hx]
  · rw [indicator_of_notMem hx, hz x hx]

end SFLean.Full.W.RESID410S
