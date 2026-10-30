module

public import SFLean.W.FRONT202O.ContainerHeat
public import SFLean.W.RESID412S.Euclidean

@[expose] public section

/-! The CC01 container kernel of `U ∩ O`, in native coordinates, is the literal
native half-row. Consequently the fixed local heat acts by that row. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.FRONT202O
open SFLean.Full.Thermal.Energy
open SFLean.Full.Operators (physicalSpace scalar ContainerL2 containerSpace)
open SFLean.Full.W.THW007 SFLean.Full.W.RESID320 SFLean.Full.W.RESID413S

theorem configurationStart_coords (X : Config 1) :
    Fix2.OP.configurationStart ((CFD04.coordinateEquiv 1).symm X) =
      fun _ => WithLp.toLp 2 (X 0) := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  rfl

theorem containerSurvives_local (U O : Set Point) :
    Defs.Paths.containerSurvives 1 Fix2.OP.unitLength 1 (regionR3 (U ∩ O)) =
      {p | ∀ t, (fun c => p t 0 c) ∈ U ∩ O} := by
  ext p
  simp only [Defs.Paths.containerSurvives, Defs.Paths.containerAllowed,
    Defs.Paths.dilatedContainer, Fix2.OP.unitLength, one_smul, image_id', mem_ofPred_eq]
  constructor
  · intro h t
    exact (h t).1 0
  · intro h t
    refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact h t

theorem containerKernelMass_local (U O : Set Point) (β : Defs.Paths.Duration)
    (X Y : Config 1) :
    Fix2.OP.containerKernelMass 1 (regionR3 (U ∩ O)) 1 β
        ((CFD04.coordinateEquiv 1).symm X) ((CFD04.coordinateEquiv 1).symm Y) =
      Contrib.ACAL17.killedPointMass (U ∩ O) β (X 0) (Y 0) := by
  unfold Fix2.OP.containerKernelMass Contrib.ACAL17.killedPointMass
  rw [Fintype.sum_subsingleton _ 1]
  simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_mul, Equiv.Perm.coe_one, id]
  rw [configurationStart_coords X, configurationStart_coords Y, containerSurvives_local]

theorem containerKernel_local (U O : Set Point) (s : Defs.Paths.Duration) (X Y : Config 1) :
    Fix2.OP.containerKernel 1 (regionR3 (U ∩ O)) 1 (s.val / 2)
        ((CFD04.coordinateEquiv 1).symm X) ((CFD04.coordinateEquiv 1).symm Y) =
      Contrib.RESID321.nativeHalfRow (.container U) O s X Y := by
  have hs : 0 < s.val / 2 := half_pos s.2
  rw [RESID321.nativeHalfRow_eq]
  simp only [Fix2.OP.containerKernel, dite_eq_left hs]
  rw [containerKernelMass_local]
  rfl

theorem localHeat_container_ae (U O : Set Point) (hU : IsOpen (regionR3 (U ∩ O)))
    (hb : Bornology.IsBounded (regionR3 (U ∩ O))) (hne : (U ∩ O).Nonempty)
    (s : Defs.Paths.Duration) (f : LocalCarrier U O) :
    ∀ᵐ X ∂configLaw (.container U) 1,
      (localHeat (.container U) O (s.val / 2) f : Scalar (.container U) 1) X =
        ∫ Y, Contrib.RESID321.nativeHalfRow (.container U) O s X Y *
          (f : Scalar (.container U) 1) Y ∂configLaw (.container U) 1 := by
  have hs : 0 < s.val / 2 := half_pos s.2
  have hσ : MeasurePreserving (CFD04.coordinateEquiv 1).symm (configLaw (.container U) 1)
      (Operators.ambientLaw 1) := CFD04.coordinates_symm_preserving 1
  rw [← localTransition_eq_localHeat U O hU hb hne _ hs, localTransition_apply,
    localCarrierEquiv_symm_coe]
  set e := localCarrierEquiv U O
  set h := CC01.CFK.transition 1 (regionR3 (U ∩ O)) 1 hU hb (s.val / 2) (e f)
  have hh : h = CC01.CFK.action 1 (regionR3 (U ∩ O)) 1 hU hb (s.val / 2) hs (e f) :=
    CC01.CFK.transition_pos 1 (regionR3 (U ∩ O)) 1 hU hb _ hs _
  have h1 : (((localScalarEquiv U O).symm (h : ContainerL2 1) : Scalar (.container U) 1) :
      Config 1 → ℂ) =ᵐ[configLaw (.container U) 1]
        fun X => (h : ContainerL2 1) ((CFD04.coordinateEquiv 1).symm X) :=
    Lp.coeFn_compMeasurePreserving (h : ContainerL2 1) hσ
  have h2 := hσ.quasiMeasurePreserving.ae
    (CC01.CFK.action_ae 1 (regionR3 (U ∩ O)) 1 hU hb (s.val / 2) hs (e f))
  have h3 : ∀ᵐ Y ∂configLaw (.container U) 1,
      (e f : ContainerL2 1) ((CFD04.coordinateEquiv 1).symm Y) =
        (f : Scalar (.container U) 1) Y :=
    hσ.quasiMeasurePreserving.ae (CFD04.scalarTransport_rep (regionR3 (U ∩ O)) 1
      (f : Scalar (.container U) 1))
  filter_upwards [h1, h2] with X hX1 hX2
  rw [hX1, hh, hX2, ← hσ.integral_comp']
  apply integral_congr_ae
  filter_upwards [h3] with Y hY
  rw [hY, containerKernel_local]

end SFLean.Full.W.FRONT202O
