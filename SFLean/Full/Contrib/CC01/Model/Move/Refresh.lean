module

public import SFLean.Full.Contrib.CC01.Model.Concrete.Coding
public import SFLean.Proofs.Surgery.A1
public import SFLean.Proofs.Surgery.B14_Kernel

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local
open Concrete

variable (d : Context) (hs : standing d.parameters)
  (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)

theorem measurable_project : Measurable (Concrete.project d e) :=
  measurable_snd.comp (measurable_snd.comp (measurable_fst.comp e.symm.measurable))

theorem measurable_labeledMove (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a) :
    Measurable (labeledMove d hs e x a u) := by
  apply Measurable.prodMk
  · exact measurable_const.prodMk
      ((measurable_project d e).comp (measurable_embedState d.parameters x.val.1))
  · exact measurable_const

theorem measurable_refresh_move (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a) :
    Measurable (fun w : u.selected → Path =>
      labeledMove d hs e x a u
        ⟨SFLean.Surgery.ract (decodeState d.parameters x).matching u.perm,
          Function.updateFinset (decodeState d.parameters x).paths u.selected w⟩) :=
  (measurable_labeledMove d hs e x a u).comp
    (SFLean.Surgery.B14.measurable_mk _
      measurable_updateFinset)

theorem labeledMove_pair (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a) (y : LocalState d.parameters x.val.1) :
    (source (labeledMove d hs e x a u y), destination (labeledMove d hs e x a u y)) =
      (Concrete.project d e x, Concrete.project d e (embedState d.parameters x.val.1 y)) := rfl

theorem labeledMove_length (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a) (y : LocalState d.parameters x.val.1) :
    routeLength (labeledMove d hs e x a u y) = u.1.toRoute.cells.length := rfl

theorem labeledMove_three_le (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a) (y : LocalState d.parameters x.val.1) :
    3 ≤ routeLength (labeledMove d hs e x a u y) := u.1.toRoute.three_le

theorem labeledMove_label_injective (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a) (y : LocalState d.parameters x.val.1) :
    Set.InjOn (routeLabel (labeledMove d hs e x a u y))
      (Iio (routeLength (labeledMove d hs e x a u y))) := by
  intro k hk l hl he
  change k < u.1.toRoute.cells.length at hk
  change l < u.1.toRoute.cells.length at hl
  change (if h : k < u.1.toRoute.cells.length then (u.2 ⟨k,h⟩).val.val else _) =
    (if h : l < u.1.toRoute.cells.length then (u.2 ⟨l,h⟩).val.val else _) at he
  simp only [dif_pos hk, dif_pos hl] at he
  have he' : (u.2 ⟨k,hk⟩).val = (u.2 ⟨l,hl⟩).val := Subtype.ext he
  have hn := (List.nodup_ofFn.mp u.2.rows_nodup)
  exact congrArg Fin.val (hn he')

theorem labeledMeasure_pair (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a) :
    (labeledMeasure d hs e x a Γ u).map (fun m => (source m, destination m)) =
      (((Measure.pi fun i : u.selected =>
          ((seed d hs e).fiber x.val.1).K i.val
            (SFLean.Surgery.ract (decodeState d.parameters x).matching u.perm i.val)).withDensity
        (fun w => u.R (seed d hs e).router (decodeState d.parameters x).matching Γ /
          ((seed d hs e).fiber x.val.1).ZS
            (SFLean.Surgery.ract (decodeState d.parameters x).matching u.perm)
            u.selected (decodeState d.parameters x).paths *
          ((seed d hs e).fiber x.val.1).Φ u.selected
            (Function.updateFinset (decodeState d.parameters x).paths u.selected w))).map
        (fun w => (Concrete.project d e x,
          Concrete.project d e (embedState d.parameters x.val.1
            ⟨SFLean.Surgery.ract (decodeState d.parameters x).matching u.perm,
              Function.updateFinset (decodeState d.parameters x).paths u.selected w⟩)))) := by
  exact Measure.map_map measurable_fst (measurable_refresh_move d hs e x a u)

theorem lintegral_labeledMeasure (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a)
    (f : SFLean.Full.NCRI.Move d.count → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ m, f m ∂labeledMeasure d hs e x a Γ u) =
      ((seed d hs e).fiber x.val.1).qAct u.selected u.perm
        (fun τ => u.R (seed d hs e).router τ Γ)
        (fun τ ω => f (labeledMove d hs e x a u ⟨τ,ω⟩))
        (decodeState d.parameters x).matching (decodeState d.parameters x).paths := by
  let F := (seed d hs e).fiber x.val.1
  let z := decodeState d.parameters x
  let τ := SFLean.Surgery.ract z.matching u.perm
  let fresh := fun w : u.selected → Path => Function.updateFinset z.paths u.selected w
  have hφ : Measurable (fun w : u.selected → Path => F.Φ u.selected (fresh w)) :=
    (SFLean.Surgery.B14.measurable_phi F (fiber_laws d hs e x.val.1) u.selected).comp
      measurable_updateFinset
  have hread : Measurable (fun w : u.selected → Path =>
      f (labeledMove d hs e x a u ⟨τ,fresh w⟩)) :=
    hf.comp (measurable_refresh_move d hs e x a u)
  rw [labeledMeasure, lintegral_map hf (measurable_refresh_move d hs e x a u),
    lintegral_withDensity_eq_lintegral_mul]
  · change (∫⁻ w, (u.R (seed d hs e).router z.matching Γ / F.ZS τ u.selected z.paths *
        F.Φ u.selected (fresh w)) * f (labeledMove d hs e x a u ⟨τ,fresh w⟩)
        ∂Measure.pi fun i : u.selected => F.K i.val (τ i.val)) = _
    simp_rw [mul_assoc]
    calc
      _ = (u.R (seed d hs e).router z.matching Γ / F.ZS τ u.selected z.paths) *
          ∫⁻ w : u.selected → Path,
            F.Φ u.selected (fresh w) * f (labeledMove d hs e x a u ⟨τ,fresh w⟩)
            ∂Measure.pi fun i : u.selected => F.K i.val (τ i.val) :=
        lintegral_const_mul _ (hφ.mul hread)
      _ = _ := by
        simp only [SFLean.Surgery.Fiber.qAct, lmarginal, div_eq_mul_inv]
        ac_rfl
  · exact measurable_const.mul hφ
  · exact hread

theorem labeledMeasure_mass_le (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a) :
    labeledMeasure d hs e x a Γ u univ ≤
      u.R (seed d hs e).router (decodeState d.parameters x).matching Γ := by
  have h := lintegral_labeledMeasure d hs e x a Γ u (fun _ => 1) measurable_const
  simp only [lintegral_one] at h
  rw [h]
  exact SFLean.Surgery.B14.qAct_one_le _ _ _ _ _ _

theorem labeledMeasure_zero_of_rate_zero (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (u : SFLean.Surgery.LabeledRoute (seed d hs e).geom
      ((seed d hs e).rows x.val.1) a)
    (h : u.R (seed d hs e).router (decodeState d.parameters x).matching Γ = 0) :
    labeledMeasure d hs e x a Γ u = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  exact le_antisymm ((labeledMeasure_mass_le d hs e x a Γ u).trans_eq h) bot_le

end SFLean.Full.Contrib.CC01.Model.Move
