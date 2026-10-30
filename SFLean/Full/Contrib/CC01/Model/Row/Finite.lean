module

public import SFLean.Full.Contrib.CC01.Model.Row.Rate
public import SFLean.Full.Contrib.CC01.Model.Move.Mixture

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem length_le_count {N : ℕ} (m : SFLean.Full.NCRI.Move N)
    (h : Set.InjOn (routeLabel m) (Iio (routeLength m))) : routeLength m ≤ N := by
  have hi : Function.Injective (fun k : Fin (routeLength m) => routeLabel m k.val) := by
    intro k l hkl
    exact Fin.ext (h k.isLt l.isLt hkl)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hi

theorem labeled_length_le_count (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (x : Concrete.Coordinates d.parameters) (a : ℕ)
    (Γ : SFLean.Full.Routes.AreaSeed d.H)
    (u : SFLean.Surgery.LabeledRoute (Concrete.seed d hs e).geom
      ((Concrete.seed d hs e).rows x.val.1) a) :
    ∀ᵐ m ∂Concrete.labeledMeasure d hs e x a Γ u, routeLength m ≤ d.count := by
  unfold Concrete.labeledMeasure
  apply (ae_map_iff (Move.measurable_refresh_move d hs e x a u).aemeasurable
    (measurableSet_le measurable_snd.fst measurable_const)).2
  exact Filter.Eventually.of_forall fun w => length_le_count _
    (Move.labeledMove_label_injective d hs e x a u _)

theorem refresh_length_le_count (d : Context) (hs : standing d.parameters)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters) (a : ℕ)
    (z : Concrete.Coordinates d.parameters × SFLean.Full.Routes.AreaSeed d.H) :
    ∀ᵐ m ∂Move.refreshFamily d hs e a z, routeLength m ≤ d.count := by
  unfold Move.refreshFamily
  split_ifs
  · exact ae_finsetSum_measure_iff.mpr fun u _ => labeled_length_le_count d hs e z.1 a z.2 u
  · simp

theorem move_length_le_count (d : Context) (hd : d.ready)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (hm : ∀ a ∈ Finset.Icc 1 (Concrete.seed d (d.standing hd) e).m,
      Measurable (Move.refreshFamily d (d.standing hd) e a)) :
    ∀ᵐ m ∂Concrete.moveMeasure d (d.standing hd) e, routeLength m ≤ d.count := by
  unfold Concrete.moveMeasure
  apply Measure.ae_smul_measure
  apply ae_finsetSum_measure_iff.mpr
  intro a ha
  apply SFLean.Full.W.LNX034.ae_bind_of_ae _ _ (hm a ha)
  · exact measurableSet_le measurable_snd.fst measurable_const
  · exact Filter.Eventually.of_forall (refresh_length_le_count d (d.standing hd) e a)

theorem move_length_integrable (d : Context) (hd : d.ready)
    (e : Marked d.parameters ≃ᵐ Concrete.Coordinates d.parameters)
    (hm : ∀ a ∈ Finset.Icc 1 (Concrete.seed d (d.standing hd) e).m,
      Measurable (Move.refreshFamily d (d.standing hd) e a)) :
    Integrable lengthReal (Concrete.moveMeasure d (d.standing hd) e) := by
  letI := Move.moveMeasure_finite d hd e hm
  apply Integrable.of_bound (Move.measurable_lengthReal d.count).aestronglyMeasurable
    (d.count : ℝ)
  filter_upwards [move_length_le_count d hd e hm] with m hm
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (routeLength m))]
  change (routeLength m : ℝ) ≤ (d.count : ℝ)
  exact_mod_cast hm

theorem outer_finite_of_refresh_measurable (hm : Move.RefreshMeasurableStatement) :
    OuterFiniteStatement := by
  intro hLocal d hd side
  have hs := d.standing hd
  let e := Concrete.stateEquiv d.parameters hs
  have hl := move_length_integrable d hd e (hm hLocal d hd)
  have hN : 0 < d.count := by
    have h : 1 ≤ d.count := hs.2.2.1
    omega
  have houter (b : Bool) : IsFiniteMeasure (Concrete.endpointRows hN
      (Concrete.moveMeasure d hs e) b (lowerRowMass d.choices.t.val)).outer := by
    constructor
    rw [outer_mass]
    exact (intensity_finite _ b hl).measure_univ_lt_top
  rw [Concrete.F, Concrete.bundle_ready d hd]
  cases side <;> exact houter _

theorem row_rate_of_refresh_measurable (hm : Move.RefreshMeasurableStatement) :
    RowRateStatement Concrete.F := row_rate_of_finite (outer_finite_of_refresh_measurable hm)

end SFLean.Full.Contrib.CC01.Model.Row
