module

public import SFLean.Full.Contrib.CC01.Model.Row.Endpoints

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

theorem outer_mass {N : ℕ} (hN : 0 < N) (M : Measure (Move N))
    (side : Bool) (zminus : ℝ) :
    (Concrete.endpointRows hN M side zminus).outer univ =
      Concrete.rowIntensity M side univ := by
  change (((Concrete.rowIntensity M side).map Prod.fst).map
    (Concrete.endpointEnvironment N hN)) univ = _
  rw [Measure.map_apply (measurable_environment hN) MeasurableSet.univ, preimage_univ,
    Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem length_integrable_of_finite_intensity {N : ℕ} (M : Measure (Move N))
    (side : Bool) [IsFiniteMeasure (Concrete.rowIntensity M side)] :
    Integrable lengthReal M := by
  have hm : Measurable (lengthReal (N := N)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_snd.fst
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change (∫⁻ m, ‖lengthReal m‖ₑ ∂M) < ⊤
  have he : (fun m : Move N => ‖lengthReal m‖ₑ) =
      fun m => ENNReal.ofReal (lengthReal m) := by
    funext m
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  rw [he, ← intensity_mass M side]
  exact measure_lt_top _ _

theorem endpoint_row_identity {N : ℕ} (hN : 0 < N) (M : Measure (Move N))
    (side : Bool) (zminus : ℝ) [IsFiniteMeasure (Concrete.rowIntensity M side)] :
    rowIdentity M (Concrete.endpointRows hN M side zminus) side := by
  let R := Concrete.endpointRows hN M side zminus
  let J := Concrete.rowIntensity M side
  have hlen := length_integrable_of_finite_intensity M side
  constructor
  · rw [outer_mass, intensity_mass]
    exact (integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall (fun m : Move N => (Nat.cast_nonneg (routeLength m) :
        (0 : ℝ) ≤ lengthReal m))) hlen.aestronglyMeasurable).symm
  · intro f hf
    have heq := endpoint_disintegration hN M side zminus
    let T := fun z : (R3 × R3) × Path => (Concrete.endpointEnvironment N hN z.1,z.2)
    have hT : Measurable T := ((measurable_environment hN).comp measurable_fst).prodMk measurable_snd
    have hmap : Integrable (fun p : RowEnvironment N × Path => f (rowStart p.1,p.2))
        (J.map T) := heq ▸ hf
    have hi : Integrable (fun z : (R3 × R3) × Path => f (z.1.1,z.2)) J := by
      have h := hmap.comp_measurable hT
      simpa only [Function.comp_def, T, environment_start] using h
    obtain ⟨hsum, hint⟩ := intensity_integral M side f hi
    refine ⟨hsum, hint.trans ?_⟩
    rw [heq, integral_map hT.aemeasurable hmap.aestronglyMeasurable]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => congrArg (fun y => f (y,z.2))
      (congrArg Prod.fst (environment_endpoints hN side z.1)).symm

def OuterFiniteStatement : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ side : Bool,
    let R := if side then (Concrete.F d).targetRows else (Concrete.F d).sourceRows
    IsFiniteMeasure R.outer

theorem row_rate_of_finite (hfinite : OuterFiniteStatement) : RowRateStatement Concrete.F := by
  intro hLocal d hd side
  have hfin := hfinite hLocal d hd side
  rw [Concrete.F, Concrete.bundle_ready d hd] at hfin ⊢
  have hs := d.standing hd
  have hN : 0 < d.count := by
    have h : 1 ≤ d.count := hs.2.2.1
    omega
  let M := Concrete.moveMeasure d hs (Concrete.stateEquiv d.parameters hs)
  have hrow (b : Bool)
      (hb : IsFiniteMeasure (Concrete.endpointRows hN M b (lowerRowMass d.choices.t.val)).outer) :
      rowIdentity M (Concrete.endpointRows hN M b (lowerRowMass d.choices.t.val)) b := by
    letI : IsFiniteMeasure (Concrete.rowIntensity M b) := by
      constructor
      rw [← outer_mass hN M b (lowerRowMass d.choices.t.val)]
      exact hb.measure_univ_lt_top
    exact endpoint_row_identity hN M b _
  cases side <;> exact hrow _ hfin

theorem row_rate_of_bounds (h : Concrete.RowBoundsStatement) : RowRateStatement Concrete.F :=
  row_rate_of_finite (fun hLocal d hd side => (h hLocal d hd side).1)

end SFLean.Full.Contrib.CC01.Model.Row
