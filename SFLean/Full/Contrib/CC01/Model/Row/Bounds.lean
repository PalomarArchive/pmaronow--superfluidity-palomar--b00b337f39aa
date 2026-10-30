module

public import SFLean.Full.Contrib.CC01.Model.Row.Finite
public import SFLean.Full.Contrib.CC01.Model.Row.Domination

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

theorem environment_embedding {N : ℕ} (hN : 0 < N) :
    MeasurableEmbedding (Concrete.endpointEnvironment N hN) := by
  letI : StandardBorelSpace (ConfigurationPath N) := inferInstance
  letI : StandardBorelSpace (ℕ → Cell) := inferInstance
  letI : StandardBorelSpace (ℕ → Fin N) := inferInstance
  letI : StandardBorelSpace (Move N) := inferInstance
  letI : StandardBorelSpace (RowEnvironment N) := inferInstance
  letI : MeasurableSpace.CountablySeparated (RowEnvironment N) := inferInstance
  apply (measurable_environment hN).measurableEmbedding
  intro z w h
  have he := congrArg (fun e : RowEnvironment N => (rowStart e,rowEnd false e)) h
  simpa only [environment_endpoints] using he

theorem endpoint_row_bounds {N : ℕ} (hN : 0 < N) (M : Measure (Move N))
    (side : Bool) (zminus : ℝ) (δ : Duration)
    [IsFiniteMeasure (Concrete.rowIntensity M side)]
    (hbound : ∀ᵐ z ∂(Concrete.rowIntensity M side).fst,
      dist z.1 z.2 ≤ 40 ∧ ENNReal.ofReal (zminus/2) •
        Concrete.endpointKernel (Concrete.rowIntensity M side) z ≤ bridgeMeasure δ z.1 z.2) :
    let R := Concrete.endpointRows hN M side zminus
    IsFiniteMeasure R.outer ∧ ∀ᵐ e ∂ R.outer,
      dist (rowStart e) (rowEnd side e) ≤ 40 ∧
        R.raw e ≤ bridgeMeasure δ (rowStart e) (rowEnd side e) := by
  constructor
  · change IsFiniteMeasure (((Concrete.rowIntensity M side).map Prod.fst).map
      (Concrete.endpointEnvironment N hN))
    infer_instance
  · change ∀ᵐ e ∂(Concrete.rowIntensity M side).fst.map (Concrete.endpointEnvironment N hN), _
    apply (environment_embedding hN).ae_map_iff.mpr
    filter_upwards [hbound] with z hz
    change dist (rowStart (Concrete.endpointEnvironment N hN z))
      (rowEnd side (Concrete.endpointEnvironment N hN z)) ≤ 40 ∧
      ENNReal.ofReal (zminus/2) • Concrete.endpointKernel (Concrete.rowIntensity M side)
        (rowStart (Concrete.endpointEnvironment N hN z),
          rowEnd side (Concrete.endpointEnvironment N hN z)) ≤
        bridgeMeasure δ (rowStart (Concrete.endpointEnvironment N hN z))
          (rowEnd side (Concrete.endpointEnvironment N hN z))
    rw [environment_endpoints, environment_start, environment_end]
    exact hz

/-- The remaining bound is for the actual weighted endpoint/path intensity. -/
def EndpointBoundsStatement : Prop :=
  Local.PackageStatement → ∀ d, d.ready → ∀ side : Bool,
    let J := Concrete.rowIntensity (Concrete.F d).moves side
    ∀ᵐ z ∂J.fst, dist z.1 z.2 ≤ 40 ∧
      ENNReal.ofReal (lowerRowMass d.choices.t.val/2) • Concrete.endpointKernel J z ≤
        bridgeMeasure d.duration z.1 z.2

theorem row_bounds_of_finite_and_endpoints (hfinite : OuterFiniteStatement)
    (hbound : EndpointBoundsStatement) : Concrete.RowBoundsStatement := by
  intro hLocal d hd side
  have hf := hfinite hLocal d hd side
  have hb := hbound hLocal d hd side
  rw [Concrete.F, Concrete.bundle_ready d hd] at hf hb ⊢
  have hs := d.standing hd
  have hN : 0 < d.count := by
    have h : 1 ≤ d.count := hs.2.2.1
    omega
  let M := Concrete.moveMeasure d hs (Concrete.stateEquiv d.parameters hs)
  have hrow (b : Bool)
      (hf : IsFiniteMeasure (Concrete.endpointRows hN M b (lowerRowMass d.choices.t.val)).outer)
      (hb : ∀ᵐ z ∂(Concrete.rowIntensity M b).fst, dist z.1 z.2 ≤ 40 ∧
        ENNReal.ofReal (lowerRowMass d.choices.t.val/2) •
          Concrete.endpointKernel (Concrete.rowIntensity M b) z ≤ bridgeMeasure d.duration z.1 z.2) := by
    letI : IsFiniteMeasure (Concrete.rowIntensity M b) := by
      constructor
      rw [← outer_mass hN M b (lowerRowMass d.choices.t.val)]
      exact hf.measure_univ_lt_top
    exact endpoint_row_bounds hN M b (lowerRowMass d.choices.t.val) d.duration hb
  cases side <;> exact hrow _ hf hb

theorem row_bounds_of_refresh_and_endpoints (hm : Move.RefreshMeasurableStatement)
    (hbound : EndpointBoundsStatement) : Concrete.RowBoundsStatement :=
  row_bounds_of_finite_and_endpoints (outer_finite_of_refresh_measurable hm) hbound

end SFLean.Full.Contrib.CC01.Model.Row
