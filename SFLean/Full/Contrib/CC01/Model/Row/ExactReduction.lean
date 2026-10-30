module

public import SFLean.Full.Contrib.CC01.Model.Row.JointReduction

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

theorem joint_of_endpoint_row_bounds {N : ℕ} (hN : 0 < N) (M : Measure (Move N))
    (side : Bool) (zminus : ℝ) (δ : Duration)
    (h : let R := Concrete.endpointRows hN M side zminus
      IsFiniteMeasure R.outer ∧ ∀ᵐ e ∂ R.outer,
        dist (rowStart e) (rowEnd side e) ≤ 40 ∧
          R.raw e ≤ bridgeMeasure δ (rowStart e) (rowEnd side e)) :
    let J := Concrete.rowIntensity M side
    IsFiniteMeasure J ∧ ENNReal.ofReal (zminus/2) • J ≤ J.fst.compProd (boundedRowKernel δ) := by
  let J := Concrete.rowIntensity M side
  letI : IsFiniteMeasure J := by
    constructor
    rw [← outer_mass hN M side zminus]
    exact h.1.measure_univ_lt_top
  refine ⟨inferInstance, scaled_joint_le_of_bounds δ _ ENNReal.ofReal_ne_top J ?_⟩
  have hae := h.2
  change ∀ᵐ e ∂J.fst.map (Concrete.endpointEnvironment N hN), _ at hae
  have hread := (environment_embedding hN).ae_map_iff.mp hae
  have hkernel : Concrete.endpointKernel J = J.condKernel :=
    dite_eq_left (inferInstance : IsFiniteMeasure J)
  filter_upwards [hread] with z hz
  change dist (rowStart (Concrete.endpointEnvironment N hN z))
      (rowEnd side (Concrete.endpointEnvironment N hN z)) ≤ 40 ∧
    ENNReal.ofReal (zminus/2) • Concrete.endpointKernel J
      (rowStart (Concrete.endpointEnvironment N hN z),rowEnd side (Concrete.endpointEnvironment N hN z)) ≤
    bridgeMeasure δ (rowStart (Concrete.endpointEnvironment N hN z))
      (rowEnd side (Concrete.endpointEnvironment N hN z)) at hz
  simpa only [environment_endpoints, environment_start, environment_end, hkernel] using hz

theorem joint_of_row_bounds (h : Concrete.RowBoundsStatement) : JointIntensityStatement := by
  intro hLocal d hd side
  have hr := h hLocal d hd side
  rw [Concrete.F, Concrete.bundle_ready d hd] at hr ⊢
  have hs := d.standing hd
  have hN : 0 < d.count := by
    have hn : 1 ≤ d.count := hs.2.2.1
    omega
  cases side <;> exact joint_of_endpoint_row_bounds hN _ _ _ _ hr

theorem row_bounds_iff_joint : Concrete.RowBoundsStatement ↔ JointIntensityStatement :=
  ⟨joint_of_row_bounds, row_bounds_of_joint⟩

end SFLean.Full.Contrib.CC01.Model.Row
