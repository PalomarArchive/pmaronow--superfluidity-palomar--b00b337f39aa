module

public import SFLean.W.AFC.Basic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AFC
open SFLean.Full.Defs.Paths SFLean.Full.Thermal.Slab

theorem GaussianMaximumStatement_holds : GaussianMaximumStatement := by
  obtain ⟨c, M, hc, hM, htail⟩ := OAI.HardSphere.Wiener.wiener_norm_gaussian_tail
  have hMf : M ≠ ⊤ := ne_of_lt hM
  refine ⟨3*(M.toReal+1), c/72, by positivity, by positivity, ?_⟩
  intro u a y hu ha
  let R := a/(6*Real.sqrt (2*u))
  have hs : 0 < Real.sqrt (2*u) := Real.sqrt_pos.mpr (by positivity)
  have hR : 0 < R := by dsimp [R]; positivity
  have hscale : 6*Real.sqrt (2*u)*R = a := by dsimp [R]; field_simp
  have hsub : (assemble u y) ⁻¹' {z | a < pathDiameter z} ⊆
      ⋃ j : Fin 3, {f | R ≤ ‖f j‖} := by
    intro f hf
    by_contra hn
    have hb : ∀ j, ‖f j‖ ≤ R := by
      intro j
      have h : ¬R ≤ ‖f j‖ := fun h => hn (Set.mem_iUnion.mpr ⟨j,h⟩)
      exact (not_le.mp h).le
    have hd := assemble_diameter u y f hR.le hb
    rw [hscale] at hd
    exact not_lt_of_ge hd hf
  rw [motion_coordinate, Measure.map_apply (assemble_continuous u y).measurable
    (isOpen_lt continuous_const pathDiameter_continuous).measurableSet]
  apply (measure_mono hsub).trans
  apply (measure_iUnion_fintype_le _ _).trans
  have he (j : Fin 3) : coordinateLaw {f | R ≤ ‖f j‖} ≤
      M*ENNReal.ofReal (Real.exp (-c*R^2)) := by
    have hp := measurePreserving_eval (fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener) j
    have hE : MeasurableSet {f : C(Time, ℝ) | R ≤ ‖f‖} := by measurability
    change (Measure.pi fun _ : Fin 3 => OAI.HardSphere.Wiener.wiener)
      ((fun f => f j) ⁻¹' {f | R ≤ ‖f‖}) ≤ _
    rw [hp.measure_preimage hE.nullMeasurableSet]
    exact htail R hR.le
  have hexp : -c*R^2 = -(c/72)*a^2/u := by
    dsimp [R]
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  calc
    _ ≤ ∑ _j : Fin 3, M*ENNReal.ofReal (Real.exp (-c*R^2)) :=
      Finset.sum_le_sum fun j _ => he j
    _ = ENNReal.ofReal (3*M.toReal*Real.exp (-c*R^2)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ENNReal.ofReal_toReal hMf]
      norm_num
      ring
    _ ≤ ENNReal.ofReal (3*(M.toReal+1)*Real.exp (-(c/72)*a^2/u)) := by
      rw [hexp]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [Real.exp_pos (-(c/72)*a^2/u)]

end SFLean.Full.W.AFC
