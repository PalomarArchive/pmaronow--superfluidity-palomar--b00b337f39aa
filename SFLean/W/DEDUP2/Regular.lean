module

public import SFLean.W.DEDUP2.Dictionary

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.DEDUP2
open SFLean.Full.Defs.Paths
open SFLean.Full.Contrib

theorem intervalTime_mesh_eq_meshTime {n : ℕ} (j : Fin n) (u : Time) :
    Thermal.Slab.intervalTime ((j : ℝ)/n) (((j : ℝ)+1)/n) u =
      ThermalLocal.meshTime j u := by
  apply Subtype.ext
  have h := (ThermalLocal.meshTime j u).property
  change 0 ≤ ((j : ℝ)+u.val)/n ∧ ((j : ℝ)+u.val)/n ≤ 1 at h
  change min 1 (max 0 ((1-u.val)*((j : ℝ)/n)+u.val*(((j : ℝ)+1)/n))) =
    ((j : ℝ)+u.val)/n
  have he : (1-u.val)*((j : ℝ)/n)+u.val*(((j : ℝ)+1)/n) =
      ((j : ℝ)+u.val)/n := by ring
  rw [he, max_eq_right h.1, min_eq_right h.2]

theorem meshDiameter_eq_diameterOn {n : ℕ} (j : Fin n) (z : Thermal.Slab.SinglePath) :
    ThermalLocal.euclideanDiameter zeroTime oneTime (ThermalLocal.meshLift j z) =
      Thermal.Slab.diameterOn ((j : ℝ)/n) (((j : ℝ)+1)/n) z := by
  have hfull (u : Time) : ThermalLocal.interval zeroTime oneTime u = u := by
    apply Subtype.ext
    change (1-u.val)*0+u.val*1 = u.val
    ring
  apply congrArg norm
  apply ContinuousMap.ext
  intro uv
  change Real.sqrt (∑ c : Fin 3,
      (z (ThermalLocal.meshTime j (ThermalLocal.interval zeroTime oneTime uv.1)) c-
       z (ThermalLocal.meshTime j (ThermalLocal.interval zeroTime oneTime uv.2)) c)^2) =
    ‖z (Thermal.Slab.intervalTime ((j : ℝ)/n) (((j : ℝ)+1)/n) uv.1)-
      z (Thermal.Slab.intervalTime ((j : ℝ)/n) (((j : ℝ)+1)/n) uv.2)‖
  simp only [hfull, intervalTime_mesh_eq_meshTime, EuclideanSpace.norm_eq,
    Real.norm_eq_abs, PiLp.sub_apply, sq_abs]

theorem sum_fin_two_mul (n : ℕ) (f : ℕ → ℝ) :
    (∑ i : Fin (2*n), f i.val) = ∑ i : Fin (n+n), f i.val :=
  congrArg (fun m : ℕ => ∑ i : Fin m, f i.val) (two_mul n)

theorem RegularDictionaryStatement_holds : AMM.RegularDictionaryStatement := by
  intro s _hs q hq hscale z
  have hD : 0 < SUPT.density q := SUPT.density_pos q hq.2.1
  have ht : 0 < q.t.val := q.t.property
  have hi : (SUPT.density q)⁻¹ < q.t.val := hscale.1
  have h0 : 0 ≤ (SUPT.density q)⁻¹/(2*q.t.val) := by positivity
  have h1 : (SUPT.density q)⁻¹/(2*q.t.val) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  have hep : (ThermalLocal.endpointTime (WOBS.tlocParams (SUPT.params s q 0))).val =
      (SUPT.density q)⁻¹/(2*q.t.val) := by
    change min 1 (max 0 ((SUPT.density q)⁻¹/(2*q.t.val))) = _
    rw [max_eq_right h0, min_eq_right h1]
  change ThermalLocal.regular (SUPT.length q) (WOBS.tlocParams (SUPT.params s q 0))
    ⟨fun u => project (SUPT.length q) (z u), _⟩ ↔ _
  rw [WOBS.regular_iff_of_lift (SUPT.length q) _ _ z (fun _ _ => rfl)]
  simp only [ThermalLocal.regularLift, meshDiameter_eq_diameterOn]
  simp only [euclideanDiameter_eq_diameterOn, ThermalLocal.reverse, hep]
  simp_rw [ThermalLocal.meshCount, Thermal.Slab.regular, Thermal.Slab.meshOscillation,
    Thermal.Slab.meshCount, two_mul]
  simp only [ThermalLocal.halfMesh, ThermalLocal.radius,
    ThermalLocal.oscillationBound, ThermalLocal.endpointScale, ThermalLocal.closeScale,
    WOBS.tlocParams, SUPT.params, Challenge.V2.Stiffness.localParameters,
    Thermal.Slab.halfMesh, Thermal.Slab.radius, Thermal.Slab.closeScale,
    Thermal.Slab.delta, SUPT.native_density, SUPT.spatial, zeroTime, oneTime]
  simp only [Fin.forall_iff, two_mul]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  let n : ℕ := ⌈q.t.val/(q.alpha/SUPT.density q)^2⌉₊
  let f : ℕ → ℝ := fun i =>
    (1+Thermal.Slab.diameterOn ((i : ℝ)/((n+n : ℕ) : ℝ))
      (((i : ℝ)+1)/((n+n : ℕ) : ℝ)) z /
      (q.alpha/SUPT.density q))^3
  exact (congrArg (fun x : ℝ => ((n+n : ℕ) : ℝ)⁻¹*x ≤ s.Creg)
    (sum_fin_two_mul n f).symm).to_iff

end SFLean.Full.W.DEDUP2
