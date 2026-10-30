module

public import SFLean.Full.Magnetic.KernelInputs
public import SFLean.W.SLW015.TorusMotion

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX065

open SFLean.Full.Defs SFLean.Full.Magnetic

theorem chart_projected_eq (hcell : R01CellStatement) (p : Problem) (hp : Valid p)
    (x : Paths.ContainerPath p.N) (hx : Paths.projectedPath p.N p.M x ∈ survival p)
    (hzero : x Paths.zeroTime =
      Paths.representative p.N p.M (Paths.projectConfiguration p.N p.M (x Paths.zeroTime))) :
    chartPath p (Paths.projectedPath p.N p.M x) = x := by
  have hc := hcell p.N p.M |>.2.2 p rfl rfl _ hx hp
  apply ContinuousMap.ext
  intro t
  funext i
  apply PiLp.ext
  intro c
  have he := (AddCircle.isCoveringMap_coe p.M.val).eq_of_comp_eq
    (g₁ := fun s : Paths.Time => chartPath p (Paths.projectedPath p.N p.M x) s i c)
    (g₂ := fun s : Paths.Time => x s i c)
    (by fun_prop) (by fun_prop) (by
      funext s
      change (Paths.projectConfiguration p.N p.M
        (chartPath p (Paths.projectedPath p.N p.M x) s) i c) = _
      rw [hc s, PATH024.project_representative]
      rfl) Paths.zeroTime (by
        rw [hc Paths.zeroTime]
        exact congrArg (fun z : Paths.Start p.N => z i c) hzero.symm)
  exact congrFun he t

theorem bridge_endpoints (N : ℕ) (β : Paths.Duration) (X Y : Paths.Start N) :
    ∀ᵐ x ∂Paths.euclideanBridge N β X Y,
      x Paths.zeroTime = X ∧ x Paths.oneTime = Y := by
  exact (Measure.smul_absolutelyContinuous (c := Paths.endpointWeight N β X Y)
    (μ := Paths.normalizedEuclideanBridge N β X Y)).ae_le
      (Paths.OAIBridge.euclidean_endpoint N β X Y).2

theorem projected_bridge_endpoints (N : ℕ) (L : Paths.Length) (β : Paths.Duration)
    (X Y : Paths.Start N) :
    ∀ᵐ x ∂(Paths.euclideanBridge N β X Y).map (Paths.projectedPath N L),
      x Paths.zeroTime = Paths.projectConfiguration N L X ∧
      x Paths.oneTime = Paths.projectConfiguration N L Y := by
  have hm := (PATH024.continuous_projectedPath N L).measurable
  apply (ae_map_iff hm.aemeasurable
    ((measurableSet_eq_fun (ContinuousMap.measurable_eval Paths.zeroTime)
      measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval Paths.oneTime)
        measurable_const))).2
  filter_upwards [bridge_endpoints N β X Y] with x hx
  exact ⟨congrArg (Paths.projectConfiguration N L) hx.1,
    congrArg (Paths.projectConfiguration N L) hx.2⟩

theorem bridge_multiplier_eq (hcell : R01CellStatement) (p : Problem) (hp : Valid p)
    (β : Duration) (X Y : State p) :
    ∀ᵐ x ∂Paths.euclideanBridge p.N β
      (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y),
      multiplier p β.val (Paths.projectedPath p.N p.M x) = bridgeMultiplier p β x := by
  filter_upwards [bridge_endpoints p.N β
    (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)] with x hx
  by_cases hs : Paths.projectedPath p.N p.M x ∈ survival p
  · have hc : chartPath p (Paths.projectedPath p.N p.M x) = x := by
      apply chart_projected_eq hcell p hp x hs
      rw [hx.1, PATH024.project_representative]
    simp only [multiplier, Set.indicator_of_mem hs]
    have hs' : x ∈ {x : Paths.ContainerPath p.N | ∀ s,
        Paths.projectConfiguration p.N p.M (x s) ∈ p.domain} := hs
    simp only [bridgeMultiplier, Set.indicator_of_mem hs']
    simp only [pathArea, hc, Paths.area, potentialIntegral]
    rfl
  · have hs' : x ∉ {x : Paths.ContainerPath p.N | ∀ s,
        Paths.projectConfiguration p.N p.M (x s) ∈ p.domain} := hs
    simp only [multiplier, Set.indicator_of_notMem hs,
      bridgeMultiplier, Set.indicator_of_notMem hs']

theorem nonzero_sector_killed (hcell : R01CellStatement) (p : Problem) (hp : Valid p)
    (β : Duration) (X Y : State p) (k : Paths.Sector p.N) (hk : k ≠ 0) :
    ((Paths.euclideanBridge p.N β (Paths.representative p.N p.M X)
      (Paths.liftedEndpoint p.N p.M (Paths.representative p.N p.M Y) k)).map
      (Paths.projectedPath p.N p.M)).restrict (survival p) = 0 := by
  have hm := (PATH024.continuous_projectedPath p.N p.M).measurable
  have hs := survivalMeasurable p hp
  apply Measure.restrict_eq_zero.mpr
  rw [Measure.map_apply hm hs]
  apply measure_mono_null (t := {x | ¬ (x Paths.zeroTime =
      Paths.representative p.N p.M X ∧ x Paths.oneTime =
        Paths.liftedEndpoint p.N p.M (Paths.representative p.N p.M Y) k)})
  · intro x hx hn
    have hc : chartPath p (Paths.projectedPath p.N p.M x) = x := by
      apply chart_projected_eq hcell p hp x hx
      rw [hn.1, PATH024.project_representative]
    have he := hcell p.N p.M |>.2.2 p rfl rfl _ hx hp Paths.oneTime
    rw [hc, hn.2] at he
    have hproj : Paths.projectConfiguration p.N p.M
        (Paths.liftedEndpoint p.N p.M (Paths.representative p.N p.M Y) k) = Y := by
      ext i c
      change (((Paths.representative p.N p.M Y i c + p.M.val * (k i c : ℝ) : ℝ)) :
        AddCircle p.M.val) = Y i c
      rw [mul_comm p.M.val, ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul,
        AddCircle.coe_period, smul_zero, add_zero]
      exact congrFun (congrFun (PATH024.project_representative p.N p.M Y) i) c
    change _ = Paths.representative p.N p.M
      (Paths.projectConfiguration p.N p.M
        (x Paths.oneTime)) at he
    rw [hn.2] at he
    rw [hproj] at he
    apply hk
    funext i c
    have hi := congrArg (fun z : Paths.Start p.N => z i c) he
    change Paths.representative p.N p.M Y i c + p.M.val * (k i c : ℝ) =
      Paths.representative p.N p.M Y i c at hi
    have hz : (k i c : ℝ) = 0 := (mul_eq_zero.mp (add_left_cancel (hi.trans
      (add_zero _).symm))).resolve_left (ne_of_gt p.M.property)
    exact_mod_cast hz
  · exact bridge_endpoints p.N β _ _

theorem killed_torus_bridge (hcell : R01CellStatement) (p : Problem) (hp : Valid p)
    (β : Duration) (X Y : State p) :
    (Paths.torusBridge p.N p.M β (Paths.representative p.N p.M X)
      (Paths.representative p.N p.M Y)).restrict (survival p) =
    ((Paths.euclideanBridge p.N β (Paths.representative p.N p.M X)
      (Paths.representative p.N p.M Y)).map
      (Paths.projectedPath p.N p.M)).restrict (survival p) := by
  classical
  rw [Paths.torusBridge, Measure.restrict_sum _ (survivalMeasurable p hp)]
  ext s hs
  rw [Measure.sum_apply _ hs]
  have hz : Paths.liftedEndpoint p.N p.M (Paths.representative p.N p.M Y) 0 =
      Paths.representative p.N p.M Y := by
    ext i c
    simp [Paths.liftedEndpoint, Paths.integerVector]
  rw [tsum_eq_single (0 : Paths.Sector p.N)]
  · rw [hz]
  · intro k hk
    rw [nonzero_sector_killed hcell p hp β X Y k hk]
    rfl

end SFLean.Full.W.MGX065
