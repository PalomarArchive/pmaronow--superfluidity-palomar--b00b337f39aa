module

public import SFLean.W.MGX066.Multiplier

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX066
open SFLean.Full.Defs SFLean.Full.Magnetic

def endpointKernel (p : Problem) (β : Duration) (X Y : Paths.Start p.N) : ℂ :=
  ∫ x, bridgeMultiplier p β x ∂Paths.euclideanBridge p.N β X Y

theorem kernel_eq_endpointKernel (p : Problem) (β : Duration) (X Y : State p) :
    kernel p β X Y = endpointKernel p β
      (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y) := rfl

theorem representative_project_cube (N : ℕ) (M : Length) (X : Paths.Start N)
    (hX : X ∈ Paths.fundamentalCube N M) :
    Paths.representative N M (Paths.projectConfiguration N M X) = X := by
  letI : Fact (0 < M.val) := ⟨M.property⟩
  ext i c
  change ((AddCircle.equivIco M.val 0) (X i c : AddCircle M.val)).val = X i c
  rw [AddCircle.equivIco_coe_eq (by simpa only [zero_add] using hX i c)]

theorem representative_in_cube (N : ℕ) (M : Length) (X : Paths.Configuration N M) :
    Paths.representative N M X ∈ Paths.fundamentalCube N M := by
  intro i c
  change (QuotientAddGroup.equivIcoMod M.property 0 (X i c)).val ∈ Ico 0 M.val
  simpa only [zero_add] using (QuotientAddGroup.equivIcoMod M.property 0 (X i c)).property

theorem surviving_euclidean_chart (hcell : R01CellStatement) (p : Problem) (hp : Valid p)
    (x : Paths.ContainerPath p.N) (X : State p)
    (h0 : x Paths.zeroTime = Paths.representative p.N p.M X)
    (hx : ∀ u, Paths.projectConfiguration p.N p.M (x u) ∈ p.domain) :
    ∀ u, x u = Paths.representative p.N p.M (Paths.projectConfiguration p.N p.M (x u)) := by
  letI : Fact (0 < p.M.val) := ⟨p.M.property⟩
  let y : Path p := Paths.projectedPath p.N p.M x
  have hc (u) : chartPath p y u = Paths.representative p.N p.M (y u) :=
    (hcell p.N p.M).2.2 p rfl rfl y hx hp u
  have hstart : chartPath p y Paths.zeroTime = x Paths.zeroTime := by
    rw [hc]
    change Paths.representative p.N p.M
      (Paths.projectConfiguration p.N p.M (x Paths.zeroTime)) = x Paths.zeroTime
    rw [h0, SFLean.Full.W.PATH012.project_representative]
  intro u
  have he : x u = chartPath p y u := by
    ext i c
    have hz (v : Paths.Time) :
        ((x v i c - chartPath p y v i c : ℝ) : AddCircle p.M.val) = 0 := by
      rw [AddCircle.coe_sub, hc]
      change (y v i c) - (Paths.projectConfiguration p.N p.M
        (Paths.representative p.N p.M (y v))) i c = 0
      rw [SFLean.Full.W.PATH012.project_representative, sub_self]
    have hconst := (AddCircle.isCoveringMap_coe p.M.val).const_of_comp
      (show Continuous (fun v : Paths.Time => x v i c - chartPath p y v i c) by fun_prop)
      (fun v w => (hz v).trans (hz w).symm) Paths.zeroTime u
    have hstart' := congrArg (fun z : Paths.Start p.N => z i c) hstart
    linarith
  exact he.trans (hc u)

theorem endpointKernel_zero_right (p : Problem) (β : Duration) (X Y : Paths.Start p.N)
    (hY : Paths.projectConfiguration p.N p.M Y ∉ p.domain) : endpointKernel p β X Y = 0 := by
  have hn := (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint p.N β X Y).2
  have he : ∀ᵐ x ∂Paths.euclideanBridge p.N β X Y, x Paths.oneTime = Y :=
    Measure.ae_smul_measure (hn.mono fun x hx => hx.2) (Paths.endpointWeight p.N β X Y)
  apply integral_eq_zero_of_ae
  filter_upwards [he] with x hx
  classical
  apply indicator_of_notMem
  intro hsurv
  apply hY
  simpa only [hx] using hsurv Paths.oneTime

theorem endpointKernel_zero_outside_cube (hcell : R01CellStatement)
    (p : Problem) (hp : Valid p) (β : Duration) (X : State p) (Y : Paths.Start p.N)
    (hY : Y ∉ Paths.fundamentalCube p.N p.M) :
    endpointKernel p β (Paths.representative p.N p.M X) Y = 0 := by
  have hn := (SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint p.N β
    (Paths.representative p.N p.M X) Y).2
  have he : ∀ᵐ x ∂Paths.euclideanBridge p.N β (Paths.representative p.N p.M X) Y,
      x Paths.zeroTime = Paths.representative p.N p.M X ∧ x Paths.oneTime = Y :=
    Measure.ae_smul_measure hn (Paths.endpointWeight p.N β (Paths.representative p.N p.M X) Y)
  apply integral_eq_zero_of_ae
  filter_upwards [he] with x hx
  classical
  apply indicator_of_notMem
  intro hsurv
  have hchart := surviving_euclidean_chart hcell p hp x X hx.1 hsurv Paths.oneTime
  rw [hx.2] at hchart
  apply hY
  rw [hchart]
  exact representative_in_cube p.N p.M _

theorem convolution_integral_chart (hbound : N16KernelBoundStatement)
    (h1 : N1BorelStatement) (hcell : R01CellStatement) (p : Problem) (hp : Valid p)
    (s t : Duration) (X Y : State p) :
    (∫ Z, endpointKernel p s (Paths.representative p.N p.M X) Z *
      endpointKernel p t Z (Paths.representative p.N p.M Y) ∂Paths.configurationLebesgue p.N) =
    ∫ Z in p.domain, kernel p s X Z * kernel p t Z Y ∂Operators.torusLaw p.N p.M := by
  classical
  let g : State p → ℂ := p.domain.indicator (fun Z => kernel p s X Z * kernel p t Z Y)
  have hms := (hbound h1 hcell p hp s).1
  have hmt := (hbound h1 hcell p hp t).1
  have hgm : Measurable g := ((hms.comp (measurable_const.prodMk measurable_id)).mul
    (hmt.comp (measurable_id.prodMk measurable_const))).indicator hp.2.1.measurableSet
  have hproj : Measurable (Paths.projectConfiguration p.N p.M) := by
    apply Continuous.measurable
    unfold Paths.projectConfiguration Paths.project
    fun_prop
  calc
    _ = ∫ Z in Paths.fundamentalCube p.N p.M,
        g (Paths.projectConfiguration p.N p.M Z) ∂Paths.configurationLebesgue p.N := by
      rw [← integral_indicator (SFLean.Full.W.PATH012.measurableSet_fundamentalCube p.N p.M)]
      apply integral_congr_ae
      apply ae_of_all
      intro Z
      change endpointKernel p s (Paths.representative p.N p.M X) Z *
        endpointKernel p t Z (Paths.representative p.N p.M Y) = _
      by_cases hZ : Z ∈ Paths.fundamentalCube p.N p.M
      · rw [indicator_of_mem hZ]
        dsimp only [g]
        by_cases hD : Paths.projectConfiguration p.N p.M Z ∈ p.domain
        · rw [indicator_of_mem hD, kernel_eq_endpointKernel, kernel_eq_endpointKernel,
            representative_project_cube p.N p.M Z hZ]
        · rw [indicator_of_notMem hD, endpointKernel_zero_right p s _ Z hD, zero_mul]
      · rw [indicator_of_notMem hZ, endpointKernel_zero_outside_cube hcell p hp s X Z hZ,
          zero_mul]
    _ = ∫ Z, g Z ∂Paths.torusLebesgue p.N p.M := by
      symm
      exact integral_map hproj.aemeasurable hgm.aestronglyMeasurable
    _ = _ := by
      rw [← torusLaw_eq_paths]
      exact integral_indicator hp.2.1.measurableSet

end SFLean.Full.W.MGX066
