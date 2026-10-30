module

public import SFLean.Full.Contrib.CC01.Model.Row.Intensity

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Row
open SFLean.Full.NCRI

theorem environment_endpoints {N : ℕ} (hN : 0 < N) (side : Bool) (z : R3 × R3) :
    (rowStart (Concrete.endpointEnvironment N hN z),
      rowEnd side (Concrete.endpointEnvironment N hN z)) = z := by
  cases side <;>
    simp [Concrete.endpointEnvironment, rowStart, rowEnd, routeLabel, source, destination]

theorem measurable_environment {N : ℕ} (hN : 0 < N) :
    Measurable (Concrete.endpointEnvironment N hN) := by
  have hc : Continuous (fun z : R3 × R3 =>
      (⟨fun t _ => (1-t.val) • z.1 + t.val • z.2, by fun_prop⟩ : ConfigurationPath N)) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : (R3 × R3) × Time => fun _ : Fin N =>
      (1-q.2.val) • q.1.1 + q.2.val • q.1.2)
    fun_prop
  exact ((hc.measurable.prodMk hc.measurable).prodMk measurable_const).prodMk measurable_const

theorem environment_start {N : ℕ} (hN : 0 < N) (z : R3 × R3) :
    rowStart (Concrete.endpointEnvironment N hN z) = z.1 :=
  congrArg Prod.fst (environment_endpoints hN false z)

theorem environment_end {N : ℕ} (hN : 0 < N) (side : Bool) (z : R3 × R3) :
    rowEnd side (Concrete.endpointEnvironment N hN z) = z.2 :=
  congrArg Prod.snd (environment_endpoints hN side z)

theorem endpoint_disintegration {N : ℕ} (hN : 0 < N) (M : Measure (Move N))
    (side : Bool) (zminus : ℝ) [IsFiniteMeasure (Concrete.rowIntensity M side)] :
    let R := Concrete.endpointRows hN M side zminus
    R.outer.compProd R.conditional = (Concrete.rowIntensity M side).map
      (fun z => (Concrete.endpointEnvironment N hN z.1,z.2)) := by
  let J := Concrete.rowIntensity M side
  let R := Concrete.endpointRows hN M side zminus
  let T := fun z : (R3 × R3) × Path => (Concrete.endpointEnvironment N hN z.1,z.2)
  have hT : Measurable T := ((measurable_environment hN).comp measurable_fst).prodMk measurable_snd
  letI : IsMarkovKernel R.conditional := Concrete.endpointRows_markov hN M side zminus
  letI : IsFiniteMeasure R.outer := by
    change IsFiniteMeasure ((J.map Prod.fst).map (Concrete.endpointEnvironment N hN))
    infer_instance
  letI : SigmaFinite R.outer := IsFiniteMeasure.toSigmaFinite R.outer
  letI : SFinite R.outer := inferInstance
  change R.outer.compProd R.conditional = J.map T
  have hkernel (z : R3 × R3) :
      R.conditional (Concrete.endpointEnvironment N hN z) = J.condKernel z := by
    change Concrete.endpointKernel J
      (rowStart (Concrete.endpointEnvironment N hN z),
        rowEnd side (Concrete.endpointEnvironment N hN z)) = _
    rw [environment_endpoints]
    exact congrArg (fun κ : Kernel (R3 × R3) Path => κ z)
      (dif_pos (inferInstance : IsFiniteMeasure J))
  trans (J.fst.compProd J.condKernel).map T
  · ext s hs
    rw [Measure.map_apply hT hs, Measure.compProd_apply (hs.preimage hT)]
    rw [Measure.compProd_apply hs]
    change (∫⁻ e, R.conditional e (Prod.mk e ⁻¹' s)
      ∂J.fst.map (Concrete.endpointEnvironment N hN)) = _
    rw [lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (measurable_environment hN)]
    apply lintegral_congr
    intro z
    rw [hkernel]
    rfl
  · rw [J.disintegrate J.condKernel]

end SFLean.Full.Contrib.CC01.Model.Row
