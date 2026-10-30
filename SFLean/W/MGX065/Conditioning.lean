module

public import SFLean.W.MGX065.Geometry

@[expose] public section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX065

open SFLean.Full.Defs SFLean.Full.Magnetic

attribute [local irreducible] Paths.euclideanBridge Paths.torusBridge

def projectedBridge (p : Problem) (β : Duration) (X Y : State p) : Measure (Path p) :=
  (Paths.euclideanBridge p.N β (Paths.representative p.N p.M X)
    (Paths.representative p.N p.M Y)).map (Paths.projectedPath p.N p.M)

def killedBridge (p : Problem) (β : Duration) (X Y : State p) : Measure (Path p) :=
  (projectedBridge p β X Y).restrict (survival p)

theorem measurable_projectedBridge (p : Problem) (β : Duration) :
    Measurable (fun z : State p × State p => projectedBridge p β z.1 z.2) := by
  unfold projectedBridge
  have hr : Measurable (fun z : State p × State p =>
      (Paths.representative p.N p.M z.1, Paths.representative p.N p.M z.2)) :=
    ((PATH024.measurable_representative p.N p.M).comp measurable_fst).prodMk
      ((PATH024.measurable_representative p.N p.M).comp measurable_snd)
  have he : Measurable (fun z : State p × State p => Paths.euclideanBridge p.N β
      (Paths.representative p.N p.M z.1) (Paths.representative p.N p.M z.2)) :=
    (PATH024.measurable_euclideanBridge p.N β).comp hr
  exact (Measure.measurable_map (Paths.projectedPath p.N p.M)
    (PATH024.continuous_projectedPath p.N p.M).measurable).comp he

theorem measurable_measure_restrict {A : Type*} [MeasurableSpace A]
    {s : Set A} (hs : MeasurableSet s) : Measurable (fun μ : Measure A => μ.restrict s) := by
  apply Measure.measurable_of_measurable_coe
  intro u hu
  simp only [Measure.restrict_apply hu]
  exact Measure.measurable_coe (hu.inter hs)

theorem measurable_killedBridge (p : Problem) (hp : Valid p) (β : Duration) :
    Measurable (fun z : State p × State p => killedBridge p β z.1 z.2) := by
  exact (measurable_measure_restrict (survivalMeasurable p hp)).comp
    (measurable_projectedBridge p β)

theorem killedBridge_endpoints (p : Problem) (β : Duration) (X Y : State p) :
    ∀ᵐ x ∂killedBridge p β X Y, x Paths.zeroTime = X ∧ x Paths.oneTime = Y := by
  apply ae_restrict_of_ae
  simpa only [projectedBridge, PATH024.project_representative] using projected_bridge_endpoints p.N p.M β
    (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)

theorem killedBridge_eq_zero (p : Problem) (hp : Valid p) (β : Duration)
    (X Y : State p) (h : X ∉ p.domain ∨ Y ∉ p.domain) : killedBridge p β X Y = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  have he := killedBridge_endpoints p β X Y
  have hs : ∀ᵐ x ∂killedBridge p β X Y, x ∈ survival p :=
    ae_restrict_mem (survivalMeasurable p hp)
  have hh : ∀ᵐ x ∂killedBridge p β X Y, False := by
    filter_upwards [he, hs] with x hx hsx
    rcases h with h | h
    · exact h (hx.1 ▸ hsx Paths.zeroTime)
    · exact h (hx.2 ▸ hsx Paths.oneTime)
  simpa using hh

theorem restrict_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (k : A → Measure B) (hk : Measurable k)
    (s : Set B) (hs : MeasurableSet s) :
    (μ.bind k).restrict s = μ.bind (fun a => (k a).restrict s) := by
  have hkr : Measurable (fun a => (k a).restrict s) :=
    (measurable_measure_restrict hs).comp hk
  ext u hu
  rw [Measure.restrict_apply hu, Measure.bind_apply (hu.inter hs) hk.aemeasurable,
    Measure.bind_apply hu hkr.aemeasurable]
  apply lintegral_congr
  intro a
  rw [Measure.restrict_apply hu]

theorem bind_restrict_base {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (k : A → Measure B) (hk : Measurable k)
    (s : Set A) (hs : MeasurableSet s) (hz : ∀ a ∉ s, k a = 0) :
    μ.bind k = (μ.restrict s).bind k := by
  ext u hu
  rw [Measure.bind_apply hu hk.aemeasurable, Measure.bind_apply hu hk.aemeasurable,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem ha, hz a ha]
    rfl

theorem torus_finite (hlaws : R02NamedLawsStatement) (N : ℕ) (L : Paths.Length) :
    IsFiniteMeasure (Operators.torusLaw N L) := by
  rw [← hlaws.1 N L]
  exact SLW015.torus_spatial_finite N L

theorem freeLaw_decomposition (hlaws : R02NamedLawsStatement) (p : Problem)
    (β : Duration) : freeLaw p β.val =
    (Operators.torusLaw p.N p.M).bind (fun X =>
      (Operators.torusLaw p.N p.M).bind (fun Y =>
        Paths.torusBridge p.N p.M β (Paths.representative p.N p.M X)
          (Paths.representative p.N p.M Y))) := by
  letI : IsFiniteMeasure (Paths.torusLebesgue p.N p.M) := SLW015.torus_spatial_finite p.N p.M
  have hi (X : State p) : (Paths.torusLebesgue p.N p.M).bind (fun Y =>
      Paths.torusBridge p.N p.M β (Paths.representative p.N p.M X)
        (Paths.representative p.N p.M Y)) =
      (OAI.HardSphere.coordinateWiener p.N).map (SLW015.torusMotion p.N p.M β X) :=
    SLW015.torus_motion_from_bridges p.N p.M β X
  simp_rw [← hlaws.1 p.N p.M, hi]
  rw [PATH018.bind_parameter_map _ _ (SLW015.continuous_torusMotion p.N p.M β).measurable]
  have hswap := (Measure.measurePreserving_swap
    (μ := Paths.torusLebesgue p.N p.M)
    (ν := OAI.HardSphere.coordinateWiener p.N)).map_eq
  change ((OAI.HardSphere.coordinateWiener p.N).prod
    (Operators.torusLaw p.N p.M)).map
      (fun z => OAI.HardSphere.freeTrajectory p.N p.M β.val z.1 z.2) = _
  rw [← hlaws.1 p.N p.M, ← hswap,
    Measure.map_map (OAI.HardSphere.freeTrajectory_continuous p.N p.M β.val).measurable
      measurable_swap]
  rfl

theorem bridgeConditioning_unrestricted (hlaws : R02NamedLawsStatement)
    (hcell : R01CellStatement) (p : Problem) (hp : Valid p) (β : Duration) :
    (freeLaw p β.val).restrict (survival p) =
      (Operators.torusLaw p.N p.M).bind (fun X =>
        (Operators.torusLaw p.N p.M).bind (killedBridge p β X)) := by
  let μ := Operators.torusLaw p.N p.M
  letI : IsFiniteMeasure μ := torus_finite hlaws p.N p.M
  let K := fun X Y : State p => Paths.torusBridge p.N p.M β
    (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)
  have hK : Measurable K.uncurry := SLW015.measurable_physical_torus_bridge p.N p.M β
  have hs := survivalMeasurable p hp
  rw [freeLaw_decomposition hlaws p β]
  change (μ.bind (fun X => μ.bind (K X))).restrict (survival p) = _
  rw [restrict_bind _ _ hK.measurable_bind_left _ hs]
  apply congrArg μ.bind
  funext X
  rw [restrict_bind _ _ hK.of_uncurry_left _ hs]
  apply congrArg μ.bind
  funext Y
  exact killed_torus_bridge hcell p hp β X Y

theorem bridgeConditioning (hlaws : R02NamedLawsStatement) (hcell : R01CellStatement)
    (p : Problem) (hp : Valid p) (β : Duration) :
    (freeLaw p β.val).restrict (survival p) =
      ((Operators.torusLaw p.N p.M).restrict p.domain).bind (fun X =>
        ((Operators.torusLaw p.N p.M).restrict p.domain).bind (killedBridge p β X)) := by
  let μ := Operators.torusLaw p.N p.M
  letI : IsFiniteMeasure μ := torus_finite hlaws p.N p.M
  have hd := hp.2.1.measurableSet
  have hb := measurable_killedBridge p hp β
  rw [bridgeConditioning_unrestricted hlaws hcell p hp β]
  have hi (X : State p) : μ.bind (killedBridge p β X) =
      (μ.restrict p.domain).bind (killedBridge p β X) := by
    exact bind_restrict_base μ _ hb.of_uncurry_left _ hd
      (fun Y hY => killedBridge_eq_zero p hp β X Y (Or.inr hY))
  change μ.bind (fun X => μ.bind (killedBridge p β X)) = _
  calc
    μ.bind (fun X => μ.bind (killedBridge p β X)) =
        μ.bind (fun X => (μ.restrict p.domain).bind (killedBridge p β X)) :=
      congrArg μ.bind (funext hi)
    _ = _ := bind_restrict_base μ _ hb.measurable_bind_left _ hd (fun X hX => by
      have hz : killedBridge p β X = 0 := by
        funext Y
        exact killedBridge_eq_zero p hp β X Y (Or.inl hX)
      rw [hz, Measure.bind_zero_right])

theorem N16BridgeConditioningStatement_holds : N16BridgeConditioningStatement := by
  intro hlaws _ hcell p hp β
  exact bridgeConditioning hlaws hcell p hp β

end SFLean.Full.W.MGX065
