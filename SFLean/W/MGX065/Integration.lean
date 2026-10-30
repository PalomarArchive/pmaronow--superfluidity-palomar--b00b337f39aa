module

public import SFLean.W.MGX065.Conditioning
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX065

open SFLean.Full.Defs SFLean.Full.Magnetic

attribute [local irreducible] Paths.euclideanBridge Paths.torusBridge

theorem bind_integral_data {A B E : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure A) (k : A → Measure B) (hk : Measurable k) (f : B → E)
    (hf : Integrable f (μ.bind k)) :
    (∀ᵐ a ∂μ, Integrable f (k a)) ∧
    Integrable (fun a => ∫ b, f b ∂k a) μ ∧
    (∫ b, f b ∂μ.bind k) = ∫ a, ∫ b, f b ∂k a ∂μ := by
  let κ : ProbabilityTheory.Kernel A B := ⟨k, hk⟩
  let η := ProbabilityTheory.Kernel.const Unit μ
  have h : Integrable f ((ProbabilityTheory.Kernel.comp κ η) ()) := hf
  exact ⟨h.ae_of_comp, h.integral_comp, ProbabilityTheory.Kernel.integral_comp h⟩

theorem pairing_indicator (p : Problem) (t : ℝ) (f g : Hilbert p) :
    (survival p).indicator (pathPairing p t f g) = pathPairing p t f g := by
  funext x
  by_cases hx : x ∈ survival p
  · rw [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, pathPairing, multiplier, hx]

theorem bridge_pairing_integral (hcell : R01CellStatement) (p : Problem) (hp : Valid p)
    (β : Duration) (f g : Hilbert p) (X Y : State p)
    (hint : Integrable (pathPairing p β.val f g) (killedBridge p β X Y)) :
    (∫ x, pathPairing p β.val f g x ∂killedBridge p β X Y) =
      star (f X) * kernel p β X Y * g Y := by
  have hs := survivalMeasurable p hp
  have hi : Integrable (pathPairing p β.val f g) (projectedBridge p β X Y) := by
    have := (integrable_indicator_iff hs).2 hint
    rwa [pairing_indicator] at this
  change (∫ x in survival p, pathPairing p β.val f g x ∂projectedBridge p β X Y) = _
  rw [← integral_indicator hs, pairing_indicator]
  rw [show projectedBridge p β X Y =
    (Paths.euclideanBridge p.N β (Paths.representative p.N p.M X)
      (Paths.representative p.N p.M Y)).map (Paths.projectedPath p.N p.M) from rfl]
  rw [integral_map (PATH024.continuous_projectedPath p.N p.M).measurable.aemeasurable
    hi.aestronglyMeasurable]
  have he : (fun x => pathPairing p β.val f g (Paths.projectedPath p.N p.M x)) =ᵐ[
      Paths.euclideanBridge p.N β (Paths.representative p.N p.M X)
        (Paths.representative p.N p.M Y)]
      (fun x => star (f X) * bridgeMultiplier p β x * g Y) := by
    filter_upwards [bridge_endpoints p.N β
        (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y),
      bridge_multiplier_eq hcell p hp β X Y] with x hx hm
    have h0 : Paths.projectedPath p.N p.M x Paths.zeroTime = X := by
      change Paths.projectConfiguration p.N p.M (x Paths.zeroTime) = X
      rw [hx.1, PATH024.project_representative]
    have h1 : Paths.projectedPath p.N p.M x Paths.oneTime = Y := by
      change Paths.projectConfiguration p.N p.M (x Paths.oneTime) = Y
      rw [hx.2, PATH024.project_representative]
    simp only [pathPairing, h0, h1, hm]
  rw [integral_congr_ae he, integral_mul_const, integral_const_mul]
  rfl

theorem kernel_eq_zero_off_domain (p : Problem) (β : Duration) (X Y : State p)
    (h : X ∉ p.domain ∨ Y ∉ p.domain) : kernel p β X Y = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [bridge_endpoints p.N β
    (Paths.representative p.N p.M X) (Paths.representative p.N p.M Y)] with x hx
  have hn : x ∉ {x : Paths.ContainerPath p.N | ∀ s,
      Paths.projectConfiguration p.N p.M (x s) ∈ p.domain} := by
    intro hs
    rcases h with h | h
    · have hz := hs Paths.zeroTime
      rw [hx.1, PATH024.project_representative] at hz
      exact h hz
    · have hz := hs Paths.oneTime
      rw [hx.2, PATH024.project_representative] at hz
      exact h hz
  exact Set.indicator_of_notMem hn _

theorem weighted_rows (h8 : N8ConstructionStatement) (hlaws : R02NamedLawsStatement)
    (hcell : R01CellStatement) (p : Problem) (hp : Valid p) (β : Duration)
    (f g : Hilbert p) :
    (∀ᵐ X ∂Operators.torusLaw p.N p.M,
      Integrable (fun Y => star (g X) * kernel p β X Y * f Y)
        (Operators.torusLaw p.N p.M)) ∧
    Integrable (fun X => star (g X) *
      ∫ Y, kernel p β X Y * f Y ∂Operators.torusLaw p.N p.M)
      (Operators.torusLaw p.N p.M) ∧
    inner ℂ g (transition p β.val f) = ∫ X, star (g X) *
      (∫ Y, kernel p β X Y * f Y ∂Operators.torusLaw p.N p.M)
        ∂Operators.torusLaw p.N p.M := by
  let μ := Operators.torusLaw p.N p.M
  letI : IsFiniteMeasure μ := torus_finite hlaws p.N p.M
  let K := fun X => μ.bind (killedBridge p β X)
  have hb := measurable_killedBridge p hp β
  have hK : Measurable K := hb.measurable_bind_left
  have hspec := (h8 p hp β.val β.property.le).1 g f
  have hi : Integrable (pathPairing p β.val g f) (μ.bind K) := by
    rw [← bridgeConditioning_unrestricted hlaws hcell p hp β]
    exact hspec.1.integrableOn
  have hout := bind_integral_data μ K hK _ hi
  have hin : ∀ᵐ X ∂μ,
      Integrable (fun Y => star (g X) * kernel p β X Y * f Y) μ ∧
      (∫ x, pathPairing p β.val g f x ∂K X) =
        star (g X) * ∫ Y, kernel p β X Y * f Y ∂μ := by
    filter_upwards [hout.1] with X hX
    have hd := bind_integral_data μ (killedBridge p β X) hb.of_uncurry_left _ hX
    have he : (fun Y => ∫ x, pathPairing p β.val g f x ∂killedBridge p β X Y) =ᵐ[μ]
        (fun Y => star (g X) * kernel p β X Y * f Y) := by
      filter_upwards [hd.1] with Y hY
      exact bridge_pairing_integral hcell p hp β g f X Y hY
    refine ⟨hd.2.1.congr he, ?_⟩
    rw [hd.2.2, integral_congr_ae he]
    have hassoc : (fun Y => star (g X) * kernel p β X Y * f Y) =
        (fun Y => star (g X) * (kernel p β X Y * f Y)) :=
      funext (fun Y => mul_assoc _ _ _)
    rw [hassoc, integral_const_mul]
  have he : (fun X => ∫ x, pathPairing p β.val g f x ∂K X) =ᵐ[μ]
      (fun X => star (g X) * ∫ Y, kernel p β X Y * f Y ∂μ) := hin.mono (fun _ h => h.2)
  refine ⟨hin.mono (fun _ h => h.1), hout.2.1.congr he, ?_⟩
  rw [hspec.2]
  have hiEq : (∫ x, pathPairing p β.val g f x ∂freeLaw p β.val) =
      ∫ x in survival p, pathPairing p β.val g f x ∂freeLaw p β.val := by
    rw [← integral_indicator (survivalMeasurable p hp), pairing_indicator]
  rw [hiEq, bridgeConditioning_unrestricted hlaws hcell p hp β,
    hout.2.2, integral_congr_ae he]

end SFLean.Full.W.MGX065
