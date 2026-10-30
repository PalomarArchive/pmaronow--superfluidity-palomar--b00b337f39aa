module

public import SFLean.W.MGX067.MultiplierBounds

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.MGX067
open SFLean.Full.Defs SFLean.Full.Magnetic

theorem bridge_survival_reverse (p : Problem) (x : Paths.ContainerPath p.N) :
    (∀ t, Paths.projectConfiguration p.N p.M (reversePath p.N x t) ∈ p.domain) ↔
      ∀ t, Paths.projectConfiguration p.N p.M (x t) ∈ p.domain := by
  simp only [reversePath_apply]
  constructor
  · intro h t
    simpa only [OAI.HardSphere.Wiener.reverseTime_reverse] using
      h (OAI.HardSphere.Wiener.reverseTime t)
  · intro h t
    exact h _

theorem bridge_potential_reverse (p : Problem) (hp : Valid p) (x : Paths.ContainerPath p.N) :
    (∫ t, p.potential (Paths.projectConfiguration p.N p.M (reversePath p.N x t)) ∂timeLaw) =
      ∫ t, p.potential (Paths.projectConfiguration p.N p.M (x t)) ∂timeLaw :=
  integral_time_reverse (fun t => p.potential (Paths.projectConfiguration p.N p.M (x t)))
    (bridgePotential_integrable p hp x)

theorem bridgeMultiplier_reverse (p : Problem) (hp : Valid p) (β : Duration)
    (x : Paths.ContainerPath p.N)
    (ha : euclideanArea p.center (reversePath p.N x) = -euclideanArea p.center x) :
    bridgeMultiplier p β (reversePath p.N x) = star (bridgeMultiplier p β x) := by
  classical
  unfold bridgeMultiplier
  by_cases hs : ∀ t, Paths.projectConfiguration p.N p.M (x t) ∈ p.domain
  · have hrs := (bridge_survival_reverse p x).2 hs
    simp only [Set.indicator, Set.mem_ofPred_eq, hs, hrs, forall_const, ↓reduceIte]
    change Complex.exp (-Complex.I * (inner ℝ p.field
      (euclideanArea p.center (reversePath p.N x)) : ℂ) -
      ((β.val * ∫ t, p.potential
        (Paths.projectConfiguration p.N p.M (reversePath p.N x t)) ∂timeLaw : ℝ) : ℂ)) = _
    rw [ha, inner_neg_right, bridge_potential_reverse p hp]
    change _ = (starRingEnd ℂ) (Complex.exp _)
    rw [← Complex.exp_conj]
    congr 1
    dsimp only [euclideanArea, Paths.area]
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg]
    ring
  · have hrs : ¬∀ t, Paths.projectConfiguration p.N p.M (reversePath p.N x t) ∈ p.domain :=
      fun h => hs ((bridge_survival_reverse p x).1 h)
    simp only [Set.indicator, Set.mem_ofPred_eq, hs, hrs, ↓reduceIte, star_zero]

theorem N17HermitianStatement_holds : SFLean.Full.Magnetic.N17HermitianStatement := by
  intro hrev p hp β X Y _ _
  let U := Paths.representative p.N p.M X
  let V := Paths.representative p.N p.M Y
  have ha : ∀ᵐ x ∂Paths.euclideanBridge p.N β U V,
      euclideanArea p.center (reversePath p.N x) = -euclideanArea p.center x := by
    apply Measure.ae_smul_measure
    simpa only [piece_reverse] using hrev p.N β U V p.center
  change (∫ x, bridgeMultiplier p β x ∂Paths.euclideanBridge p.N β V U) =
    star (∫ x, bridgeMultiplier p β x ∂Paths.euclideanBridge p.N β U V)
  have hi : AEStronglyMeasurable (bridgeMultiplier p β)
      ((Paths.euclideanBridge p.N β U V).map (reversePath p.N)) := by
    rw [euclideanBridge_reverse]
    exact (bridgeMultiplier_integrable p hp β V U).aestronglyMeasurable
  rw [← euclideanBridge_reverse p.N β U V,
    integral_map (reversePath p.N).measurable.aemeasurable hi]
  calc
    (∫ x, bridgeMultiplier p β (reversePath p.N x) ∂Paths.euclideanBridge p.N β U V) =
        ∫ x, star (bridgeMultiplier p β x) ∂Paths.euclideanBridge p.N β U V :=
      integral_congr_ae (ha.mono fun x hx => bridgeMultiplier_reverse p hp β x hx)
    _ = star (∫ x, bridgeMultiplier p β x ∂Paths.euclideanBridge p.N β U V) :=
      integral_conj

end SFLean.Full.W.MGX067
