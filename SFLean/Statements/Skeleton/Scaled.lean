module

public import SFLean.Statements.Skeleton.Main
public import SFLean.Statements.Skeleton.Choices

@[expose] public section

noncomputable section
open MeasureTheory
namespace SFLean.Skeleton

/-- Proposition 10.1 (`prop:stiff-scaled`): all three printed inequalities. -/
def StiffScaledConclusion (W : World) (s : VolumeThreshold W) (q : ScaledParams) : Prop :=
  let B := W.bose .torus q.N q.K (q.r .torus) q.T
  (q.nbeta : ℝ) * q.K * (q.D .torus) ^ (1 / 4 : ℝ) / (4 * s.toStep6.Csharp) ≤
    B.variance .winding B.μ e1 ∧
  q.T * q.nbeta / (8 * s.toStep6.Csharp * (q.D .torus) ^ (3 / 4 : ℝ)) ≤ B.fs ∧
  1 / (16 * s.toStep6.Csharp * s.toStep5.delta * (q.D .torus) ^ (3 / 4 : ℝ)) ≤
    q.T * q.nbeta / (8 * s.toStep6.Csharp * (q.D .torus) ^ (3 / 4 : ℝ))

/-- Proposition 10.1 (`prop:stiff-scaled`), for every record satisfying the printed choices.
The nonempty configuration domain is the standing assumption implicit in the Bose law.
-/
def PropStiffScaledStatement (W : World) : Prop :=
  ∀ (s : VolumeThreshold W) (q : ScaledParams), ScaledInput W s .torus q →
    s.K0 ≤ q.K → StiffScaledConclusion W s q

/-- Equations (10.8), (11.4) (`eq:stiff-chi`, `eq:ncri-chi`): intermediate matching-law
estimates. These are not the printed marked-law equations; MarkedSurgeryEstimates is. -/
def SurgeryEstimates (W : World) (s : VolumeThreshold W) (d : Domain) (q : ScaledParams) : Prop :=
  let S := W.slab s.sc d q
  S.Regular d.observable s.toStep6.mst ∧ S.preserves d.observable s.toStep6.mst ∧
  S.chiSq S.μ (S.Q d.observable s.toStep6.mst) ≤
    ENNReal.ofReal (s.toStep6.Csharp * (q.D d) ^ (-(1 / 4 : ℝ)) / familyScale d q) ∧
  (∀ a ∈ Finset.Icc 1 q.m, 1 / 2 ≤ S.acceptance d.observable s.toStep6.mst S.μ a) ∧
  1 / 2 ≤ S.totalAcceptance d.observable s.toStep6.mst S.μ

/-- Equations (10.8), (11.4) (`eq:stiff-chi`, `eq:ncri-chi`): the constructed kernel and actual marked-law
regularity, divergence bound, and outgoing-mass acceptance bound, including its
intermediate value one minus Cacc times p. All laws and subkernel masses are explicit. -/
def MarkedSurgeryEstimates (W : World) (s : VolumeThreshold W)
    (d : Domain) (q : ScaledParams) : Prop :=
  let S := W.slab s.sc d q
  S.ConstructedSurgery d.observable q.m s.toStep6.mst ∧
  IsProbabilityMeasure S.μm ∧ ProbabilityTheory.IsMarkovKernel (S.Qm d.observable s.toStep6.mst) ∧
  S.μm.bind (S.Qm d.observable s.toStep6.mst) ≪ S.μm ∧
  MemLp (fun x => ((S.μm.bind (S.Qm d.observable s.toStep6.mst)).rnDeriv S.μm x).toReal) 2 S.μm ∧
  S.preservesCuts (S.Qm d.observable s.toStep6.mst) ∧
  S.chiSqM S.μm (S.Qm d.observable s.toStep6.mst) ≤
    ENNReal.ofReal (s.toStep6.Csharp * (q.D d) ^ (-(1 / 4 : ℝ)) / familyScale d q) ∧
  (∀ a ∈ Finset.Icc 1 q.m, ∀ x, S.qGroup d.observable s.toStep6.mst a x Set.univ ≤ 1) ∧
  (∀ a ∈ Finset.Icc 1 q.m,
    ENNReal.ofReal (1 - s.rc.Cacc * s.toStep6.p) ≤
      ∫⁻ x, S.qGroup d.observable s.toStep6.mst a (S.markedState x) Set.univ ∂S.μm) ∧
  ENNReal.ofReal (1 / 2 : ℝ) ≤ ENNReal.ofReal (1 - s.rc.Cacc * s.toStep6.p) ∧
  ENNReal.ofReal (1 - s.rc.Cacc * s.toStep6.p) ≤
    ENNReal.ofReal (1 / (q.m : ℝ)) *
      ∑ a ∈ Finset.Icc 1 q.m,
        ∫⁻ x, S.qGroup d.observable s.toStep6.mst a (S.markedState x) Set.univ ∂S.μm

/-- Equation (10.8) (`eq:stiff-chi`): marked torus divergence and acceptance. -/
def EqStiffChiStatement (W : World) : Prop :=
  ∀ (s : VolumeThreshold W) (q : ScaledParams), ScaledInput W s .torus q →
    s.K0 ≤ q.K → MarkedSurgeryEstimates W s .torus q

/-- Equation (11.4) (`eq:ncri-chi`): container divergence and acceptance at inner scale H. -/
def EqNcriChiStatement (W : World) : Prop :=
  ∀ (s : VolumeThreshold W) (Ω : Container), Ω.Valid →
    ∀ (threshold : ContainerThreshold W s Ω) (q : ScaledParams),
      ScaledInput W s (.box Ω) q → threshold.K0 ≤ q.K →
        MarkedSurgeryEstimates W s (.box Ω) q

/-- Corollary 11.8 (`cor:ncri-slab-gain`): both the intermediate and final area gain. -/
def CorNcriSlabGainStatement (W : World) : Prop :=
  ∀ (s : VolumeThreshold W) (Ω : Container), Ω.Valid →
    ∀ (threshold : ContainerThreshold W s Ω) (q : ScaledParams),
      ScaledInput W s (.box Ω) q → threshold.K0 ≤ q.K →
        let S := W.slab s.sc (.box Ω) q
        cg * (Hnat Ω.Rin q.K : ℝ) ^ 2 ≤ (nH (Hnat Ω.Rin q.K) : ℝ) ^ 2 / 1000 ∧
        (nH (Hnat Ω.Rin q.K) : ℝ) ^ 2 / 1000 ≤ S.gain .area e3 S.μm (S.Qm .area s.toStep6.mst)

/-- Proposition 11.9 (`prop:ncri-scaled`): rotated joint bound, original directional variance. -/
def PropNcriScaledStatement (W : World) : Prop :=
  ∀ (s : VolumeThreshold W) (Ω : Container), Ω.Valid →
    ∀ (threshold : ContainerThreshold W s Ω) (q : ScaledParams) (n : R3) (Θ : Rotation),
      ‖n‖ = 1 → IsRotation Θ → Θ n = e3 →
      ScaledInput W s (.box (W.rotate Θ Ω)) q → threshold.K0 ≤ q.K →
        let B := W.bose (.box Ω) q.N q.K (q.r (.box Ω)) q.T
        s.toStep9.cOmega Ω * (q.D (.box Ω)) ^ (1 / 4 : ℝ) * q.β * (q.K : ℝ) ^ 5 ≤
          B.variance .area B.μ n

/-- Remark 1.10 (`rem:intro-units`), algebraic coefficient projection only.
This states temperature conversion and two rearranged response coefficients;
it does not identify physical responses, the generator, or exponential moments. -/
def PhysicalUnitsStatement : Prop :=
  ∀ hbar mass β N L varW varA : ℝ, 0 < hbar → 0 < mass → 0 < β → 0 < N → 0 < L →
    let κ := kineticCoefficient hbar mass
    mass * L ^ 2 * varW / (β * hbar ^ 2 * N) = L ^ 2 * varW / (2 * β * κ * N) ∧
    4 * mass ^ 2 * varA / (β * hbar ^ 2) = 2 * mass * varA / (β * κ) ∧
    ∀ α0 a ρ : ℝ, 0 < α0 → 0 < a → 0 < ρ → 1 < Drho α0 a ρ →
      κ * Tstar kappaT α0 a ρ = κ * kappaT * ρ * a / Real.log (Drho α0 a ρ)

end SFLean.Skeleton
