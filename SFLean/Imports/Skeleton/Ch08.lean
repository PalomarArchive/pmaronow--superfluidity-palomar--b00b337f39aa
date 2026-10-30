module

public import SFLean.Statements.Skeleton.Hypotheses

@[expose] public section

noncomputable section
open MeasureTheory
namespace SFLean.Skeleton

/-- Definition 8.4 (`def:thermal-certificate`): the certificate's lower and upper occupation tests. -/
def CertificateCountBoundsStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams), SpatialAdmissible W sc →
    ScaledValid d q → ∀ (H1 : ℝ) (v : (W.slab sc d q).Cell) (s : (W.slab sc d q).Sample),
      (W.slab sc d q).certificate H1 v s →
        sc.ℓ * q.D d ≤ (W.slab sc d q).initialCount v s ∧
        ((W.slab sc d q).initialCount v s : ℝ) ≤ H1 * q.D d

/-- Section 8.1 (`sec:thermal-setting`): a positive torus side has a cell. -/
def TorusActiveNonemptyStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (q : ScaledParams), 100 ≤ q.K → (W.slab sc .torus q).active.Nonempty

/-- Definition 3.7 and Lemma 8.2 (`def:id-path-measure`, `lem:thermal-slab`): both slab laws are probabilities. -/
def ThermalLawsProbabilityStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams), d.Valid → ScaledValid d q →
    0 < q.α → W.cfg d q.N q.K (q.r d) → q.t ∈ Set.Ioc 0 1 → q.δ < q.β →
      IsProbabilityMeasure (W.slab sc d q).P ∧ IsProbabilityMeasure (W.slab sc d q).Ppur

/-- Equation (8.10), used in the first paragraph of Corollary 9.12's proof (`eq:thermal-scales`).
This threshold is imported in L1 core; its arithmetic belongs to the deferred local slab work.
-/
def ThermalScalesThresholdStatement (W : World) : Prop :=
  ∀ sc : Spatial, SpatialAdmissible W sc → ∀ t ∈ Set.Ioc (0 : ℝ) 1,
    ∃ Dscale : ℝ, ∀ (d : Domain) (q : ScaledParams), d.Valid → ScaledValid d q →
      q.t = t → Dscale ≤ q.D d → q.α ∈ Set.Icc (sc.α0 / 2) (2 * sc.α0) →
        (W.slab sc d q).scales

/-- Lemma 8.2 (`lem:thermal-slab`): agreement on the path events used for certificates. -/
def LemThermalSlabStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams), d.Valid → ScaledValid d q →
    0 < q.α → W.cfg d q.N q.K (q.r d) → q.t ∈ Set.Ioc 0 1 → q.δ < q.β → ∀ H1 : ℝ, ∀ A : Finset (W.slab sc d q).Cell,
      (W.slab sc d q).P {s | ∀ v ∈ A, ¬ (W.slab sc d q).certificate H1 v s} =
      (W.slab sc d q).Ppur {s | ∀ v ∈ A, ¬ (W.slab sc d q).certificate H1 v s}

/-- Definition 8.4 (`def:thermal-certificate`): certificates weaken as H1 increases. -/
def CertificateMonoStatement (W : World) : Prop :=
  ∀ (sc : Spatial) (d : Domain) (q : ScaledParams) (H1 H2 : ℝ), H1 ≤ H2 →
    ∀ v s, (W.slab sc d q).certificate H1 v s → (W.slab sc d q).certificate H2 v s

/-- Lemma 8.9 and Proposition A.23 in the Euclidean bridge section of Appendix A
(`lem:thermal-useful`, `prop:walls-bridges`): the time cutoff depends on H1.
Reading: this combines the two geometries in the bounded-alpha local chart setting.
The explanatory sentence after Lemma 8.9 supplies the order; no thermal bound is imposed.
-/
def LemThermalUsefulStatement (W : World) : Prop :=
  ∀ sc : Spatial, SpatialAdmissible W sc → ∀ H1 : ℝ, 0 < H1 →
    ∃ tu ∈ Set.Ioc 0 1, ∀ t ∈ Set.Ioc 0 tu, ∃ Du : ℝ,
      ∀ (d : Domain) (q : ScaledParams), UsefulSetting sc d q →
        q.t = t → Du ≤ q.D d → (W.slab sc d q).usefulLabels H1 t

/-- Proposition 8.5 (`prop:thermal-certificates`): conclusion for a fixed coefficient and threshold. -/
def ThermalCertificatesHolds (W : World) (sc : Spatial) (κ : ℝ) (K1 : ℕ) : Prop :=
  ∀ p1 : ℝ, 0 < p1 → ∃ H1 tbar : ℝ, tbar ∈ Set.Ioc 0 1 ∧
    ∀ t ∈ Set.Ioc 0 tbar, ∃ D0 : ℝ, ∀ q : ScaledParams,
      q.t = t → K1 ≤ q.K → D0 ≤ q.D .torus → ThermalWindow sc .torus q κ →
      (W.slab sc .torus q).JointBound (W.slab sc .torus q).Ppur H1 p1

/-- Proposition 8.5 (`prop:thermal-certificates`), as printed.
This is a target statement, discharged from Proposition B.4 rather than assumed.
-/
def PropThermalCertificatesStatement (W : World) : Prop :=
  ∃ κ ∈ Set.Ioc 0 (1 / 16 : ℝ), ∀ sc : Spatial, SpatialAdmissible W sc →
    ∃ K1 : ℕ, ThermalCertificatesHolds W sc κ K1

/-- Proposition 8.10 (`prop:thermal-container`), selected depth-64 specialization
for the active cells of Section 9.1. No assertion for arbitrary interior depth is made.
Reading: choose H1 large means every H1 beyond a threshold, as required by Step 5.
-/
def PropThermalContainerStatement (W : World) : Prop :=
  ∀ sc : Spatial, SpatialAdmissible W sc → ∀ p1 : ℝ, 0 < p1 → ∃ Hstar : ℝ, ∀ H1 ≥ Hstar,
      ∃ tstar ∈ Set.Ioc 0 1, ∀ t ∈ Set.Ioc 0 tstar, ∃ D0 : ℝ,
        ∀ Ω : Container, Ω.Valid → ∀ q : ScaledParams,
          q.t = t → W.KOmega Ω 64 ≤ q.K → D0 ≤ q.D (.box Ω) →
          ThermalWindow sc (.box Ω) q kappaT →
          (W.slab sc (.box Ω) q).JointBound (W.slab sc (.box Ω) q).P H1 p1 ∧
          (W.slab sc (.box Ω) q).usefulLabels H1 t

end SFLean.Skeleton
