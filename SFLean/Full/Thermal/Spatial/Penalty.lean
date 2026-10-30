module

public import SFLean.Full.Thermal.Spatial.Tilt

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

def siteWeight (g : Geometry) (A : Finset Site) (v : Site) : ℝ :=
  if siteValid g v then Real.exp (-distanceTo g A (sitePoint v)) else 0

def ShellMasksStatement (C : ℝ) : Prop :=
  ∀ g, geometryValid g → ∀ A : Finset Site, A.Nonempty → sitesValid g A →
    ∀ h : ℝ, 0 ≤ h → ∃ O : Set Point, ∃ m : Masks,
      IsOpen O ∧ masksValid g O m ∧
      regionSize g O ≤ C*(h+4)^3*(A.card : ℝ) ∧
      (∀ x, distanceTo g A x ≤ h → m.inside x = 1) ∧
      (∀ x, h+1 ≤ distanceTo g A x → m.inside x = 0) ∧
      (∀ x, maskCost m x ≤ if h < distanceTo g A x ∧ distanceTo g A x < h+1 then C else 0)

def LatticeWeightsStatement (C : ℝ) : Prop :=
  ∀ g, geometryValid g → ∀ A : Finset Site, A.Nonempty → sitesValid g A →
    Summable (siteWeight g A) ∧ (∑' v, siteWeight g A v) ≤ C*(A.card : ℝ) ∧
    ∀ j (X : Config j),
      weightedCount g A X ≤ Real.exp 1 * ∑' v, siteWeight g A v*(cellCount g Finset.univ v X : ℝ)

def SpatialObservablesStatement (p : Parameters) : Prop :=
  ∀ j A (σ : State p.geometry j), sitesValid p.geometry A →
    stateValid (radius p) univ σ → finiteKinetic σ →
    finiteEntropy σ ∧
    Integrable (weightedCount p.geometry A) (positionLaw σ) ∧
    Integrable (cellTotal p.geometry A) (positionLaw σ) ∧
    Integrable (weightedPairs p.geometry A) (positionLaw σ) ∧
    (∀ b, Integrable (localizedClose p.geometry A (scale p b)) (positionLaw σ)) ∧
    (∀ W, smallField W → Integrable (particleSum W) (positionLaw σ)) ∧
    (∀ X : Config j, 0 ≤ weightedCount p.geometry A X ∧
      cellTotal p.geometry A X ≤ Real.exp 1 * weightedCount p.geometry A X)

def ShellPenaltyStatement (p : Parameters) (b a B E : ℝ) : Prop :=
  ∀ A : Finset Site, A.Nonempty → sitesValid p.geometry A → ∀ J, J ≤ p.N →
    ∀ W, smallField W → ∀ σ : State p.geometry J,
    stateValid (radius p) univ σ → finiteKinetic σ →
    ∀ h : ℝ, 0 ≤ h → ∃ O : Set Point, ∃ m : Masks,
      IsOpen O ∧ masksValid p.geometry O m ∧
      a*radius p*expect σ (fun X => ∑' v : Site,
        (if distanceTo p.geometry A (sitePoint v)+1 ≤ h then 1 else 0 : ℝ)*
        (cellCount p.geometry Finset.univ v X : ℝ)*((cellCount p.geometry Finset.univ v X : ℝ)-1)) +
      a*p.alpha*b⁻¹^3*(if 8 ≤ h then expect σ (localizedClose p.geometry A (scale p b)) else 0) -
      B*p.alpha*expect σ (particleSum (fun x => m.inside x ^ 2)) -
      expect σ (particleSum (maskCost m)) - E*p.alpha*(h+4)^3*(A.card : ℝ) ≤
        functional p W σ - freeEnergy p J W

def AveragedPenaltyStatement (p : Parameters) (b a B E : ℝ) : Prop :=
  ∀ A : Finset Site, A.Nonempty → sitesValid p.geometry A → ∀ J, J ≤ p.N →
    ∀ W, smallField W → ∀ σ : State p.geometry J,
    stateValid (radius p) univ σ → finiteKinetic σ →
    a*radius p*expect σ (weightedPairs p.geometry A) -
      B*p.alpha*expect σ (weightedCount p.geometry A) +
      a*p.alpha*b⁻¹^3*expect σ (localizedClose p.geometry A (scale p b)) -
      E*p.alpha*(A.card : ℝ) ≤ functional p W σ - freeEnergy p J W

def ExpectedSquareStatement (p : Parameters) (a B E C : ℝ) : Prop :=
  ∀ A : Finset Site, A.Nonempty → sitesValid p.geometry A → ∀ j (σ : State p.geometry j),
    stateValid (radius p) univ σ → finiteKinetic σ →
    p.alpha*expect σ (weightedCount p.geometry A) - C*p.alpha*density p*(A.card : ℝ) ≤
      a*radius p*expect σ (weightedPairs p.geometry A) -
        B*p.alpha*expect σ (weightedCount p.geometry A) - E*p.alpha*(A.card : ℝ)

def LocalPenaltyStatement (p : Parameters) (d : ThermalData p.geometry) (b c C : ℝ) : Prop :=
  ∀ A : Finset Site, A.Nonempty → sitesValid p.geometry A → localPenalty p d b c C A

def FieldDensityStatement (p : Parameters) (d : ThermalData p.geometry) (C : ℝ) : Prop :=
  ∀ A : Finset Site, sitesValid p.geometry A → fieldDensity p d C A

theorem smallField_bounded {W : Point → ℝ} (hW : smallField W) : boundedField W :=
  ⟨hW.1, 1, zero_le_one, hW.2⟩

theorem penalty_assembly (p : Parameters) (d : ThermalData p.geometry) (b a B E C : ℝ)
    (ho : SpatialObservablesStatement p) (hav : AveragedPenaltyStatement p b a B E)
    (hsq : ExpectedSquareStatement p a B E C) : LocalPenaltyStatement p d b a C := by
  intro A hA hv J hJ W hW σ hσ hk
  have hobs := ho J A σ hv hσ hk
  refine ⟨hobs.1, hobs.2.2.2.2.2.1 W hW, hobs.2.1, hobs.2.2.2.2.1 b, ?_⟩
  have h1 := hav A hA hv J hJ W hW σ hσ hk
  have h2 := hsq A hA hv J σ hσ hk
  nlinarith

theorem density_from_penalty (p : Parameters) (d : ThermalData p.geometry) (b c C : ℝ)
    (ha : 0 < p.alpha) (hc : 0 ≤ c) (hb : 0 < b)
    (hg : GibbsStateStatement p d) (heq : GibbsEqualityStatement p d)
    (hn : NonzeroSectorsStatement p) (ho : SpatialObservablesStatement p)
    (hp : LocalPenaltyStatement p d b c C) : FieldDensityStatement p d (Real.exp 1*C) := by
  intro A hA J hJ W hW
  have hgs := hg J (hn J (by omega)) W (smallField_bounded hW)
  have hobs := ho J A (gibbs p d J W) hA hgs.2.1 hgs.2.2.1
  refine ⟨hobs.2.2.1, ?_⟩
  by_cases hne : A.Nonempty
  · have hpen := (hp A hne hA J hJ W hW (gibbs p d J W) hgs.2.1 hgs.2.2.1).2.2.2.2
    rw [heq J W (smallField_bounded hW) hgs, sub_self] at hpen
    have hkn : 0 ≤ expect (gibbs p d J W) (localizedClose p.geometry A (scale p b)) := by
      apply integral_nonneg
      intro X
      simp only [localizedClose]
      positivity
    have hcoeff : 0 ≤ c*b⁻¹^3 := by positivity
    have hcount : expect (gibbs p d J W) (weightedCount p.geometry A) ≤ C*density p*(A.card : ℝ) := by
      nlinarith [mul_nonneg hcoeff hkn]
    have hcmp : expect (gibbs p d J W) (cellTotal p.geometry A) ≤
        Real.exp 1 * expect (gibbs p d J W) (weightedCount p.geometry A) := by
      calc
        _ ≤ ∫ X, Real.exp 1 * weightedCount p.geometry A X ∂positionLaw (gibbs p d J W) :=
          integral_mono hobs.2.2.1 (hobs.2.1.const_mul _) (fun X => (hobs.2.2.2.2.2.2 X).2)
        _ = _ := integral_const_mul _ _
    nlinarith [Real.exp_pos 1]
  · have he : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst A
    simp [expect, cellTotal]

end SFLean.Full.Thermal.Spatial
