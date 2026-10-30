module

public import SFLean.Full.Thermal.Spatial.Probability

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

def coordinateDistance (g : Geometry) (x y : Point) (c : Fin 3) : ℝ :=
  match g with
  | .torus L => dist (x c : AddCircle L.val) (y c : AddCircle L.val)
  | .container _ => |x c-y c|

def centralRegion (g : Geometry) (A : Finset Site) (a : ℝ) : Set Point :=
  {x | ∃ v ∈ A, ∀ c, coordinateDistance g x (sitePoint v) c < a}

def fillingNumber (p : Parameters) (A : Finset Site) (eta : ℝ) : ℕ :=
  ⌊eta*density p*(A.card : ℝ)⌋₊

def FillingOrbitalStatement (C : ℝ) : Prop :=
  ∀ g, geometryValid g → ∀ A : Finset Site, A.Nonempty → interiorSites g A →
    ∃ w : Orbital, orbitalValid g w ∧
      tsupport w.value ⊆ centralRegion g A (1/8) ∧
      w.bound ≤ C/(A.card : ℝ) ∧ w.cost ≤ C

def FillingVectorStatement (p : Parameters) (eta C : ℝ) : Prop :=
  ∀ A : Finset Site, A.Nonempty → interiorSites p.geometry A →
    let k := fillingNumber p A eta
    ∃ ψ ∈ formDomain p.geometry (radius p) k univ true,
      ‖ψ.1‖ = 1 ∧ kinetic ψ ≤ C*(k : ℝ)*(1+radius p*(k : ℝ)/(A.card : ℝ)) ∧
      ∀ᵐ X ∂configLaw p.geometry k, ψ.1 X ≠ 0 → ∀ i, X i ∈ centralRegion p.geometry A (1/8)

def FillingIsometryStatement (p : Parameters) (A : Finset Site) (k : ℕ)
    (ψ : Jet p.geometry k) : Prop :=
  ψ ∈ formDomain p.geometry (radius p) k univ true → ‖ψ.1‖ = 1 →
  (∀ᵐ X ∂configLaw p.geometry k, ψ.1 X ≠ 0 → ∀ i, X i ∈ centralRegion p.geometry A (1/8)) →
  radius p < 1/8 → ∀ n (ρ : State p.geometry n), stateValid (radius p) univ ρ → finiteKinetic ρ → finiteEntropy ρ →
    (∀ᵐ X ∂positionLaw ρ, ∀ i, X i ∉ centralRegion p.geometry A (1/4)) →
    ∃ τ : State p.geometry (n+k), stateValid (radius p) univ τ ∧
      finiteKinetic τ ∧ finiteEntropy τ ∧ entropy τ = entropy ρ ∧
      stateKinetic τ = stateKinetic ρ + kinetic ψ

def ShortageProfileStatement (p : Parameters) (A : Finset Site) (phi : Point → ℝ) (C : ℝ) : Prop :=
  multiplierValid p.geometry p.N (particleSum phi) ∧
  (∀ x, 0 ≤ phi x ∧ phi x ≤ 1) ∧
  (∀ X : Config p.N, particleSum phi X ≤ cellTotal p.geometry A X) ∧
  (∀ᵐ X ∂configLaw p.geometry p.N,
    gradientSq (particleSum phi) X ≤ C*particleSum phi X)

def ShortagePenaltyStatement (p : Parameters) (A : Finset Site) (phi : Point → ℝ)
    (a B : ℝ) : Prop :=
  ∀ σ : State p.geometry p.N, stateValid (radius p) univ σ → finiteKinetic σ →
    finiteEntropy σ ∧ Integrable (particleSum phi) (positionLaw σ) ∧
    a*p.alpha*density p*(A.card : ℝ) - B*p.alpha*expect σ (particleSum phi) ≤
      functional p (fun _ => 0) σ - freeEnergy p p.N (fun _ => 0)

def negativeLogMoment (p : Parameters) (d : ThermalData p.geometry)
    (phi : Point → ℝ) (lambda : ℝ) : ℝ :=
  -Real.log (∫ X, Real.exp (-2*lambda*particleSum phi X) ∂equilibriumLaw p d)

def ShortageDifferentialStatement (p : Parameters) (d : ThermalData p.geometry)
    (A : Finset Site) (phi : Point → ℝ) (a : ℝ) : Prop :=
  ContinuousOn (negativeLogMoment p d phi) (Icc 0 1) ∧
  negativeLogMoment p d phi 0 = 0 ∧
  ∀ lambda ∈ Ioo (0 : ℝ) 1,
    negativeLogMoment p d phi lambda ≤ a*density p*(A.card : ℝ) →
    ∃ v : ℝ, HasDerivAt (negativeLogMoment p d phi) v lambda ∧
      2*a*density p*(A.card : ℝ) ≤ v

def DifferentialBarrierStatement : Prop :=
  ∀ (L : ℝ → ℝ) (a : ℝ), 0 < a → ContinuousOn L (Icc 0 1) → L 0 = 0 →
    (∀ x ∈ Ioo (0 : ℝ) 1, L x ≤ a → ∃ v, HasDerivAt L v x ∧ 2*a ≤ v) → a ≤ L 1

def LowMomentStatement (p : Parameters) (d : ThermalData p.geometry)
    (A : Finset Site) (phi : Point → ℝ) (a : ℝ) : Prop :=
  exponentialMoment (equilibriumLaw p d) (particleSum phi) (-2) ≤
    ENNReal.ofReal (Real.exp (-a*density p*(A.card : ℝ)))

def LowTailStatement (p : Parameters) (d : ThermalData p.geometry) (ell c : ℝ) : Prop :=
  ∀ A : Finset Site, interiorSites p.geometry A → lowTail p d ell c A

theorem lowTail_from_moment (p : Parameters) (d : ThermalData p.geometry)
    (A : Finset Site) (phi : Point → ℝ) (ell a C : ℝ)
    (hprofile : ShortageProfileStatement p A phi C)
    (hmoment : LowMomentStatement p d A phi a)
    (hQ : Measurable (particleSum (j:=p.N) phi)) : lowTail p d ell (a-2*ell) A := by
  have hs : ∀ X ∈ lowEvent p ell A,
      0 ≤ (-2 : ℝ)*(particleSum phi X - ell*density p*(A.card : ℝ)) := by
    intro X hX
    have hcount : cellTotal p.geometry A X ≤ ell*density p*(A.card : ℝ) := by
      calc
        _ ≤ ∑ v ∈ A, ell*density p := Finset.sum_le_sum (fun v hv => (hX v hv).le)
        _ = _ := by simp; ring
    linarith [hprofile.2.2.1 X]
  have h := exponentialMarkov (Config p.N) (equilibriumLaw p d) (particleSum phi) hQ
    (lowEvent p ell A) (-2) (ell*density p*(A.card : ℝ)) (-a*density p*(A.card : ℝ)) hs hmoment
  unfold lowTail
  convert h using 1
  congr 3
  ring

end SFLean.Full.Thermal.Spatial
