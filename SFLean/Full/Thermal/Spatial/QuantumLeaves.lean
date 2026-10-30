module

public import SFLean.Full.Thermal.Spatial.Assembly

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

def densityState {g : Geometry} {j : ℕ} (σ : State g j) : Prop := spectralStateValid σ

def ColorSectorIsometryStatement : Prop :=
  ∀ g J m O, masksValid g O m →
    ∃ V : Fin (J+1) → Scalar g J →L[ℂ] Scalar g J,
      (∀ j u, ∀ᵐ X ∂configLaw g J,
        V j u X = (Real.sqrt (Nat.choose J j.val) : ℂ) *
          (sectorFactor m j.val X : ℂ) * u X) ∧
      ∀ u ∈ physicalScalar g 0 J true, (∑ j, ‖V j u‖^2) = ‖u‖^2

def ColorSpectralizationStatement (p : Parameters) : Prop :=
  ∀ J O m (σ : State p.geometry J), IsOpen O → masksValid p.geometry O m →
    stateValid (radius p) univ σ → finiteKinetic σ →
    ∃ l : LocalizationData p.geometry J, localizationRelation σ m l ∧
      (∀ j, 0 ≤ l.weight j) ∧ (∑ j, l.weight j)=1 ∧
      ∀ j, 0 < l.weight j → densityState (l.inside j) ∧ densityState (l.outside j)

def ColorMarginalDomainStatement (p : Parameters) : Prop :=
  ∀ J O m (σ : State p.geometry J) l, IsOpen O → masksValid p.geometry O m →
    stateValid (radius p) univ σ → finiteKinetic σ → localizationRelation σ m l →
    (∀ j, 0 ≤ l.weight j) → (∑ j, l.weight j)=1 →
    (∀ j, 0 < l.weight j → densityState (l.inside j) ∧ densityState (l.outside j)) →
      ∃ l' : LocalizationData p.geometry J,
        localizationRelation σ m l' ∧ localizationValid p O l'

def TiltConstructionStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ G, multiplierValid p.geometry p.N G →
    Integrable (fun X => Real.exp (2*G X)) (equilibriumLaw p d) ∧ 0 < tiltMoment p d G ∧
    ∃ σ τ : State p.geometry p.N,
      stateValid (radius p) univ σ ∧ finiteKinetic σ ∧ finiteEntropy σ ∧
      stateValid (radius p) univ τ ∧ finiteKinetic τ ∧ finiteEntropy τ ∧
      tiltRelation p d G σ ∧ companionRelation p d G τ ∧
      Integrable G (positionLaw σ) ∧ Integrable (gradientSq G) (positionLaw σ)

def SquareRootSpectrumStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ G, multiplierValid p.geometry p.N G → ∀ σ τ : State p.geometry p.N,
    stateValid (radius p) univ σ → finiteKinetic σ → finiteEntropy σ →
    stateValid (radius p) univ τ → finiteKinetic τ → finiteEntropy τ →
    tiltRelation p d G σ → companionRelation p d G τ → entropy σ = entropy τ

def WeakEigenfunctionProductStatement (p : Parameters) : Prop :=
  ∀ G, multiplierValid p.geometry p.N G → ∀ e u,
    weakEigenvector p.geometry (radius p) p.N (fun _ => 0) e u →
    ∃ v ∈ formDomain p.geometry (radius p) p.N univ true,
      (∀ᵐ X ∂configLaw p.geometry p.N, v.1 X = (Real.exp (G X) : ℂ)*u.1 X) ∧
      Integrable (fun X => gradientSq G X*Real.exp (2*G X)*‖u.1 X‖^2)
        (configLaw p.geometry p.N) ∧
      kinetic v = e*‖v.1‖^2 +
        ∫ X, gradientSq G X*Real.exp (2*G X)*‖u.1 X‖^2 ∂configLaw p.geometry p.N

def classicalTiltMean (p : Parameters) (d : ThermalData p.geometry) (G : Config p.N → ℝ) : ℝ :=
  (∫ X, G X*Real.exp (2*G X) ∂equilibriumLaw p d) / tiltMoment p d G

def SimpleMixtureStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  ∀ G : Config p.N → ℝ, Measurable G → (Set.range G).Finite → (∃ M, ∀ X, |G X| ≤ M) →
    ∀ τ : State p.geometry p.N,
      stateValid (radius p) univ τ → finiteKinetic τ → finiteEntropy τ →
      companionRelation p d G τ →
      Integrable (fun X => G X*Real.exp (2*G X)) (equilibriumLaw p d) ∧
      0 < tiltMoment p d G ∧
      functional p (fun _ => 0) τ-freeEnergy p p.N (fun _ => 0) ≤
        p.T*(2*classicalTiltMean p d G-Real.log (tiltMoment p d G))

def SimpleApproximationStatement (p : Parameters) (d : ThermalData p.geometry) : Prop :=
  SimpleMixtureStatement p d → TiltRelativeEntropyStatement p d

def FillingMapStatement (p : Parameters) (A : Finset Site) (k : ℕ)
    (ψ : Jet p.geometry k) : Prop :=
  ψ ∈ formDomain p.geometry (radius p) k univ true → ‖ψ.1‖ = 1 →
  (∀ᵐ X ∂configLaw p.geometry k, ψ.1 X ≠ 0 → ∀ i, X i ∈ centralRegion p.geometry A (1/8)) →
  radius p < 1/8 → ∀ n,
    ∃ U : Scalar p.geometry n →L[ℂ] Scalar p.geometry (n+k),
      (∀ f, ∀ᵐ X ∂configLaw p.geometry (n+k),
        U f X = ((Real.sqrt (Nat.choose (n+k) k) / (Nat.factorial (n+k) : ℝ) : ℝ) : ℂ) *
          ∑ π : Equiv.Perm (Fin (n+k)),
            f (fun i => X (π (Fin.castAdd k i))) * ψ.1 (fun i => X (π (Fin.natAdd n i)))) ∧
      ∀ u ∈ formDomain p.geometry (radius p) n univ true,
        (∀ᵐ X ∂configLaw p.geometry n, u.1 X ≠ 0 → ∀ i, X i ∉ centralRegion p.geometry A (1/4)) →
        ∃ v ∈ formDomain p.geometry (radius p) (n+k) univ true,
          v.1 = U u.1 ∧ ‖v.1‖ = ‖u.1‖ ∧ kinetic v = kinetic u + kinetic ψ*‖u.1‖^2

theorem colorDomain_assembly (p : Parameters) (hs : ColorSpectralizationStatement p)
    (hd : ColorMarginalDomainStatement p) : ColorDomainStatement p := by
  intro J O m σ hO hm hσ hk
  obtain ⟨l, hl, hw, hsum, hstates⟩ := hs J O m σ hO hm hσ hk
  obtain ⟨l', hl', hv⟩ := hd J O m σ l hO hm hσ hk hl hw hsum hstates
  exact ⟨l', hl', hv⟩

theorem tiltSpectral_assembly (p : Parameters) (d : ThermalData p.geometry)
    (hc : TiltConstructionStatement p d) (hs : SquareRootSpectrumStatement p d) :
    TiltSpectralStatement p d := by
  intro G hG
  obtain ⟨hi, hpos, σ, τ, hσ, hkσ, heσ, hτ, hkτ, heτ, ht, hcomp, hint, hgrad⟩ := hc G hG
  exact ⟨hi, hpos, σ, τ, hσ, hkσ, heσ, hτ, hkτ, heτ, ht, hcomp,
    hs G hG σ τ hσ hkσ heσ hτ hkτ heτ ht hcomp, hint, hgrad⟩

end SFLean.Full.Thermal.Spatial
