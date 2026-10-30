module

public import SFLean.Full.NCRI.AreaInputs
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

@[expose] public section

/-! Nonempty sectors, positive inertia, and rotation transport have independent contracts. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

def PackingStatement : Prop :=
  ∀ (Ω : Set R3) (L : Length) (a : ℝ) (N : ℕ), geometric Ω → 0 < a →
    (N : ℝ)*(4*Real.pi/3)*a^3 < L.val^3*size Ω → (configuration Ω N L a).Nonempty
def ConfigurationVectorStatement : Prop :=
  ∀ (Ω : Set R3) (L : Length) (a : ℝ) (N : ℕ), geometric Ω → 1 ≤ N → 0 < a →
    (configuration Ω N L a).Nonempty →
    ∃ u : SFLean.Full.Operators.ContainerJet N,
      u ∈ SFLean.Full.Operators.containerFormDomain N (dilate L Ω) a ∧
      ‖SFLean.Full.Operators.scalar u‖ = 1
def NormalizerStatement : Prop :=
  ∀ (Ω : Set R3) (L : Length) (a : ℝ) (N : ℕ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    mass Ω N L a T ≠ 0 ∧ mass Ω N L a T ≠ ⊤ ∧ IsProbabilityMeasure (law Ω N L a T)

def positionLaw (Ω : Set R3) (N : ℕ) (L : Length) (a : ℝ) (T : Temperature) :
    Measure (Fin N → R3) := (law Ω N L a T).map (fun x => x.2 0)
def axisMultiplier (N : ℕ) (L : Length) (n x₀ : R3) (X : Fin N → R3) : ℝ :=
  (1/2 : ℝ)*∑ j, ‖SFLean.Full.Defs.Paths.cross3 n (X j-L.val • x₀)‖^2
def PositionDensityStatement : Prop :=
  ∀ (Ω : Set R3) (L : Length) (a : ℝ) (N : ℕ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    IsProbabilityMeasure (positionLaw Ω N L a T) ∧
    positionLaw Ω N L a T ≪ SFLean.Full.Defs.Paths.configurationLebesgue N ∧
    ∀ᵐ X ∂positionLaw Ω N L a T, X ∈ configuration Ω N L a
def GibbsPositionStatement : Prop :=
  ∀ (Ω : Set R3) (L : Length) (a : ℝ) (N : ℕ) (T : Temperature),
    geometric Ω → 1 ≤ N → 0 < a → (configuration Ω N L a).Nonempty →
    ∀ n x₀ : R3, ‖n‖ = 1 →
      Integrable (axisMultiplier N L n x₀) (positionLaw Ω N L a T) ∧
      classicalInertia Ω N L a T n x₀ =
        ∫ X, axisMultiplier N L n x₀ X ∂positionLaw Ω N L a T
def AxisNullStatement : Prop :=
  ∀ (N : ℕ) (L : Length) (n x₀ : R3), 1 ≤ N → ‖n‖ = 1 →
    SFLean.Full.Defs.Paths.configurationLebesgue N {X | axisMultiplier N L n x₀ X = 0} = 0
def RadiusStatement : Prop :=
  ∀ Ω : Set R3, geometric Ω → ∀ x₀ : R3,
    0 < radius Ω x₀ ∧ ∀ y ∈ Ω, ‖y-x₀‖ ≤ radius Ω x₀
def AxisMultiplierBoundStatement : Prop :=
  ∀ (Ω : Set R3) (L : Length) (a : ℝ) (N : ℕ) (n x₀ : R3),
    geometric Ω → ‖n‖ = 1 →
    (∀ y ∈ Ω, ‖y-x₀‖ ≤ radius Ω x₀) → ∀ X ∈ configuration Ω N L a,
    0 ≤ axisMultiplier N L n x₀ X ∧
      axisMultiplier N L n x₀ X ≤ (N : ℝ)*L.val^2*radius Ω x₀^2/2
def AreaMeasurableStatement : Prop := ∀ N : ℕ, Measurable (area N)

theorem directional_rotation (hLaw : RotationLawStatement) (hArea : RotationAreaStatement)
    (hMeas : AreaMeasurableStatement) : DirectionalRotationStatement := by
  intro Ω N L a T Q hΩ hN ha hcfg hQ n
  obtain ⟨hmap, hmass, hlaw⟩ := hLaw Ω N L a T Q hΩ hN ha hcfg hQ
  have hf : Measurable (fun x : Sample N => inner ℝ (Q n) (area N x)) :=
    measurable_const.inner (hMeas N)
  unfold directionalVariance
  rw [hlaw, ProbabilityTheory.variance_map hf.aemeasurable hmap.aemeasurable]
  apply ProbabilityTheory.variance_congr
  filter_upwards [hArea Ω N L a T Q hΩ hN ha hcfg hQ] with x hx
  dsimp [Function.comp_def]
  rw [hx]
  exact Q.inner_map_map n (area N x)

theorem classical_inertia (hPos : PositionDensityStatement) (hGibbs : GibbsPositionStatement)
    (hNull : AxisNullStatement) (hRadius : RadiusStatement) (hBound : AxisMultiplierBoundStatement) :
    ClassicalInertiaStatement := by
  intro Ω N L a T hΩ hN ha hcfg n x₀ hn
  obtain ⟨hprob, hac, hsupp⟩ := hPos Ω L a N T hΩ hN ha hcfg
  haveI : IsProbabilityMeasure (positionLaw Ω N L a T) := hprob
  obtain ⟨hint, heq⟩ := hGibbs Ω L a N T hΩ hN ha hcfg n x₀ hn
  obtain ⟨hR, hRbound⟩ := hRadius Ω hΩ x₀
  have hnonneg : 0 ≤ᵐ[positionLaw Ω N L a T] axisMultiplier N L n x₀ := by
    filter_upwards [hsupp] with X hX
    exact (hBound Ω L a N n x₀ hΩ hn hRbound X hX).1
  have hupper : ∀ᵐ X ∂positionLaw Ω N L a T,
      axisMultiplier N L n x₀ X ≤ (N : ℝ)*L.val^2*radius Ω x₀^2/2 := by
    filter_upwards [hsupp] with X hX
    exact (hBound Ω L a N n x₀ hΩ hn hRbound X hX).2
  have hzero : positionLaw Ω N L a T {X | axisMultiplier N L n x₀ X = 0} = 0 :=
    hac (hNull N L n x₀ hN hn)
  have hpos : 0 < ∫ X, axisMultiplier N L n x₀ X ∂positionLaw Ω N L a T := by
    apply (integral_pos_iff_support_of_nonneg_ae hnonneg hint).2
    have hs : (Function.support (axisMultiplier N L n x₀))ᶜ =
        {X | axisMultiplier N L n x₀ X = 0} := by ext X; simp
    have hc : ∀ᵐ X ∂positionLaw Ω N L a T, X ∈ Function.support (axisMultiplier N L n x₀) := by
      rw [ae_iff]
      simpa [hs] using hzero
    have hm : positionLaw Ω N L a T (Function.support (axisMultiplier N L n x₀)) = 1 :=
      by
        have he : Function.support (axisMultiplier N L n x₀) =ᵐ[positionLaw Ω N L a T] univ := by
          filter_upwards [hc] with X hX
          simp [hX]
        simpa using measure_congr he
    rw [hm]
    norm_num
  refine ⟨hR, heq.symm ▸ hpos, ?_⟩
  rw [heq]
  simpa using integral_mono_ae hint (integrable_const ((N : ℝ)*L.val^2*radius Ω x₀^2/2)) hupper

end SFLean.Full.NCRI
