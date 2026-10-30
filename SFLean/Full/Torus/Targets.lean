module

public import SFLean.Full.Torus.SurgeryBridge
public import SFLean.Full.Winding.Targets
public import SFLean.Statements.Skeleton.Main
public import SFLean.Proofs.Skeleton.PhysicalRescaling
public import SFLean.Proofs.Skeleton.FinalPower
public import SFLean.Proofs.Skeleton.Q2a
public import SFLean.Proofs.Skeleton.Q2b
public import SFLean.Proofs.Skeleton.LiminfComparison

@[expose] public section

/-! Physical, operator-curvature targets and their exact normalization, P:503–614. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical
namespace SFLean.Full.Torus
open SFLean.Full.Defs.Paths

/-- A total extension outside the physical domain; all applications prove the guards. -/
def response (N : ℕ) (L a T : ℝ) : ℝ :=
  if h : 0 < N ∧ 0 < L ∧ 0 < T then
    SFLean.Full.Operators.superfluidFraction N h.1 ⟨L,h.2.1⟩ a ⟨T,h.2.2⟩ else 0
def physicalFreeEnergy (N : ℕ) (L a T θ : ℝ) : ℝ :=
  if h : 0 < L ∧ 0 < T then
    SFLean.Full.Operators.torusFreeEnergy N ⟨L,h.1⟩ a ⟨T,h.2⟩ θ else 0
def configurationNonempty (N : ℕ) (L a : ℝ) : Prop :=
  ∃ hL : 0 < L, (allowed N ⟨L,hL⟩ a).Nonempty
def physicalLaw (N : ℕ) (L a T : ℝ) : Measure R3 :=
  if h : 0 < L ∧ 0 < T then
    (bose N ⟨L,h.1⟩ a ⟨T⁻¹,inv_pos.mpr h.2⟩).map (winding N ⟨L,h.1⟩) else Measure.dirac 0
def normalizedLaw (N : ℕ) (L a T ρ : ℝ) : Measure R3 :=
  (physicalLaw N L a T).map (fun x => ((1/T)*ρ*L)^(-(1/2 : ℝ)) • x)
def density (N : ℕ) (L : ℝ) : ℝ := N/L^3
def Tstar (α0 a ρ : ℝ) : ℝ := SFLean.Skeleton.Tstar SFLean.Skeleton.kappaT α0 a ρ
def Thermodynamic (N : ℕ → ℕ) (L : ℕ → ℝ) (ρ : ℝ) : Prop :=
  SFLean.Skeleton.ThermodynamicSequence .torus N L ρ
def UniformHolds (α0 c₀ c₁ : ℝ) : Prop :=
  ∀ a ρ1 ρ2 : ℝ, 0 < a → 0 < ρ1 → ρ1 ≤ ρ2 → ρ2*a^3 ≤ 2*c₀ →
    ∃ L0 > 0, ∀ L ≥ L0, ∀ N : ℕ, density N L ∈ Icc ρ1 ρ2 →
      ∀ T : ℝ, 0 < T → T ≤ Tstar α0 a (density N L) →
        configurationNonempty N L a ∧ c₁*(density N L*a^3)^(3/8 : ℝ) ≤ response N L a T
def EventualHolds (α0 c₀ c₁ : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ*a^3 ≤ c₀ →
    ∀ T : ℝ, 0 < T → T < Tstar α0 a ρ →
      ∀ (N : ℕ → ℕ) (L : ℕ → ℝ), Thermodynamic N L ρ →
        ∀ᶠ k in atTop, 0 < L k ∧ 0 < N k ∧ configurationNonempty (N k) (L k) a ∧
          c₁*(density (N k) (L k)*a^3)^(3/8 : ℝ) ≤ response (N k) (L k) a T
def MainHolds (α0 c₀ c₁ : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ*a^3 ≤ c₀ →
    ∀ T : ℝ, 0 < T → T < Tstar α0 a ρ →
      ∀ (N : ℕ → ℕ) (L : ℕ → ℝ), Thermodynamic N L ρ →
        SFLean.Skeleton.LiminfGe (fun k => response (N k) (L k) a T) (c₁*(ρ*a^3)^(3/8 : ℝ)) ∧
        c₁*(ρ*a^3)^(3/8 : ℝ) ≤ liminf (fun k => response (N k) (L k) a T) atTop
/-- F004: both N and L tend to infinity; all subsequential probability limits occur. -/
def LowerCovarianceHolds (α0 c₀ c₁ : ℝ) : Prop :=
  ∀ a ρ : ℝ, 0 < a → 0 < ρ → ρ*a^3 ≤ c₀ →
    ∀ T : ℝ, 0 < T → T < Tstar α0 a ρ →
      ∀ (N : ℕ → ℕ) (L : ℕ → ℝ), Thermodynamic N L ρ →
        ∀ (φ : ℕ → ℕ) (ν : Measure R3), StrictMono φ → IsProbabilityMeasure ν →
          SFLean.Full.Winding.weaklyConverges
            (fun k => normalizedLaw (N (φ k)) (L (φ k)) a T ρ) ν →
            ∀ u : R3, MemLp (fun x : R3 => inner ℝ u x) 2 ν ∧
              2*c₁*(ρ*a^3)^(3/8 : ℝ)*‖u‖^2 ≤
                ProbabilityTheory.variance (fun x : R3 => inner ℝ u x) ν
/-- Theorem 1.1, torus Remark 1.7, and the lower part of Corollary 1.4. -/
def HeadlineStatement (sc : SFLean.Skeleton.Spatial) : Prop :=
  TorusSupplyStatement sc → ∃ c₀ > 0, ∃ c₁ > 0,
    2*c₀ < sc.α0^3 ∧ UniformHolds sc.α0 c₀ c₁ ∧ EventualHolds sc.α0 c₀ c₁ ∧
    MainHolds sc.α0 c₀ c₁ ∧ LowerCovarianceHolds sc.α0 c₀ c₁

def PollockCeperleyStatement : Prop :=
  ∀ (N : ℕ) (L a T : ℝ), 0 < N → 0 < L → 0 < a → 0 < T → configurationNonempty N L a →
    ∀ (hL : 0 < L) (hT : 0 < T),
      ContDiff ℝ 2 (physicalFreeEnergy N L a T) ∧
      MemLp (fun s => winding N ⟨L,hL⟩ s 0) 2 (bose N ⟨L,hL⟩ a ⟨T⁻¹,inv_pos.mpr hT⟩) ∧
      response N L a T = T*L^2/(2*N)*
        variance (bose N ⟨L,hL⟩ a ⟨T⁻¹,inv_pos.mpr hT⟩) (fun s => winding N ⟨L,hL⟩ s 0) ∧
      0 ≤ response N L a T ∧ response N L a T ≤ 1
def ScaledNonemptyStatement : Prop :=
  ∀ p, standing p → configurationNonempty p.N p.K.val (r p)
def ConfigurationDilationStatement : Prop :=
  ∀ (N : ℕ) (L a s : ℝ), 0 < N → 0 < L → 0 < a → 0 < s →
    (configurationNonempty N L a ↔ configurationNonempty N (L/s) (a/s))
def FreeEnergyDilationStatement : Prop :=
  ∀ (N : ℕ) (L a s T : ℝ), 0 < N → 0 < L → 0 < a → 0 < s → 0 < T →
    configurationNonempty N L a → ∀ θ,
      physicalFreeEnergy N L a T θ = s⁻¹^2*physicalFreeEnergy N (L/s) (a/s) (s^2*T) θ
def CurvatureDilationStatement : Prop :=
  PollockCeperleyStatement → ConfigurationDilationStatement → FreeEnergyDilationStatement →
  ∀ (N : ℕ) (L a s T : ℝ), 0 < N → 0 < L → 0 < a → 0 < s → 0 < T →
    configurationNonempty N L a → response N L a T = response N (L/s) (a/s) (s^2*T)
def DilationStatement : Prop :=
  ∀ (N : ℕ) (L a s T : ℝ), 0 < N → 0 < L → 0 < a → 0 < s → 0 < T →
    (configurationNonempty N L a ↔ configurationNonempty N (L/s) (a/s)) ∧
    (configurationNonempty N L a → response N L a T = response N (L/s) (a/s) (s^2*T))
def ScaledConclusion (c : Choices) (p : SlabParams) : Prop :=
  let n := ⌊p.β.val/(2*p.t.val)⌋₊
  MemLp (fun s => winding p.N (side p) s 0) 2 (bose p.N (side p) (r p) p.β) ∧
  n*p.K.val*D p^(1/4 : ℝ)/(4*Csharp c.toGroupChoice) ≤
    variance (bose p.N (side p) (r p) p.β) (fun s => winding p.N (side p) s 0) ∧
  p.β.val⁻¹*n/(8*Csharp c.toGroupChoice*D p^(3/4 : ℝ)) ≤ response p.N p.K.val (r p) p.β.val⁻¹ ∧
  1/(16*Csharp c.toGroupChoice*(2*p.t.val)*D p^(3/4 : ℝ)) ≤
    p.β.val⁻¹*n/(8*Csharp c.toGroupChoice*D p^(3/4 : ℝ))
def ScaledTheoremStatement : Prop :=
  ∀ c, Prepared c → ∀ p, ScaledInput c p → ScaledConclusion c p

theorem assemble_dilation (hpc : PollockCeperleyStatement) (hc : ConfigurationDilationStatement)
    (hf : FreeEnergyDilationStatement) (hderiv : CurvatureDilationStatement) : DilationStatement := by
  intro N L a s T hN hL ha hs hT
  exact ⟨hc N L a s hN hL ha hs,hderiv hpc hc hf N L a s T hN hL ha hs hT⟩

end SFLean.Full.Torus
