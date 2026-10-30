module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-! Explicit constants in Chapters 1, 7, 9–11 and Appendix B, at edaf382.
The domains on which these formulas are used are recorded in the choice records.
-/

noncomputable section
open Real
namespace SFLean.Skeleton

/-- Equation (1.11) (`eq:intro-Tstar`): the scaled density. -/
def Drho (α0 a ρ : ℝ) : ℝ := α0 ^ (3 / 2 : ℝ) * (ρ * a ^ 3) ^ (-(1 / 2) : ℝ)
/-- Section 10.4 (`sec:stiff-physical`): the physical dilation scale. -/
def srho (α0 a ρ : ℝ) : ℝ := (α0 / (a * ρ)) ^ (1 / 2 : ℝ)
/-- Equation (1.11) (`eq:intro-Tstar`): temperature in energy units. -/
def Tstar (κT α0 a ρ : ℝ) : ℝ := κT * ρ * a / Real.log (Drho α0 a ρ)
/-- Equation (B.1) (`eq:temp-window`): the numerical temperature coefficient. -/
def kappaT : ℝ := 1 / 16
/-- Equation (B.1) (`eq:temp-window`): the scaled temperature coefficient. -/
def tau0 (α0 : ℝ) : ℝ := kappaT * α0
/-- Equation (B.5) (`eq:temp-constants`): the insertion coefficient. -/
def Cinc (Cins : ℝ) : ℝ := Cins + 5 / 4
/-- Equation (B.5) (`eq:temp-constants`): the color gap base. -/
def colorBase (Cins α0 : ℝ) : ℝ := max 2 (4 * (Cinc Cins * (2 * α0) + 1))
/-- Equation (B.2) (`eq:temp-inc-raw`): the positive part of the logarithm. -/
def logPlus (x : ℝ) : ℝ := max (Real.log x) 0
/-- Lemma 9.4 (`lem:slab-range`): the number of potentially interacting cells. -/
def Cint : ℝ := 247 ^ 3
/-- Corollary 9.12 (`cor:slab-system`): the elementary mass coefficient. -/
def gstar (t : ℝ) : ℝ := (4 * π * t) ^ (-(3 / 2 : ℝ)) * exp (-(100 / t))
/-- Lemma 9.8 (`lem:slab-mass`): the lower mass. -/
def zminus (t : ℝ) : ℝ := 0.98 * 0.9 ^ 2 * gstar t ^ 2
/-- Lemma 9.8 (`lem:slab-mass`): the upper mass. -/
def zplus (t : ℝ) : ℝ := (8 * π * t) ^ (-(3 / 2 : ℝ))
/-- Proposition 9.11 (`prop:slab-vulnerable`): the useful fraction. -/
def qu (ℓ H₁ : ℝ) : ℝ := 9 * ℓ / (20 * H₁)
/-- Proposition 9.11 (`prop:slab-vulnerable`): the retained accessibility threshold. -/
def mstar (q : ℝ) (M : ℕ) : ℕ := ⌊q * M / 4⌋₊
/-- Equation (7.17) (`eq:surgery-eps`): the group comparison coefficient. -/
def C1 (G lam : ℝ) : ℝ := 3 + 8 * G * lam ^ 2
/-- Section 10.3 Step 5 (`sec:stiff-parameters`): mass ratio with error at most one half. -/
def massRatio (t : ℝ) : ℝ := (2 * zplus t / zminus t) ^ 3
/-- Lemma 6.18 (`lem:routes-environment`): environment expansion coefficient. -/
def zeta (Rc : ℕ) (p c : ℝ) : ℝ :=
  exp 1 * (2 * Rc + 1) ^ 3 * sqrt ((2 * Rc + 1) ^ 6 * p * exp c) /
    (1 - sqrt ((2 * Rc + 1) ^ 6 * p * exp c))
/-- Equation (10.7) (`eq:stiff-groups`): the number of groups. -/
def mGroups (Ci M Ct D : ℝ) : ℕ := ⌊D ^ (1 / 4 : ℝ) / (2 * Ci * M * Ct)⌋₊
/-- Section 11.1 (`sec:ncri-setting`): cube side as a signed integer before positivity is used. -/
def Hside (Rin : ℝ) (K : ℕ) : ℤ := ⌊2 * Rin * K / Real.sqrt 3⌋ - 2
/-- Section 11.1 (`sec:ncri-setting`): positive cube side, used only after (K1). -/
def Hnat (Rin : ℝ) (K : ℕ) : ℕ := (Hside Rin K).toNat
/-- Section 11.1 (`sec:ncri-setting`): polygon scale. -/
def nH (H : ℕ) : ℕ := H / 64
/-- Equation (11.17) (`eq:ncri-slab-gain`): the area gain coefficient. -/
def cg : ℝ := 2⁻¹ ^ 14 * 10⁻¹ ^ 3
/-- Equation (11.9) (`eq:ncri-CB`): bridge area moment coefficient at duration delta. -/
def bridgeMoment (δ : ℝ) : ℝ :=
  (4 * π * δ) ^ (-(3 / 2 : ℝ)) * sqrt (δ ^ 2 / 3 + 1600 * δ / 6)
/-- Equation (11.9) (`eq:ncri-CB`): conditional area coefficient. -/
def CB (t : ℝ) : ℝ := 2 * bridgeMoment (2 * t) / zminus t
/-- Equation (11.13) (`eq:ncri-Cerr`): route error coefficient. -/
def Cerr (t : ℝ) : ℝ := 57 + 2 * CB t
/-- Equation (11.18) (`eq:ncri-cOmega`): container comparison coefficient. -/
def cOmega (Rin Cs δ : ℝ) : ℝ := cg ^ 2 * Rin ^ 5 / (2 * Cs * δ)
/-- Remark 1.10 (`rem:intro-units`): the kinetic coefficient in general units. -/
def kineticCoefficient (hbar mass : ℝ) : ℝ := hbar ^ 2 / (2 * mass)

end SFLean.Skeleton
