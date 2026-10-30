module

public import SFLean.Statements.SkeletonB.FiberNodes

@[expose] public section

/-! # Theorem 7.14 (`thm:surgery`): new global obligations
All integration nodes use the unconditional matching law. A fiberwise estimate
of order 1/K is neither assumed nor asserted. Printed nodes retain the sign gap.
-/
noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace SFLean.SkeletonB

/-- Theorem 7.14 (`thm:surgery`), Step 1: measurable global realization and completion.
New obligation; L3 kernel_realization_final constructs kernels at fixed E only.
L2 completion_mixture_final handles the last equality once joint finiteness is known. -/
def JointConstructionStatement (S : SurgeryModel) : Prop :=
  S.MatchingLaws → GoodSetLaws S → S.ConstructionLaws →
  (∀ (B : Finset S.Cell) (γ : Option (Surgery.Route S.geom)),
    MeasurableSet {Γ | S.router.route B Γ = γ}) →
  IsProbabilityMeasure S.skelLaw →
    ProbabilityTheory.IsMarkovKernel S.Q ∧
    (∀ a ∈ Finset.Icc 1 S.m,
      ProbabilityTheory.IsMarkovKernel (S.QFamily a) ∧
      ProbabilityTheory.IsMarkovKernel (S.QGroup a) ∧
      Measurable (Function.uncurry (S.likelihood a)) ∧
      Measurable (S.groupDensity a) ∧
      Variance.mixture S.skelLaw (S.QFamily a) = S.QGroup a ∧
      (∀ᵐ E ∂S.ν, ∀ Γ,
        (S.cond E).bind ((S.QFamily a).sectR Γ) =
          (S.cond E).withDensity (S.likelihood a Γ))) ∧
    Measurable S.density
/-- Theorem 7.14 (`thm:surgery`), Step 1 integration: skeleton mixture on each fiber.
New application node using L2 lem_var_mixture_final and L3 density_l2_final.
The double second moment is required here as a conclusion, not an assumption. -/
def Step1IntegrationStatement (S : SurgeryModel) : Prop :=
  S.MatchingLaws → S.AnalyticLaws → GoodSetLaws S → S.ConstructionLaws →
  (∀ (B : Finset S.Cell) (γ : Option (Surgery.Route S.geom)),
    MeasurableSet {Γ | S.router.route B Γ = γ}) →
  IsProbabilityMeasure S.skelLaw → Surgery.ComparisonParameters S.cmp →
  ∀ a ∈ Finset.Icc 1 S.m, ∀ᵐ E ∂S.ν,
    (∫⁻ Γ, ∫⁻ x, S.likelihood a Γ x ^ 2 ∂S.cond E ∂S.skelLaw) < ∞ ∧
    Variance.MixtureUnsignedHolds (S.cond E) S.skelLaw (S.QFamily a) (S.likelihood a) ∧
    Variance.MixtureSignedHolds (S.cond E) S.skelLaw (S.QFamily a) (S.likelihood a)
/-- Theorem 7.14 (`thm:surgery`), Step 6: integrated same-group fiber estimate.
New L2/L3 application node. This retains the printed sign branch and is unresolved there. -/
def Step6IntegrationHolds (S : SurgeryModel) (_r : RouteConstants) (_K : ℕ)
    (_p _px _lam εmax crec : ℝ) : Prop :=
    ∀ a ∈ Finset.Icc 1 S.m, ∀ᵐ E ∂S.ν,
      Variance.chiSq ((S.cond E).bind (S.QGroup a)) (S.cond E) ≤
        ENNReal.ofReal (Surgery.sameGroupFactor εmax crec) *
        ∫⁻ x, ∫⁻ Γ, ∫⁻ Γ', ENNReal.ofReal (Real.exp
          (2*εmax*Surgery.encounter S.geom S.cmp.R
            (S.router.skelCells Γ) (S.router.skelCells Γ') +
           2*crec*Surgery.Astar S.router S.cmp.Rc (S.vulnerable a x) Γ Γ')-1)
          ∂S.skelLaw ∂S.skelLaw ∂S.cond E
/-- Theorem 7.14 (`thm:surgery`): Step6Integration node with the printed sign branch. -/
def Step6IntegrationStatement (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, SurgeryInput S r K p px lam εmax crec →
    Step6IntegrationHolds S r K p px lam εmax crec
/-- Theorem 7.14 (`thm:surgery`): Step6Integration node V2, with C_ch ≥ 0 explicit. -/
def Step6IntegrationStatementV2 (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
    Step6IntegrationHolds S r K p px lam εmax crec

/-- Theorem 7.14 (`thm:surgery`), Step 7: gluing and unconditional one-group estimate.
New obligation using Step 6, H4, H5(d), L2 gluing and the density formula.
The finiteness statements justify every real conversion in the group expansion. -/
def Step7Holds (S : SurgeryModel) (r : RouteConstants) (K : ℕ)
    (_p _px _lam εmax crec : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 S.m,
    S.μ.bind (S.QGroup a) = S.μ.withDensity (S.groupDensity a) ∧
    S.μ.bind (S.QGroup a) ≪ S.μ ∧
    MemLp (fun x => (S.groupDensity a x).toReal) 2 S.μ ∧
    (∀ᵐ x ∂S.μ, S.groupDensity a x ≠ ⊤) ∧
    Integrable (fun x => (S.groupDensity a x).toReal) S.μ ∧
    (∫ x, (S.groupDensity a x).toReal ∂S.μ) = 1 ∧
    Variance.chiSq (S.μ.bind (S.QGroup a)) S.μ =
      ∫⁻ E, Variance.chiSq ((S.cond E).bind (S.QGroup a)) (S.cond E) ∂S.ν ∧
    Variance.chiSq (S.μ.bind (S.QGroup a)) S.μ ≤ ENNReal.ofReal (Cstar r εmax crec/K)
/-- Theorem 7.14 (`thm:surgery`): Step7 node with the printed sign branch. -/
def Step7Statement (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, SurgeryInput S r K p px lam εmax crec →
    Step7Holds S r K p px lam εmax crec
/-- Theorem 7.14 (`thm:surgery`): Step7 node V2, with C_ch ≥ 0 explicit. -/
def Step7StatementV2 (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
    Step7Holds S r K p px lam εmax crec

/-- Theorem 7.14 (`thm:surgery`), Step 8: cross-group product on global states. -/
def CrossProduct (S : SurgeryModel) (a b : ℕ) (x : S.X) : ℝ :=
  ((S.groupDensity a x).toReal-1)*((S.groupDensity b x).toReal-1)
/-- Theorem 7.14 (`thm:surgery`), Step 8: signed product before any positive bound. -/
def FiberCrossProduct (S : SurgeryModel) (a b : ℕ) (ΓΓ' : S.Skel × S.Skel)
    (x : S.X) : ℝ :=
  ((S.likelihood a ΓΓ'.1 x).toReal-1)*((S.likelihood b ΓΓ'.2 x).toReal-1)
/-- Theorem 7.14 (`thm:surgery`), Step 8 Fubini: global signed independent-copy identity.
New obligation. The pointwise L² constants of L3 can vary with E; Step 7 gives the
integrable global majorant (L_a+1)(L_b+1), rather than a uniform fiber bound. -/
def CrossFubiniHolds (S : SurgeryModel) (_r : RouteConstants) (_K : ℕ)
    (_p _px _lam _εmax _crec : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 S.m, ∀ b ∈ Finset.Icc 1 S.m, a ≠ b →
    Integrable (CrossProduct S a b) S.μ ∧
    Integrable (fun z : S.Exp × (S.Skel × S.Skel) =>
      ∫ x, |FiberCrossProduct S a b z.2 x| ∂S.cond z.1)
      (S.ν.prod (S.skelLaw.prod S.skelLaw)) ∧
    (∀ᵐ z ∂(S.ν.prod (S.skelLaw.prod S.skelLaw)),
      Integrable (FiberCrossProduct S a b z.2) (S.cond z.1)) ∧
    (∫ x, CrossProduct S a b x ∂S.μ) =
      ∫ z, ∫ x, FiberCrossProduct S a b z.2 x ∂S.cond z.1
        ∂(S.ν.prod (S.skelLaw.prod S.skelLaw))
/-- Theorem 7.14 (`thm:surgery`): CrossFubini node with the printed sign branch. -/
def CrossFubiniStatement (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, SurgeryInput S r K p px lam εmax crec →
    CrossFubiniHolds S r K p px lam εmax crec
/-- Theorem 7.14 (`thm:surgery`): CrossFubini node V2, with C_ch ≥ 0 explicit. -/
def CrossFubiniStatementV2 (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
    CrossFubiniHolds S r K p px lam εmax crec

/-- Theorem 7.14 (`thm:surgery`), Step 8: unconditional off-diagonal estimate.
New obligation using L3 fiber_cross_group_final and exponential_interpolation_final,
H4+ for the vulnerable union, and H5(d) for its bad-set subset. -/
def CrossIntegrationHolds (S : SurgeryModel) (r : RouteConstants) (K : ℕ)
    (_p _px _lam _εmax _crec : ℝ) : Prop :=
    ∀ a ∈ Finset.Icc 1 S.m, ∀ b ∈ Finset.Icc 1 S.m, a ≠ b →
      Integrable (CrossProduct S a b) S.μ ∧
      (∫ x, CrossProduct S a b x ∂S.μ) ≤ Ccross r*(S.cmp.ηloc : ℝ)/K
/-- Theorem 7.14 (`thm:surgery`): CrossIntegration node with the printed sign branch. -/
def CrossIntegrationStatement (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, SurgeryInput S r K p px lam εmax crec →
    CrossIntegrationHolds S r K p px lam εmax crec
/-- Theorem 7.14 (`thm:surgery`): CrossIntegration node V2, with C_ch ≥ 0 explicit. -/
def CrossIntegrationStatementV2 (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
    CrossIntegrationHolds S r K p px lam εmax crec

/-- Theorem 7.14 (`thm:surgery`), Step 8: group average and exact diagonal expansion.
New finite-sum application node using L2 density_formula_final. -/
def Step8Holds (S : SurgeryModel) (_r : RouteConstants) (_K : ℕ)
    (_p _px _lam _εmax _crec : ℝ) : Prop :=
    S.μ.bind S.Q = S.μ.withDensity S.density ∧
    MemLp (fun x => (S.density x).toReal) 2 S.μ ∧
    Variance.chiSq (S.μ.bind S.Q) S.μ < ∞ ∧
    (∀ a ∈ Finset.Icc 1 S.m, ∀ b ∈ Finset.Icc 1 S.m,
      Integrable (CrossProduct S a b) S.μ) ∧
    (Variance.chiSq (S.μ.bind S.Q) S.μ).toReal =
      (S.m : ℝ)⁻¹ ^ 2 * ∑ a ∈ Finset.Icc 1 S.m, ∑ b ∈ Finset.Icc 1 S.m,
        ∫ x, CrossProduct S a b x ∂S.μ
/-- Theorem 7.14 (`thm:surgery`): Step8 node with the printed sign branch. -/
def Step8Statement (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, SurgeryInput S r K p px lam εmax crec →
    Step8Holds S r K p px lam εmax crec
/-- Theorem 7.14 (`thm:surgery`): Step8 node V2, with C_ch ≥ 0 explicit. -/
def Step8StatementV2 (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
    Step8Holds S r K p px lam εmax crec

/-- Theorem 7.14(2) (`thm:surgery`): new H4/H5(b) acceptance integration node.
L3 outgoing_mass_final supplies the fixed-fiber outgoing-mass identity. -/
def Part2Statement (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, SurgeryInput S r K p px lam εmax crec →
    SurgeryPart2Holds S r p
/-- Theorem 7.14(3) (`thm:surgery`): new global preservation and L2 gluing application. -/
def Part3Statement (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, SurgeryInput S r K p px lam εmax crec →
    SurgeryPart3Holds S
/-- Theorem 7.14 (`thm:surgery`): numerical final diagonal/off-diagonal count.
New arithmetic obligation, independent of all exposed-data constructions. -/
def GroupCountingStatement : Prop :=
  ∀ (m K : ℕ) (A B : ℝ) (t : ℕ → ℕ → ℝ), 1 ≤ m → 0 < K →
    (∀ a ∈ Finset.Icc 1 m, t a a ≤ A/K) →
    (∀ a ∈ Finset.Icc 1 m, ∀ b ∈ Finset.Icc 1 m, a ≠ b → t a b ≤ B/K) →
    (m : ℝ)⁻¹ ^ 2 * ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m, t a b ≤
      A/((m : ℝ)*K)+(1-1/(m : ℝ))*B/K
/-- Theorem 7.14 (`thm:surgery`): positivity needed for V2 divisions and H5(d).
New scalar obligation; the same assertions do not follow from the printed sign branch. -/
def CorrectedNumericsStatement (S : SurgeryModel) : Prop :=
  ∀ r K p px lam εmax crec, 0 ≤ r.Cch → SurgeryInput S r K p px lam εmax crec →
    0 < crec ∧ 0 < Surgery.epsilon0 εmax crec ∧
    0 < 1-Real.exp (-2*Surgery.epsilon0 εmax crec) ∧
    Surgery.thetaCross r.κ r.Cch ∈ Set.Ioc (0 : ℝ) 1 ∧
    0 ≤ Surgery.cCross r.κ r.Cch
end SFLean.SkeletonB
