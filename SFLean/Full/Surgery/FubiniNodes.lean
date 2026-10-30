module

public import SFLean.Full.Surgery.IntegrationNodes

@[expose] public section

/-! Positive majorants precede every exchange of signed integrals. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.Surgery
open SFLean.SkeletonB

variable (S : SurgeryModel)

def fullLaw : Measure ((S.Exp × (S.Skel × S.Skel)) × S.X) :=
  (S.ν.prod (S.skelLaw.prod S.skelLaw)) ⊗ₘ S.cond.comap Prod.fst measurable_fst

def positiveProduct (a b : ℕ) (z : (S.Exp × (S.Skel × S.Skel)) × S.X) : ℝ≥0∞ :=
  (S.likelihood a z.1.2.1 z.2 + 1) * (S.likelihood b z.1.2.2 z.2 + 1)

def fullCentered (a b : ℕ) (z : (S.Exp × (S.Skel × S.Skel)) × S.X) : ℝ :=
  FiberCrossProduct S a b z.1.2 z.2

/-- Positive Tonelli and disintegration give the exact averaged majorant. -/
def PositiveTonelliStatement : Prop :=
  S.MatchingLaws → IsProbabilityMeasure S.skelLaw →
  ∀ a b, Measurable (Function.uncurry (S.likelihood a)) →
  Measurable (Function.uncurry (S.likelihood b)) →
    (∫⁻ z, positiveProduct S a b z ∂fullLaw S) =
      ∫⁻ x, (S.groupDensity a x + 1) * (S.groupDensity b x + 1) ∂S.μ

/-- L² of the averaged densities, together with their finiteness, suffices. -/
def L2MajorantStatement : Prop :=
  S.MatchingLaws → ∀ a b, Measurable (S.groupDensity a) →
  Measurable (S.groupDensity b) →
  (∀ᵐ x ∂S.μ, S.groupDensity a x ≠ ⊤) →
  (∀ᵐ x ∂S.μ, S.groupDensity b x ≠ ⊤) →
  MemLp (fun x => (S.groupDensity a x).toReal) 2 S.μ →
  MemLp (fun x => (S.groupDensity b x).toReal) 2 S.μ →
    (∫⁻ x, (S.groupDensity a x + 1) * (S.groupDensity b x + 1) ∂S.μ) < ∞

/-- Pointwise domination and the positive majorant give absolute integrability. -/
def CenteredAbsoluteStatement : Prop :=
  S.MatchingLaws → IsProbabilityMeasure S.skelLaw →
  ∀ a b, Measurable (Function.uncurry (S.likelihood a)) →
  Measurable (Function.uncurry (S.likelihood b)) →
  (∫⁻ z, positiveProduct S a b z ∂fullLaw S) < ∞ →
    Integrable (fullCentered S a b) (fullLaw S)

/-- Real centered averages are introduced only after ENNReal finiteness. -/
def CenteredAverageStatement : Prop :=
  S.MatchingLaws → IsProbabilityMeasure S.skelLaw →
  ∀ a, Measurable (Function.uncurry (S.likelihood a)) →
  (∀ᵐ x ∂S.μ, S.groupDensity a x ≠ ⊤) →
    ∀ᵐ x ∂S.μ, Integrable (fun Γ => (S.likelihood a Γ x).toReal - 1) S.skelLaw ∧
      (∫ Γ, (S.likelihood a Γ x).toReal - 1 ∂S.skelLaw) =
        (S.groupDensity a x).toReal - 1

/-- Integrable sections and the absolute bound in the exposed/skeleton order. -/
def AbsoluteSectionsStatement : Prop :=
  S.MatchingLaws → IsProbabilityMeasure S.skelLaw → ∀ a b,
  Integrable (fullCentered S a b) (fullLaw S) →
    Integrable (fun z : S.Exp × (S.Skel × S.Skel) =>
      ∫ x, |FiberCrossProduct S a b z.2 x| ∂S.cond z.1)
      (S.ν.prod (S.skelLaw.prod S.skelLaw)) ∧
    (∀ᵐ z ∂(S.ν.prod (S.skelLaw.prod S.skelLaw)),
      Integrable (FiberCrossProduct S a b z.2) (S.cond z.1)) ∧
    (∫ z, fullCentered S a b z ∂fullLaw S) =
      ∫ z, ∫ x, FiberCrossProduct S a b z.2 x ∂S.cond z.1
        ∂(S.ν.prod (S.skelLaw.prod S.skelLaw))

/-- Signed averaging uses two independent skeletons and the established absolute bound. -/
def SignedAverageStatement : Prop :=
  S.MatchingLaws → IsProbabilityMeasure S.skelLaw → CenteredAverageStatement S →
  ∀ a b, Measurable (Function.uncurry (S.likelihood a)) →
  Measurable (Function.uncurry (S.likelihood b)) →
  (∀ᵐ x ∂S.μ, S.groupDensity a x ≠ ⊤) →
  (∀ᵐ x ∂S.μ, S.groupDensity b x ≠ ⊤) →
  Integrable (fullCentered S a b) (fullLaw S) →
    Integrable (CrossProduct S a b) S.μ ∧
      (∫ x, CrossProduct S a b x ∂S.μ) =
        ∫ z, fullCentered S a b z ∂fullLaw S

theorem assemble_crossFubini
    (hton : PositiveTonelliStatement S) (hL2 : L2MajorantStatement S)
    (habs : CenteredAbsoluteStatement S) (havg : CenteredAverageStatement S)
    (hsect : AbsoluteSectionsStatement S) (hsigned : SignedAverageStatement S)
    (hjoint : JointConstructionStatement S) (hseven : Step7StatementV2 S) :
    CrossFubiniStatementV2 S := by
  intro r K p px lam εmax crec hch hinput a ha b hb hab
  rcases hinput with ⟨hm,han,h4,h4p,h5,hgood,hcon,hn⟩
  rcases h5 with ⟨hG,hC,henv,hprob,hk,hp0,hpenv,hR,hRc,hRoute,hList,
    hbad,hvuln,h5a,h5c,h5d⟩
  have hi : SurgeryInput S r K p px lam εmax crec :=
    ⟨hm,han,h4,h4p,⟨hG,hC,henv,hprob,hk,hp0,hpenv,hR,hRc,hRoute,hList,
      hbad,hvuln,h5a,h5c,h5d⟩,hgood,hcon,hn⟩
  obtain ⟨hQ,hgroups,hden⟩ := hjoint hm hgood hcon hRoute hprob
  have hma := (hgroups a ha).2.2.1
  have hmb := (hgroups b hb).2.2.1
  have hda := (hgroups a ha).2.2.2.1
  have hdb := (hgroups b hb).2.2.2.1
  have h7a := hseven r K p px lam εmax crec hch hi a ha
  have h7b := hseven r K p px lam εmax crec hch hi b hb
  have hfinite := hL2 hm a b hda hdb h7a.2.2.2.1 h7b.2.2.2.1
    h7a.2.2.1 h7b.2.2.1
  have hf : (∫⁻ z, positiveProduct S a b z ∂fullLaw S) < ∞ := by
    rw [hton hm hprob a b hma hmb]
    exact hfinite
  have habs' := habs hm hprob a b hma hmb hf
  obtain ⟨hsecabs,hsec,hint⟩ := hsect hm hprob a b habs'
  obtain ⟨hcross,heq⟩ := hsigned hm hprob havg a b hma hmb
    h7a.2.2.2.1 h7b.2.2.2.1 habs'
  exact ⟨hcross,hsecabs,hsec,heq.trans hint⟩

end SFLean.Full.Surgery
