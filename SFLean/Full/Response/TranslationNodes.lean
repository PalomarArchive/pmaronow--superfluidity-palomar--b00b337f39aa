module

public import SFLean.Full.Response.Vocabulary
public import SFLean.Full.Operators.FormAssembly

@[expose] public section

/-! The translation construction is split into measure, L², smooth, closure, and graph steps. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

def TorusTranslationLawStatement : Prop :=
  ∀ N L z, MeasurePreserving (Paths.translate N L z) (torusLaw N L) (torusLaw N L)

def TranslationPullbackStatement : Prop :=
  TorusTranslationLawStatement → ∀ N L,
    ∃ U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L,
      (∀ z f, (fun X => U z f X) =ᵐ[torusLaw N L]
        (fun X => f (Paths.translate N L (-z) X))) ∧
      (∀ f, U 0 f = f) ∧ ∀ z w f, U (z + w) f = U z (U w f)

def TranslationContinuityStatement : Prop :=
  ∀ N L (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L),
    (∀ z f, (fun X => U z f X) =ᵐ[torusLaw N L]
      (fun X => f (Paths.translate N L (-z) X))) →
    ∀ f, Continuous (fun z => U z f)

def SmoothJetTranslationStatement : Prop :=
  ∀ N L a (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L), IsTranslation U →
    ∀ z u, u ∈ torusSmoothJets N L a ↔ jetTranslate U z u ∈ torusSmoothJets N L a

def JetClosureTranslationStatement : Prop :=
  ∀ N L a (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L), IsTranslation U →
    (∀ z u, u ∈ torusSmoothJets N L a ↔ jetTranslate U z u ∈ torusSmoothJets N L a) →
      FormTranslationInvariant a U

def WeakGraphTranslationStatement : Prop :=
  TorusClosedFormsStatement →
  ∀ N L a (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L),
    IsTranslation U → FormTranslationInvariant a U → TranslationCommutes a U

def TranslationPackageStatement : Prop :=
  ∀ N L a, ∃ U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L,
    IsTranslation U ∧ FormTranslationInvariant a U ∧ TranslationCommutes a U

theorem translationPackage
    (hlaw : TorusTranslationLawStatement) (hpull : TranslationPullbackStatement)
    (hcont : TranslationContinuityStatement) (hsmooth : SmoothJetTranslationStatement)
    (hclosure : JetClosureTranslationStatement) (hgraph : WeakGraphTranslationStatement)
    (hclosed : TorusClosedFormsStatement) : TranslationPackageStatement := by
  intro N L a
  obtain ⟨U, hrep, hzero, hadd⟩ := hpull hlaw N L
  have hU : IsTranslation U := ⟨hrep, hzero, hadd, hcont N L U hrep⟩
  have hform := hclosure N L a U hU (hsmooth N L a U hU)
  exact ⟨U, hU, hform, hgraph hclosed N L a U hU hform⟩

theorem kineticPair_translate {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (z : R3) (v u : TorusJet N L) :
    kineticPair (jetTranslate U z v) (jetTranslate U z u) = kineticPair v u := by
  simp only [kineticPair, jetTranslate, gradient, makeJet, WithLp.ofLp_toLp]
  exact Finset.sum_congr rfl (fun p _ => (U z).inner_map_map _ _)

end SFLean.Full.Response
