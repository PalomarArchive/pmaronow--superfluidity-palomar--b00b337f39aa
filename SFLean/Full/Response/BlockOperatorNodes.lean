module

public import SFLean.Full.Response.MomentumNodes

@[expose] public section

/-! The direct-sum argument is split again at the graph and resolvent criteria. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Response
open SFLean.Full.Operators

def TotalMomentumSymmetryStatement : Prop :=
  ∀ N L a (u v : TorusJet N L), u ∈ torusFormDomain N L a →
    v ∈ torusFormDomain N L a → ∀ b : Fin 3,
      inner ℂ (scalar v) (-Complex.I • ∑ j : Fin N, gradient u (j, b)) =
        inner ℂ (-Complex.I • ∑ j : Fin N, gradient v (j, b)) (scalar u)

def TwistedFormExpansionStatement : Prop :=
  TotalMomentumSymmetryStatement → ∀ N L a (B : EnergyBlocks N L a),
    SpectralBlocks B → MomentumDerivatives B → TwistedBlockAction B

section Relations
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def SymmetricRelation (G : Set (H × H)) : Prop :=
  ∀ f g, (f, g) ∈ G → ∀ h k, (h, k) ∈ G → inner ℂ g h = inner ℂ f k

def ResolventDense (G : Set (H × H)) : Prop :=
  (Dense {f | ∃ g h, (g, h) ∈ G ∧ f = h + Complex.I • g}) ∧
  Dense {f | ∃ g h, (g, h) ∈ G ∧ f = h - Complex.I • g}

def GraphClosureOperatorStatement : Prop :=
  ∀ G : Set (H × H), (∃ V : Submodule ℂ (H × H), (V : Set _) = G) →
    SymmetricRelation H G → Dense (Prod.fst '' G) →
      ∃ A : H →ₗ.[ℂ] H, (A.graph : Set (H × H)) = closure G

def ResolventSelfAdjointStatement : Prop :=
  ∀ A : H →ₗ.[ℂ] H, IsClosed (A.graph : Set (H × H)) →
    SymmetricRelation H (A.graph : Set (H × H)) → ResolventDense H (A.graph : Set (H × H)) →
      IsSelfAdjoint A

def SelfAdjointGraphMaximalityStatement : Prop :=
  ∀ A C : H →ₗ.[ℂ] H, IsSelfAdjoint A → IsSelfAdjoint C →
    (A.graph : Set (H × H)) ⊆ (C.graph : Set (H × H)) → (A.graph : Set (H × H)) = (C.graph : Set (H × H))
end Relations

def FiniteBlockGraphLawsStatement : Prop :=
  ∀ N L a (B : EnergyBlocks N L a), SpectralBlocks B → HermitianMomenta B → ∀ ϑ,
    (∃ V : Submodule ℂ (torusSpace N L a × torusSpace N L a),
      (V : Set _) = finiteBlockGraph B ϑ) ∧
    SymmetricRelation (torusSpace N L a) (finiteBlockGraph B ϑ) ∧
    Dense (Prod.fst '' finiteBlockGraph B ϑ)

def FiniteBlockResolventStatement : Prop :=
  ∀ N L a (B : EnergyBlocks N L a), SpectralBlocks B → HermitianMomenta B → ∀ ϑ,
    ResolventDense (torusSpace N L a) (finiteBlockGraph B ϑ)

def RelationClosureLawsStatement : Prop :=
  ∀ N L a (G : Set (torusSpace N L a × torusSpace N L a)),
    SymmetricRelation (torusSpace N L a) G → ResolventDense (torusSpace N L a) G →
      SymmetricRelation (torusSpace N L a) (closure G) ∧
      ResolventDense (torusSpace N L a) (closure G)

def BlockGraphContainmentStatement : Prop :=
  TorusOperatorStatement → ∀ N L a, 0 < a → ∀ (B : EnergyBlocks N L a),
    SpectralBlocks B → TwistedBlockAction B → ∀ ϑ,
      closure (finiteBlockGraph B ϑ) ⊆ weakGraph (torusFormDomain N L a) (twistedPair ϑ)

def BlockCorePackageStatement : Prop :=
  ∀ N L a, 0 < a → ∀ (B : EnergyBlocks N L a),
    SpectralBlocks B → HermitianMomenta B → MomentumDerivatives B →
      TwistedBlockAction B ∧ BlockOperatorCore B

theorem relationClosureLaws : RelationClosureLawsStatement := by
  intro N L a G hs hd
  have hstep (fg : torusSpace N L a × torusSpace N L a) (hfg : fg ∈ closure G)
      (hk : torusSpace N L a × torusSpace N L a) (hhk : hk ∈ G) :
      inner ℂ fg.2 hk.1 = inner ℂ fg.1 hk.2 := by
    have hc : IsClosed {x : torusSpace N L a × torusSpace N L a |
        inner ℂ x.2 hk.1 = inner ℂ x.1 hk.2} :=
      isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const)
    exact closure_minimal (fun x hx => hs x.1 x.2 hx hk.1 hk.2 hhk) hc hfg
  refine ⟨?_, ?_, ?_⟩
  · intro f g hfg h k hhk
    have hc : IsClosed {x : torusSpace N L a × torusSpace N L a |
        inner ℂ g x.1 = inner ℂ f x.2} :=
      isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd)
    exact closure_minimal (fun x hx => hstep (f, g) hfg x hx) hc hhk
  · refine Dense.mono ?_ hd.1
    rintro f ⟨g, h, hgh, heq⟩
    exact ⟨g, h, subset_closure hgh, heq⟩
  · refine Dense.mono ?_ hd.2
    rintro f ⟨g, h, hgh, heq⟩
    exact ⟨g, h, subset_closure hgh, heq⟩

theorem blockCorePackage (hop : TorusOperatorStatement)
    (hsym : TotalMomentumSymmetryStatement) (hexpand : TwistedFormExpansionStatement)
    (hlaws : FiniteBlockGraphLawsStatement) (hres : FiniteBlockResolventStatement)
    (hclosure : ∀ N L a, GraphClosureOperatorStatement (torusSpace N L a))
    (hsa : ∀ N L a, ResolventSelfAdjointStatement (torusSpace N L a))
    (hmax : ∀ N L a, SelfAdjointGraphMaximalityStatement (torusSpace N L a))
    (hrel : RelationClosureLawsStatement) (hcontain : BlockGraphContainmentStatement) :
    BlockCorePackageStatement := by
  intro N L a ha B hB hH hD
  have hA := hexpand hsym N L a B hB hD
  refine ⟨hA, ?_⟩
  intro ϑ
  obtain ⟨hlinear, hsymmetric, hdense⟩ := hlaws N L a B hB hH ϑ
  obtain ⟨A, hgraph⟩ := hclosure N L a _ hlinear hsymmetric hdense
  obtain ⟨hsym', hres'⟩ := hrel N L a _ hsymmetric (hres N L a B hB hH ϑ)
  have hself : IsSelfAdjoint A := hsa N L a A (hgraph.symm ▸ isClosed_closure)
    (hgraph.symm ▸ hsym') (hgraph.symm ▸ hres')
  obtain ⟨C, hC, hCg⟩ := (hop N L a ha ϑ).2.1
  have hsub : (A.graph : Set (torusSpace N L a × torusSpace N L a)) ⊆
      (C.graph : Set (torusSpace N L a × torusSpace N L a)) := by
    rw [hgraph, hCg]
    exact hcontain hop N L a ha B hB hA ϑ
  have heq := hmax N L a A C hself hC hsub
  rw [hgraph, hCg] at heq
  exact heq.symm

end SFLean.Full.Response
