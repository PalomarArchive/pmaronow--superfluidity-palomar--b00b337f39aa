module

public import SFLean.Full.Response.TranslationNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW011.Geometry

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.WRX032
open SFLean.Full.Operators SFLean.Full.Defs SFLean.Full.Response

theorem TorusTranslationLawStatement_holds :
    SFLean.Full.Response.TorusTranslationLawStatement := by
  intro N L z
  let : Fact (0 < L.val) := ⟨L.property⟩
  rw [SFLean.Full.Operators.Fix.Reuse.OPW011.torusLaw_eq]
  exact measurePreserving_pi _ _ (fun _ : Fin N =>
    measurePreserving_pi _ _ (fun c : Fin 3 =>
      measurePreserving_add_right
        (MeasureSpace.volume : Measure (AddCircle L.val)) (z c : AddCircle L.val)))

theorem translate_zero (N : ℕ) (L : Length) :
    Paths.translate N L 0 = id := by
  funext X i c
  simp [Paths.translate]

theorem translate_add (N : ℕ) (L : Length) (z w : R3) :
    Paths.translate N L (z + w) = Paths.translate N L w ∘ Paths.translate N L z := by
  funext X i c
  simp [Paths.translate, add_assoc]

def pullback (hlaw : TorusTranslationLawStatement) (N : ℕ) (L : Length) (z : R3) :
    TorusL2 N L →ₗᵢ[ℂ] TorusL2 N L :=
  Lp.compMeasurePreservingₗᵢ ℂ (Paths.translate N L (-z)) (hlaw N L (-z))

theorem pullback_zero (hlaw : TorusTranslationLawStatement) (N : ℕ) (L : Length)
    (f : TorusL2 N L) : pullback hlaw N L 0 f = f := by
  change Lp.compMeasurePreserving _ _ f = f
  simp [translate_zero]

theorem pullback_add (hlaw : TorusTranslationLawStatement) (N : ℕ) (L : Length)
    (z w : R3) (f : TorusL2 N L) :
    pullback hlaw N L (z + w) f = pullback hlaw N L z (pullback hlaw N L w f) := by
  change Lp.compMeasurePreserving _ _ f =
    Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f)
  rw [← Lp.compMeasurePreserving_comp_apply]
  congr 1
  simp only [neg_add, translate_add]

def translationUnitary (hlaw : TorusTranslationLawStatement) (N : ℕ) (L : Length) (z : R3) :
    TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L :=
  LinearIsometryEquiv.ofLinearIsometry (pullback hlaw N L z)
    (pullback hlaw N L (-z)).toLinearMap
    (by
      apply LinearMap.ext
      intro f
      change pullback hlaw N L z (pullback hlaw N L (-z) f) = f
      rw [← pullback_add, add_neg_cancel, pullback_zero])
    (by
      apply LinearMap.ext
      intro f
      change pullback hlaw N L (-z) (pullback hlaw N L z f) = f
      rw [← pullback_add, neg_add_cancel, pullback_zero])

theorem TranslationPullbackStatement_holds :
    SFLean.Full.Response.TranslationPullbackStatement := by
  intro hlaw N L
  refine ⟨translationUnitary hlaw N L, ?_, ?_, ?_⟩
  · intro z f
    exact Lp.coeFn_compMeasurePreserving f (hlaw N L (-z))
  · exact pullback_zero hlaw N L
  · exact pullback_add hlaw N L

theorem jetTranslate_continuous {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (z : R3) :
    Continuous (jetTranslate U z) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)
  cases p with
  | none => exact (U z).continuous.comp (PiLp.continuous_apply 2 _ none)
  | some p => exact (U z).continuous.comp (PiLp.continuous_apply 2 _ (some p))

theorem jetTranslate_add {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (hU : IsTranslation U)
    (z w : R3) (u : TorusJet N L) :
    jetTranslate U (z + w) u = jetTranslate U z (jetTranslate U w u) := by
  apply PiLp.ext
  intro p
  cases p <;> simp [jetTranslate, makeJet, scalar, SFLean.Full.Operators.gradient, hU.2.2.1]

theorem jetTranslate_zero {N : ℕ} {L : Length}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (hU : IsTranslation U)
    (u : TorusJet N L) : jetTranslate U 0 u = u := by
  apply PiLp.ext
  intro p
  cases p <;> simp [jetTranslate, makeJet, scalar, SFLean.Full.Operators.gradient, hU.2.1]

theorem JetClosureTranslationStatement_holds :
    SFLean.Full.Response.JetClosureTranslationStatement := by
  intro N L a U hU hs
  have hclosure (z : R3) : MapsTo (jetTranslate U z)
      (torusFormDomain N L a) (torusFormDomain N L a) :=
    (show MapsTo (jetTranslate U z) (torusSmoothJets N L a) (torusSmoothJets N L a)
      from fun u hu => (hs z u).mp hu).closure (jetTranslate_continuous U z)
  refine ⟨?_, ?_⟩
  · intro z u
    refine ⟨fun hu => hclosure z hu, fun hu => ?_⟩
    have hinv := hclosure (-z) hu
    simpa only [← jetTranslate_add U hU, neg_add_cancel, jetTranslate_zero U hU] using hinv
  · intro z v u _ _
    exact SFLean.Full.Response.kineticPair_translate U z v u

end SFLean.Full.W.WRX032
