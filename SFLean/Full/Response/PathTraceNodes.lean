module

public import SFLean.Full.Response.TraceNodes
public import SFLean.Full.Operators.PathInterfaces
public import SFLean.Full.Winding.KernelNodes

@[expose] public section

/-! Concrete adapters and the untwisted Hilbert–Schmidt overlap argument. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Response
open SFLean.Full.Operators SFLean.Full.Defs

abbrev PathCarrier := Σ N : ℕ, Σ L : Length, Paths.Sample N L

def physicalRawLaw : TorusPathLaw PathCarrier := fun N L a T =>
  (Paths.rawBose N L a (inverseTemperature T)).map (fun s => ⟨N, L, s⟩)

def physicalBoseKernel : TorusBoseKernel := fun N L a t X Y =>
  if ht : 0 < t then ((Paths.symmetrizedKernel N L a ⟨t, ht⟩ X Y).toReal : ℂ) else 0

def NamedTorusLawAgreementStatement : Prop :=
  ∀ N L, torusLaw N L = Paths.torusLebesgue N L

def HalfKernelL2 (N : ℕ) (L : Length) (a : ℝ) (β : Paths.Duration) : Prop :=
  (∀ᵐ z ∂((torusLaw N L).prod (torusLaw N L)),
    Winding.halfKernel N L a β z.1 z.2 ≠ ⊤) ∧
  MemLp (fun z => ((Winding.halfKernel N L a β z.1 z.2).toReal : ℂ)) 2
    ((torusLaw N L).prod (torusLaw N L))

def HalfKernelL2Statement : Prop :=
  NamedTorusLawAgreementStatement →
  Winding.ThmIdSubgaussianStatement →
  (∀ N L a β, Winding.Std N L a → Winding.OverlapFactorization N L a β) →
  ∀ N, 0 < N → ∀ L a β, 0 < a → (torusAllowed N L a).Nonempty → HalfKernelL2 N L a β

def kernelRankOne {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (β : Paths.Duration) (i : Σ k, Fin (B.size k)) (z : Configuration N L × Configuration N L) : ℂ :=
  (Real.exp (-β.val * B.energy i.1 / 2) : ℂ) *
    scalar (B.vector i.1 i.2) z.1 * star (scalar (B.vector i.1 i.2) z.2)

def HalfKernelExpansion {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (β : Paths.Duration) : Prop :=
  ∃ K : Lp ℂ 2 ((torusLaw N L).prod (torusLaw N L)),
  ∃ terms : (Σ k, Fin (B.size k)) → Lp ℂ 2 ((torusLaw N L).prod (torusLaw N L)),
    ((fun z => K z) =ᵐ[(torusLaw N L).prod (torusLaw N L)]
      (fun z => ((Winding.halfKernel N L a β z.1 z.2).toReal : ℂ))) ∧
    (∀ i, (fun z => terms i z) =ᵐ[(torusLaw N L).prod (torusLaw N L)] kernelRankOne B β i) ∧
    HasSum terms K

def HeatKernelExpansionStatement : Prop :=
  TorusBoseTraceIdentityStatement physicalRawLaw physicalBoseKernel →
  TorusMinmaxSpectrumStatement → TorusHeatTraceStatement →
  (∀ N L, HeatBasisIndependenceStatement (H := TorusL2 N L) (ι := Direction N)) →
  ∀ N, 0 < N → ∀ L a β, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ (B : EnergyBlocks N L a), SpectralBlocks B → HalfKernelL2 N L a β →
      HalfKernelExpansion B β

def FlatOverlapTrace {N : ℕ} {L : Length} {a : ℝ}
    (U : R3 → TorusL2 N L ≃ₗᵢ[ℂ] TorusL2 N L) (B : EnergyBlocks N L a)
    (β : Paths.Duration) : Prop :=
  ∀ v, Paths.overlap N L a β v ≠ ⊤ ∧
    HasSum (fun i : Σ k, Fin (B.size k) =>
      (Real.exp (-β.val * B.energy i.1) : ℂ) *
        inner ℂ (scalar (B.vector i.1 i.2)) (U (-v) (scalar (B.vector i.1 i.2))))
      ((Paths.overlap N L a β v).toReal : ℂ)

def KernelExpansionPairingStatement : Prop :=
  NamedTorusLawAgreementStatement →
  (∀ N L a β, Winding.Std N L a → Winding.OverlapFactorization N L a β) →
  ∀ N, 0 < N → ∀ L a β, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ U (B : EnergyBlocks N L a), IsTranslation U → SpectralBlocks B →
      HalfKernelL2 N L a β → HalfKernelExpansion B β → FlatOverlapTrace U B β

def OverlapTrace {N : ℕ} {L : Length} {a : ℝ} (B : EnergyBlocks N L a)
    (β : Paths.Duration) : Prop :=
  ∀ v, Paths.overlap N L a β v ≠ ⊤ ∧ Summable (overlapTraceTerm B β v) ∧
    ((Paths.overlap N L a β v).toReal : ℂ) = ∑' k, overlapTraceTerm B β v k

def TranslationCharacterTraceStatement : Prop :=
  ∀ N L a U (B : EnergyBlocks N L a) β, SpectralBlocks B →
    TranslationBlocks U B → FlatOverlapTrace U B β → OverlapTrace B β

def OverlapTracePackageStatement : Prop :=
  ∀ N, 0 < N → ∀ L a β, 0 < a → (torusAllowed N L a).Nonempty →
    ∀ U (B : EnergyBlocks N L a), IsTranslation U → SpectralBlocks B →
      TranslationBlocks U B → OverlapTrace B β

theorem sigmaMkMeasurable {I : Type*} {X : I → Type*} [m : ∀ i, MeasurableSpace (X i)]
    (i : I) : Measurable (Sigma.mk i : X i → Sigma X) :=
  Measurable.of_le_map (iInf_le _ i)

theorem physicalMassIdentity
    (hFK : TorusBoseTraceIdentityStatement physicalRawLaw physicalBoseKernel)
    (N : ℕ) (hN : 0 < N) (L : Length) (a : ℝ) (T : Temperature)
    (ha : 0 < a) (hne : (torusAllowed N L a).Nonempty) :
    torusPartition N L a T 0 = Paths.partition N L a (inverseTemperature T) := by
  rw [hFK.2 N hN L a T ha hne]
  have hm : Measurable (fun s : Paths.Sample N L => (⟨N, L, s⟩ : PathCarrier)) :=
    (sigmaMkMeasurable N).comp (sigmaMkMeasurable L)
  simp only [physicalRawLaw, Paths.partition, Measure.map_apply
    hm MeasurableSet.univ,
    Set.preimage_univ]

theorem overlapTracePackage
    (hFK : TorusBoseTraceIdentityStatement physicalRawLaw physicalBoseKernel)
    (hspec : TorusMinmaxSpectrumStatement) (hheat : TorusHeatTraceStatement)
    (hbasis : ∀ N L, HeatBasisIndependenceStatement (H := TorusL2 N L) (ι := Direction N))
    (hlaw : NamedTorusLawAgreementStatement) (hwind : Winding.ThmIdSubgaussianStatement)
    (hhalf : ∀ N L a β, Winding.Std N L a → Winding.OverlapFactorization N L a β)
    (hL2 : HalfKernelL2Statement) (hexpand : HeatKernelExpansionStatement)
    (hpair : KernelExpansionPairingStatement) (hchar : TranslationCharacterTraceStatement) :
    OverlapTracePackageStatement := by
  intro N hN L a β ha hne U B hU hB hT
  have hk := hL2 hlaw hwind hhalf N hN L a β ha hne
  have he := hexpand hFK hspec hheat hbasis N hN L a β ha hne B hB hk
  exact hchar N L a U B β hB hT (hpair hlaw hhalf N hN L a β ha hne U B hU hB hk he)

end SFLean.Full.Response
