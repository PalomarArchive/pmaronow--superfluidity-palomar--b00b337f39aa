module

public import SFLean.Full.Operators.C2Assembly

@[expose] public section

/-! Actual selected spectral Gibbs states and the bounded physical inertia observable. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.Operators

section General
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

def IsSpectralGibbsState (D : Set (FormJet H ι)) (q : FormJet H ι → ℝ)
    (b : FormJet H ι → FormJet H ι → ℂ) (T : Temperature) : Prop :=
  (∃ u, IsMinmaxEigenfamily D q b u) ∧
  0 < partition scalar D q T ∧ partition scalar D q T ≠ ⊤ ∧
  (∀ f : H, 0 ≤ (inner ℂ f (gibbsDensity D q b T f)).re) ∧
  (∀ (I : Type) (e : HilbertBasis I ℂ (physicalSpace D)),
    HasSum (fun i => (inner ℂ (e i : H) (gibbsDensity D q b T (e i : H))).re) 1) ∧
  ∀ B : H →L[ℂ] H,
    Summable (fun k => (spectralWeight D q T k : ℂ) *
      inner ℂ (scalar (spectralJets D q b k)) (B (scalar (spectralJets D q b k)))) ∧
    ‖gibbsOperatorExpectation D q b T B‖ ≤ ‖B‖

def GibbsStateAssemblyStatement : Prop :=
  ∀ (D : Set (FormJet H ι)) q b T, (∃ u, IsMinmaxEigenfamily D q b u) →
    0 < partition scalar D q T → partition scalar D q T ≠ ⊤ → IsSpectralGibbsState D q b T

omit [CompleteSpace H] in
theorem gibbsStateAssembly (hdensity : GibbsDensityStateStatement (H := H) (ι := ι))
    (hbasis : GibbsBasisIndependenceStatement (H := H) (ι := ι))
    (hbounded : GibbsOperatorSummabilityStatement (H := H) (ι := ι)) :
    GibbsStateAssemblyStatement (H := H) (ι := ι) := by
  intro D q b T hu hpos hfinite
  exact ⟨hu, hpos, hfinite, (hdensity D q b T hu hpos hfinite).1,
    hbasis D q b T hu hpos hfinite, hbounded D q b T hu hpos hfinite⟩
end General

def TorusGibbsStatement : Prop :=
  ∀ N, 0 < N → ∀ L a T, 0 < a → (torusAllowed N L a).Nonempty → ∀ ϑ,
    IsSpectralGibbsState (torusFormDomain N L a) (twisted ϑ) (twistedPair ϑ) T

def ContainerGibbsStatement : Prop :=
  ∀ N, 0 < N → ∀ U a T, IsOpen U → Bornology.IsBounded U → 0 < a →
    (containerAllowed N U a).Nonempty → ∀ n center, ‖n‖ = 1 → ∀ ω,
      IsSpectralGibbsState (containerFormDomain N U a) (rotating n center ω)
        (rotatingPair n center ω) T

theorem torusGibbs (hspec : TorusMinmaxSpectrumStatement) (hheat : TorusHeatTraceStatement)
    (hstate : ∀ N L, GibbsStateAssemblyStatement (H := TorusL2 N L) (ι := Direction N)) :
    TorusGibbsStatement := by
  intro N hN L a T ha hne ϑ
  have hh := hheat N hN L a ha hne ϑ T.val⁻¹ (inv_pos.mpr T.property)
  exact hstate N L _ _ _ T (hspec N hN L a ha hne ϑ) hh.1 hh.2.1

theorem containerGibbs (hspec : ContainerMinmaxSpectrumStatement) (hheat : ContainerHeatTraceStatement)
    (hstate : ∀ N, GibbsStateAssemblyStatement (H := ContainerL2 N) (ι := Direction N)) :
    ContainerGibbsStatement := by
  intro N hN U a T hopen hb ha hne n center hn ω
  have hh := hheat N hN U a hopen hb ha hne n center hn ω T.val⁻¹ (inv_pos.mpr T.property)
  exact hstate N _ _ _ T (hspec N hN U a hopen hb ha hne n center hn ω) hh.1 hh.2.1

theorem containerRadiusGibbs
    (hspec : ContainerMinmaxSpectrumStatement) (hheat : ContainerHeatTraceStatement)
    (hmeas : RadiusObservableMeasurableStatement) (hbound : RadiusObservableBoundStatement)
    (haxis : RadiusAxisNullStatement) (hcarrier : ContainerCarrierDensityStatement)
    (hexpect : ∀ N, GibbsMultiplierExpectationStatement (X := Ambient N) (ι := Direction N))
    (hpositive : ∀ N, GibbsMultiplierStrictPositiveStatement (X := Ambient N) (ι := Direction N)) :
    ContainerRadiusGibbsStatement := by
  intro N hN U a T n center hopen hb ha hne hn
  have hu := hspec N hN U a hopen hb ha hne n center hn 0
  have hh := hheat N hN U a hopen hb ha hne n center hn 0 T.val⁻¹ (inv_pos.mpr T.property)
  have hq0 : (rotating n center 0 : ContainerJet N → ℝ) = kinetic := by
    funext u
    simp [rotating]
  have hp0 : (rotatingPair n center 0 : ContainerJet N → ContainerJet N → ℂ) = kineticPair := by
    funext v u
    simp [rotatingPair]
  rw [hq0, hp0] at hu
  change 0 < partition scalar (containerFormDomain N U a) (rotating n center 0) T ∧ _ at hh
  rw [hq0] at hh
  have hsupp : ∀ u ∈ containerFormDomain N U a,
      ∀ᵐ X ∂ambientLaw N, X ∉ containerAllowed N U a → scalar u X = 0 := by
    intro u huD
    have hmem : scalar u ∈ containerSpace N U a :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, huD, rfl⟩)
    have hphys : scalar u ∈ containerPhysical N U a := by
      change scalar u ∈ (containerSpace N U a : Set (ContainerL2 N)) at hmem
      rwa [hcarrier N U a hopen] at hmem
    exact hphys.1
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let S := max (R + ‖center‖) 0
  have hS : 0 ≤ S := le_max_right _ _
  have hUS : ∀ x ∈ U, ‖x - center‖ ≤ S := by
    intro x hx
    calc
      ‖x - center‖ ≤ ‖x‖ + ‖center‖ := norm_sub_le x center
      _ ≤ R + ‖center‖ := by linarith [hR x hx]
      _ ≤ S := le_max_left _ _
  have hp := hpositive N (ambientLaw N) (containerFormDomain N U a) kinetic kineticPair T
    (containerAllowed N U a) (radiusObservable N U a n center) ((N : ℝ) * S ^ 2)
    hu hh.1 hh.2.1 hsupp (hmeas N U a n center hopen)
    (hbound N U a n center S hS hn hUS) (haxis N hN U a n center hn)
  refine ⟨hp, ?_⟩
  intro R hR hU
  have hobs := hbound N U a n center R hR hn hU
  have he := hexpect N (ambientLaw N) (containerFormDomain N U a) kinetic kineticPair T
    (radiusObservable N U a n center) ((N : ℝ) * R ^ 2) hu hh.1 hh.2.1
    (hmeas N U a n center hopen) (fun x => by rw [abs_of_nonneg (hobs x).1]; exact (hobs x).2)
  exact (le_abs_self _).trans he.2

end SFLean.Full.Operators
