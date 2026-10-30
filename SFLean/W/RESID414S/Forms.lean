module

public import SFLean.W.RESID414S.Coordinates
public import SFLean.W.RESID414S.Spectral
public import SFLean.W.RESID322.Fields
public import SFLean.W.RESID319.Heat

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID414S
open SFLean.Full.Contrib
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Sandwich

variable (a : AMM.Application) (ha : a.Valid)
  (D : Fix2.SAND.SectorData (d := 3) a.pathJob.geometry)

def quotientData
    (grad : ∀ σ, SectorSpace a.pathJob.geometry σ →
      Direction a.q.N → SectorSpace a.pathJob.geometry σ) :
    Fix2.SAND.SectorData (d := 3) (quotientGeometry a) where
  index := D.index
  K σ := mapHamiltonian (sectorEquiv a ha σ) (D.K σ)
  grad σ f p := sectorEquiv a ha σ (grad σ ((sectorEquiv a ha σ).symm f) p)

theorem quotientData_linked
    (grad : ∀ σ, SectorSpace a.pathJob.geometry σ →
      Direction a.q.N → SectorSpace a.pathJob.geometry σ)
    (hreg : ∀ σ, HeatRegular (D.K σ))
    (hID : SectorHamiltonianIdentificationStatement a.pathJob.geometry 3
      (Fix2.SAND.sectorSmoothCore a.pathJob.geometry (Fix2.SAND.pathCharts a.pathJob))
      D.K grad) :
    Fix2.SAND.DirichletLinked (quotientGeometry a)
      (SUPT.torusCharts (SUPT.length a.q)) 3 (quotientData a ha D grad) := by
  refine ⟨hreg, ?_⟩
  intro σ
  let U := sectorEquiv a ha σ
  have hj := closedCore_transport a ha σ
  refine ⟨?_, ?_, ?_⟩
  · intro f
    obtain ⟨g, rfl⟩ := U.surjective f
    change U g ∈ formDomain (mapHamiltonian U (D.K σ)) ↔ _
    rw [mapHamiltonian_domain]
    exact ((hID σ).1 g).trans
      (RESID311.scalar_domain_transport U.toLinearIsometry _ _ hj g).symm
  · intro f hf
    obtain ⟨g, rfl⟩ := U.surjective f
    have hg := (mapHamiltonian_domain U (D.K σ) g).mp hf
    have hn := (hID σ).2.1 g hg
    rw [← hj]
    refine ⟨assembledJet a.pathJob.geometry σ g (grad σ g), hn, ?_⟩
    apply PiLp.ext
    intro p
    cases p with
    | none => rfl
    | some p =>
      change U (grad σ g p) = U (grad σ (U.symm (U g)) p)
      rw [U.symm_apply_apply]
  · intro f hf g hg
    obtain ⟨f, rfl⟩ := U.surjective f
    obtain ⟨g, rfl⟩ := U.surjective g
    have hf' := (mapHamiltonian_domain U (D.K σ) f).mp hf
    have hg' := (mapHamiltonian_domain U (D.K σ) g).mp hg
    change formPair (mapHamiltonian U (D.K σ)) (U f) (U g) = _
    rw [mapHamiltonian_pair, (hID σ).2.2 f hf' g hg']
    simp only [sectorKineticPair, quotientData, U, LinearIsometryEquiv.symm_apply_apply,
      LinearIsometryEquiv.inner_map_map, quotient_gap]
    rfl

def quotientPotential (W : R3 → ℝ) : Configuration a.q.N (SUPT.length a.q) → ℝ :=
  RESID319.labelledPotential a.q a.q.N W

theorem quotientPotential_measurable (W : R3 → ℝ) (hW : Measurable W) :
    Measurable (quotientPotential a W) :=
  RESID319.labelledPotential_measurable a.q a.q.N W hW

theorem quotientPotential_bound (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native a.q).geometry W)
    (X : Configuration a.q.N (SUPT.length a.q)) :
    |quotientPotential a W X| ≤ (a.q.N : ℝ) :=
  RESID319.labelledPotential_bound a.q a.q.N W hW X

theorem potential_pair (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native a.q).geometry W)
    (σ : Assignment a.q.N (a.nstar + 1)) (f g : SectorSpace a.pathJob.geometry σ) :
    Integrable (fun X => star (sectorEquiv a ha σ f X) * (quotientPotential a W X : ℂ) *
      sectorEquiv a ha σ g X)
      ((quotientGeometry a).law.restrict (colorAllowed (quotientGeometry a) σ)) ∧
    (∫ X, star (sectorEquiv a ha σ f X) * (quotientPotential a W X : ℂ) *
      sectorEquiv a ha σ g X
      ∂(quotientGeometry a).law.restrict (colorAllowed (quotientGeometry a) σ)) =
      -inner ℂ f (RESID322.sectorMultiplier a W hW σ g) := by
  let U := sectorEquiv a ha σ
  let F := RESID322.sectorMultiplier a W hW σ
  let μ := (quotientGeometry a).law.restrict (colorAllowed (quotientGeometry a) σ)
  have he : (fun X => star (U f X) * (quotientPotential a W X : ℂ) * U g X) =ᵐ[μ]
      fun X => -inner ℂ (U f X) (U (F g) X) := by
    have hF := (representative_sector_preserving a ha σ).quasiMeasurePreserving.ae
      (RESID322.sectorMultiplier_formula a W hW σ g)
    filter_upwards [sectorEquiv_coe a ha σ f, sectorEquiv_coe a ha σ g,
      sectorEquiv_coe a ha σ (F g), hF] with X hf hg hfg hF
    rw [hf, hg, hfg, hF]
    simp only [quotientPotential, RESID319.labelledPotential, RESID322.sectorPotential,
      Complex.ofReal_neg, RCLike.inner_apply]
    simp only [starRingEnd_apply]
    ring
  have hi := (L2.integrable_inner (𝕜 := ℂ) (U f) (U (F g))).neg
  refine ⟨hi.congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_neg, ← L2.inner_def, U.inner_map_map]

theorem quotient_fieldLinked (W : R3 → ℝ)
    (hW : Thermal.Slab.boundedField (SUPT.native a.q).geometry W)
    (grad : ∀ σ, SectorSpace a.pathJob.geometry σ →
      Direction a.q.N → SectorSpace a.pathJob.geometry σ)
    (σ : Assignment a.q.N (a.nstar + 1))
    (H : Hamiltonian (SectorSpace a.pathJob.geometry σ) (D.index σ))
    (hdom : formDomain H = formDomain (D.K σ))
    (hform : ∀ f ∈ formDomain (D.K σ), ∀ g ∈ formDomain (D.K σ),
      formPair H f g = formPair (D.K σ) f g -
        inner ℂ f (RESID322.sectorMultiplier a W hW σ g)) :
    SUPT.fieldLinked (quotientGeometry a) (quotientData a ha D grad) σ
      (quotientPotential a W) (mapHamiltonian (sectorEquiv a ha σ) H) := by
  let U := sectorEquiv a ha σ
  refine ⟨?_, ?_⟩
  · ext f
    obtain ⟨g, rfl⟩ := U.surjective f
    change U g ∈ formDomain (mapHamiltonian U H) ↔
      U g ∈ formDomain (mapHamiltonian U (D.K σ))
    rw [mapHamiltonian_domain, mapHamiltonian_domain, hdom]
  · intro f hf g hg
    obtain ⟨f, rfl⟩ := U.surjective f
    obtain ⟨g, rfl⟩ := U.surjective g
    have hf' := hdom ▸ (mapHamiltonian_domain U H f).mp hf
    have hg' := hdom ▸ (mapHamiltonian_domain U H g).mp hg
    obtain ⟨hi, he⟩ := potential_pair a ha W hW σ f g
    refine ⟨hi, ?_⟩
    change formPair (mapHamiltonian U H) (U f) (U g) =
      formPair (mapHamiltonian U (D.K σ)) (U f) (U g) + _
    rw [mapHamiltonian_pair, mapHamiltonian_pair, he, hform f hf' g hg']
    rfl

end SFLean.Full.W.RESID414S
