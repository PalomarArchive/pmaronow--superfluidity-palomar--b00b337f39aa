module

public import SFLean.W.RESID409S.Form
public import SFLean.W.RESID220.Spectral
public import SFLean.W.RESID330.TorusTrace
public import SFLean.W.RESID308.Expansion

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology BigOperators

namespace SFLean.Full.W.RESID409S
open SFLean.Full.Contrib SFLean.Full.Contrib.AFD SFLean.Full.Contrib.RESID319
open SFLean.Full.Thermal.Energy

theorem zero_field_spectrum (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (hJ : 0 < J)
    (hn : nonzeroSector (energy q).geometry (radius (energy q)) J) :
    ∃ K : Thermal.Sandwich.Hamiltonian (LabelledSpace q J) ℕ,
      Thermal.Sandwich.HeatRegular K ∧
      (∀ f, f ∈ Thermal.Sandwich.formDomain K ↔
        ∃ z ∈ closedCore q J, z none = f) ∧
      ∀ z ∈ closedCore q J, ∀ w ∈ closedCore q J,
        Thermal.Sandwich.formPair K (z none) (w none) =
          F2SAN001.sectorJetPair (labelledGeometry q J) 3 (uncoloured J) z w := by
  classical
  have hnonzero : ∃ u ∈ formDomain (energy q).geometry (radius (energy q)) J univ false,
      ‖u.1‖ = 1 := by
    obtain ⟨u, hu, hnorm⟩ := hn
    exact ⟨u, bosonicDomain_subset_labelled _ _ _ _ hu, hnorm⟩
  have hzero : boundedField (fun _ : Point => 0) :=
    ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨a, v, ha, _ht, hon, hc, he⟩ := RESID220.labelled_weak_basis
    (energy q).geometry hp.1 (radius (energy q)) J hJ hnonzero (fun _ => 0) hzero
  let w : ℕ → QuotientJet q J := fun k => quotientJet q J (v k)
  have hw (k : ℕ) : w k ∈ closedCore q J :=
    (quotientJet_mem q J (he k).1).1
  have hnv (k : ℕ) : nativeJet q J (w k) = v k :=
    (quotientJet_mem q J (he k).1).2
  have hs (k : ℕ) : labelledExtension q J (w k none) = (v k).1 :=
    congrArg Prod.fst (hnv k)
  have honw : Orthonormal ℂ (fun k => w k none) := by
    apply (labelledExtension q J).orthonormal_comp_iff.mp
    simpa only [Function.comp_def, hs] using hon
  have horth : (Submodule.span ℂ (range (fun k => w k none)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' := (Submodule.mem_orthogonal' _ _).mp hx
    have hz (k : ℕ) : inner ℂ (labelledExtension q J x) (v k).1 = 0 := by
      rw [← hs k, (labelledExtension q J).inner_map_map]
      exact hx' _ (Submodule.subset_span ⟨k, rfl⟩)
    have hker : closure (Submodule.span ℂ (range (fun k => (v k).1)) :
        Set (Scalar (energy q).geometry J)) ⊆
        (innerSL ℂ (labelledExtension q J x)).ker := by
      apply closure_minimal _ (innerSL ℂ (labelledExtension q J x)).isClosed_ker
      exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hz k)
    have hxx : inner ℂ (labelledExtension q J x) (labelledExtension q J x) = 0 :=
      hker (hc.symm ▸ extension_mem_labelledCarrier q hp J x)
    exact (labelledExtension q J).injective
      ((inner_self_eq_zero.mp hxx).trans (map_zero (labelledExtension q J)).symm)
  let b : HilbertBasis ℕ ℂ (LabelledSpace q J) :=
    HilbertBasis.mkOfOrthogonalEqBot honw horth
  have hb (k : ℕ) : b k = w k none :=
    congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot honw horth) k
  let K : Thermal.Sandwich.Hamiltonian (LabelledSpace q J) ℕ := ⟨b, a⟩
  have hweak (k : ℕ) (z : QuotientJet q J) (hz : z ∈ closedCore q J) :
      F2SAN001.sectorJetPair (labelledGeometry q J) 3 (uncoloured J) z (w k) =
        (K.energy k : ℂ) * inner ℂ (z none) (K.basis k) := by
    rw [nativeJet_pair, hnv, (he k).2 _ (nativeJet_mem q J hz), ← hs k]
    change (a k : ℂ) * inner ℂ (labelledExtension q J (z none))
      (labelledExtension q J (w k none)) = (a k : ℂ) * inner ℂ (z none) (b k)
    rw [(labelledExtension q J).inner_map_map, hb]
  have hexp := RESID308.WeakEigenbasisFormExpansionStatement_holds
    (LabelledSpace q J) (Direction J) (closedCore q J)
    (F2SAN001.sectorJetValue (labelledGeometry q J) 3 (uncoloured J))
    (F2SAN001.sectorJetPair (labelledGeometry q J) 3 (uncoloured J))
    ℕ K w (quotient_closedForm q J) (F2SAN001.sectorJetPair_laws _ _ _ _)
    hw (fun k => (hb k).symm) hweak
  refine ⟨K, ⟨⟨a 0, fun k => ha (Nat.zero_le k)⟩, ?_⟩, hexp⟩
  exact RESID330.torus_labelled_heat_summable (SUPT.length q) (radius (energy q)) J hJ
    (fun _ => 0) hzero a v ⟨ha, _ht, hon, hc, he⟩

theorem labelled_dirichlet (q : SUPT.Job) (hp : parametersValid (energy q))
    (J : ℕ) (hJ : 0 < J)
    (hn : nonzeroSector (energy q).geometry (radius (energy q)) J) :
    ∃ D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J),
      Fix2.SAND.DirichletLinked (labelledGeometry q J)
        (SUPT.torusCharts (SUPT.length q)) 3 D := by
  classical
  have hex (σ : Thermal.Sandwich.Assignment J 0) :
      ∃ K : Thermal.Sandwich.Hamiltonian
        (Thermal.Sandwich.SectorSpace (labelledGeometry q J) σ) ℕ,
        Thermal.Sandwich.HeatRegular K ∧
        (∀ f, f ∈ Thermal.Sandwich.formDomain K ↔
          ∃ z ∈ closure (Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
            (SUPT.torusCharts (SUPT.length q)) σ), z none = f) ∧
        ∀ z ∈ closure (Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
            (SUPT.torusCharts (SUPT.length q)) σ),
          ∀ w ∈ closure (Fix2.SAND.sectorSmoothCore (labelledGeometry q J)
            (SUPT.torusCharts (SUPT.length q)) σ),
            Thermal.Sandwich.formPair K (z none) (w none) =
              F2SAN001.sectorJetPair (labelledGeometry q J) 3 σ z w := by
    have hσ : σ = uncoloured J := Subsingleton.elim _ _
    subst σ
    exact zero_field_spectrum q hp J hJ hn
  choose K hreg hdom hpair using hex
  obtain ⟨grad, hgrad⟩ := F2SAN001.existsSectorGradients
    (labelledGeometry q J) (SUPT.torusCharts (SUPT.length q))
  let D : Fix2.SAND.SectorData (d := 3) (labelledGeometry q J) := ⟨fun _ => ℕ, K, grad⟩
  refine ⟨D, hreg, ?_⟩
  intro σ
  have hjets (f) (hf : f ∈ Thermal.Sandwich.formDomain (K σ)) :=
    hgrad σ f ((hdom σ f).mp hf)
  refine ⟨hdom σ, hjets, ?_⟩
  intro f hf g hg
  exact hpair σ _ (hjets f hf) _ (hjets g hg)

end SFLean.Full.W.RESID409S
