module

public import SFLean.W.ACAL28.Permutation

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL28
open Thermal.Energy Thermal.Spatial

theorem form_derivative_zero_on_open (g : Geometry) (r : ℝ) (j : ℕ)
    (b : Bool) (u : Jet g j) (hu : u ∈ formDomain g r j univ b)
    (T : Set (Config j)) (hT : IsOpen T)
    (hz : ∀ᵐ X ∂configLaw g j, X ∈ T → u.1 X = 0) (p : Direction j) :
    ∀ᵐ X ∂configLaw g j, X ∈ T → u.2 p X = 0 := by
  have : (Measure.pi (fun _ : Fin j => euclideanLaw)).IsAddHaarMeasure := by
    dsimp [euclideanLaw, realLaw]
    infer_instance
  obtain ⟨S, hS, hμ⟩ := THW021.configLaw_eq_restrict_open g j
  have : IsFiniteMeasureOnCompacts (configLaw g j) := by rw [hμ]; infer_instance
  have hlocal : ∀ᵐ X ∂configLaw g j, X ∈ S ∩ T → u.2 p X = 0 := by
    apply (hS.inter hT).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (((Lp.memLp (u.2 p)).locallyIntegrable (by norm_num)).locallyIntegrableOn (S ∩ T))
    intro φ hφ hc hs
    rw [THW021.form_ibp g j _ S hμ r univ b u hu p φ hφ hc
      (hs.trans inter_subset_left)]
    apply neg_eq_zero.mpr
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with X hX
    by_cases hXT : X ∈ T
    · rw [hX hXT, smul_zero]
      rfl
    · have hφzero : fderiv ℝ φ X (Pi.single p.1 (Pi.single p.2 1)) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
          (f := fun Y : Config j => fderiv ℝ φ Y (Pi.single p.1 (Pi.single p.2 1)))
        intro hm
        have hm' : X ∈ tsupport φ :=
          tsupport_fderiv_apply_subset (f := φ) ℝ _ hm
        exact hXT (hs hm').2
      rw [hφzero, zero_smul]
      rfl
  have hmem : ∀ᵐ X ∂configLaw g j, X ∈ S := by
    rw [hμ]
    exact ae_restrict_mem hS.measurableSet
  filter_upwards [hlocal, hmem] with X hX hXS hXT
  exact hX ⟨hXS, hXT⟩

def scalarSupported {g : Geometry} {j : ℕ} (S : Set (Config j))
    (f : Scalar g j) : Prop :=
  ∀ᵐ X ∂configLaw g j, f X ≠ 0 → X ∈ S

theorem form_derivative_supported {g : Geometry} {r : ℝ} {j : ℕ} {b : Bool}
    {u : Jet g j} (hu : u ∈ formDomain g r j univ b)
    {S : Set (Config j)} (hS : IsClosed S) (hs : scalarSupported S u.1)
    (p : Direction j) : scalarSupported S (u.2 p) := by
  have hz : ∀ᵐ X ∂configLaw g j, X ∈ Sᶜ → u.1 X = 0 := by
    filter_upwards [hs] with X hX hXS
    by_contra hne
    exact hXS (hX hne)
  have hd := form_derivative_zero_on_open g r j b u hu Sᶜ hS.isOpen_compl hz p
  filter_upwards [hd] with X hX hne
  by_contra hXS
  exact hne (hX hXS)

theorem inner_zero_of_supported {g : Geometry} {j : ℕ} {S T : Set (Config j)}
    (hST : Disjoint S T) {f h : Scalar g j}
    (hf : scalarSupported S f) (hh : scalarSupported T h) : inner ℂ f h = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [hf, hh] with X hX hY
  by_cases hf0 : f X = 0
  · simp [hf0]
  · have hh0 : h X = 0 := by
      by_contra hne
      exact Set.disjoint_left.mp hST (hX hf0) (hY hne)
    simp [hh0]

def kineticInner {g : Geometry} {j : ℕ} (u v : Jet g j) : ℂ :=
  ∑ p : Direction j, inner ℂ (u.2 p) (v.2 p)

theorem kineticInner_zero_of_supported {g : Geometry} {r : ℝ} {j : ℕ}
    {u v : Jet g j} (hu : u ∈ formDomain g r j univ false)
    (hv : v ∈ formDomain g r j univ false)
    {S T : Set (Config j)} (hS : IsClosed S) (hT : IsClosed T) (hST : Disjoint S T)
    (hs : scalarSupported S u.1) (ht : scalarSupported T v.1) :
    kineticInner u v = 0 := by
  apply Finset.sum_eq_zero
  intro p _
  exact inner_zero_of_supported hST
    (form_derivative_supported hu hS hs p) (form_derivative_supported hv hT ht p)

theorem kineticInner_self {g : Geometry} {j : ℕ} (u : Jet g j) :
    (kineticInner u u).re = kinetic u := by
  change Complex.reCLM (∑ p : Direction j, inner ℂ (u.2 p) (u.2 p)) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

end SFLean.Full.W.ACAL28
