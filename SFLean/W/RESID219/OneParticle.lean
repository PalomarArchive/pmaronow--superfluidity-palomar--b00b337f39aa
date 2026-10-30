module

public import SFLean.Full.Contrib.RESID219.Coordinates
public import SFLean.W.DEDUP02.Comparison
public import SFLean.W.DEDUP01.Basis
public import SFLean.W.THX001.Minmax

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID219
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219

theorem container_one_nonzero (U : Set Point) (hU : geometryValid (.container U)) :
    nonzeroSector (.container U) (-1) 1 := by
  classical
  obtain ⟨x, hx⟩ := hU.1.2.2.1
  let X : Config 1 := fun _ => x
  have hX : X ∈ allowed (.container U) (-1) 1 univ := by
    refine ⟨fun _ => ⟨hx, mem_univ _⟩, ?_⟩
    intro i k hik
    exact (hik (Subsingleton.elim i k)).elim
  obtain ⟨f, hf⟩ := SFLean.Full.Operators.Fix.Reuse.OPW012.exists_test_nonzero
    (SFLean.Full.W.DEDUP01.ambientRegion_open hU.1.1)
    ((SFLean.Full.W.DEDUP01.configAmbient_allowed U (-1) 1 X).mpr hX)
  let u := SFLean.Full.W.DEDUP01.containerTestJet U (-1) 1 f
  have hu : u ∈ formDomain (.container U) (-1) 1 univ true :=
    subset_closure (SFLean.Full.W.DEDUP01.containerTestJet_mem f)
  have hune : u.1 ≠ 0 := by
    intro hz
    have hfzero : f = 0 :=
      SFLean.Full.W.DEDUP01.containerTestJet_scalar_injective U (-1) 1
        (by simpa using hz)
    simp [hfzero] at hf
  refine ⟨((‖u.1‖⁻¹ : ℝ) : ℂ) • u,
    (SFLean.Full.W.THW005.domainSubmodule (.container U) (-1) 1 univ true).smul_mem
      _ hu, ?_⟩
  simp [norm_smul, hune]

theorem zero_field_bounded : boundedField (fun _ : Point => (0 : ℝ)) :=
  ⟨measurable_const, 0, le_rfl, fun _ => ⟨le_rfl, le_rfl⟩⟩

theorem fieldEnergy_zero {g : Geometry} {j : ℕ} (u : Jet g j) :
    fieldEnergy (fun _ => 0) u = kinetic u := by
  simp [fieldEnergy, potential, particleSum]

theorem OneParticleDiscreteSpectrumStatement_holds : OneParticleDiscreteSpectrumStatement := by
  intro U hU
  obtain ⟨a, v, ha, hatop, hv, hc, he⟩ :=
    SFLean.Full.W.DEDUP01.weak_basis_of_infinite (.container U) hU (-1) 1
      (SFLean.Full.W.DEDUP01.infinite_form (.container U) hU (-1) 1
        zero_lt_one (container_one_nonzero U hU))
      (fun _ => 0) zero_field_bounded
  have hlevel (k : ℕ) :
      minmaxOn (formDomain (.container U) (-1) 1 univ false) kinetic k =
        (a k : EReal) := by
    rw [SFLean.Full.W.DEDUP02.oneParticle_formDomain_eq]
    have h := le_antisymm
      (SFLean.Full.W.THW005.minmax_upper_of_ordered_weak_eigenvectors
        zero_field_bounded hv he ha k)
      (SFLean.Full.W.THX001.minmax_lower_of_ordered_weak_eigenvectors
        zero_field_bounded hv hc ha he k)
    have hz : fieldEnergy (fun _ => 0) =
        (kinetic : Jet (.container U) 1 → ℝ) := funext fieldEnergy_zero
    simpa only [spectralLevel, hz,
      SFLean.Full.W.DEDUP02.oneParticle_formDomain_eq] using h
  refine ⟨a, ?_, hatop, hlevel⟩
  intro k
  have h := (he k).2 (v k) (he k).1
  rw [SFLean.Full.W.THW005.formPair_self, inner_self_eq_norm_sq_to_K,
    hv.norm_eq_one k] at h
  have heq : kinetic (v k) = a k := by
    have h' : (kinetic (v k) : ℂ) = (a k : ℂ) := by
      simpa [fieldEnergy_zero] using h
    exact Complex.ofReal_injective h'
  rw [← heq]
  exact kinetic_nonneg _

end SFLean.Full.W.RESID219
