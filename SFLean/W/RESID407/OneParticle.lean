module

public import SFLean.W.RESID320.Existence

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID407
open SFLean.Full.Thermal.Energy SFLean.Full.W.THW007
open SFLean.Full.Contrib.RESID202 SFLean.Full.W.RESID320

theorem complete_modes_of_infinite (g : Geometry) (hg : geometryValid g) (O : Set Point)
    (hinf : SFLean.Full.Operators.InfiniteFormDimensionStatement
      (localHilbertForm g O : Set (HilbertJet g 1))) :
    ∃ e : ℕ → ℝ, ∃ u : ℕ → Jet g 1, OneParticleModes g O e u ∧
      ∀ z ∈ formDomain g 0 1 O true, z.1 ∈ closure
        (Submodule.span ℂ (range (fun k => (u k).1)) : Set (Scalar g 1)) := by
  let D : Set (HilbertJet g 1) := localHilbertForm g O
  let q := fun u => kinetic (jetEquiv g 1 u)
  let b := fun v u => formPair (fun _ => 0) (jetEquiv g 1 v) (jetEquiv g 1 u)
  have hb : SFLean.Full.Operators.FormPairLaws D b q := by
    simpa only [D, localHilbertForm, b, q, fieldEnergy, potential, particleSum,
      Finset.sum_const_zero, zero_mul, integral_zero, sub_zero] using
      ARM11.pairLaws (THW005.domainSubmodule g 0 1 O true)
  obtain ⟨c, _, R, hR, hRc, hRs, hRi, hRp⟩ :=
    SFLean.Full.Fix2.OP.positiveShiftedResolventV2 D q b
      (local_closed g O) hb (local_compact g hg O)
  obtain ⟨s, e, he⟩ := SFLean.Full.Fix2.OP.compactBasisEnumerationV2
    SFLean.Full.Operators.compactResolution D R hinf hRc hRs hRi hRp
  obtain ⟨u, hu⟩ :=
    SFLean.Full.Operators.Fix.Reuse.OPW063.ResolventToFormEigenfamilyStatement_holds
      D q b c R s e (local_closed g O) hb hR he
  let a : ℕ → ℝ := fun k => (s k)⁻¹ - c
  let v : ℕ → Jet g 1 := fun k => jetEquiv g 1 (u k)
  have hv : Orthonormal ℂ (fun k => (v k).1) := hu.2.1
  have hmem : ∀ k, v k ∈ formDomain g 0 1 O true := hu.1
  have hweak : ∀ k, v k ∈ THW005.domainSubmodule g 0 1 O true ∧
      ∀ z ∈ THW005.domainSubmodule g 0 1 O true,
        formPair (fun _ => 0) z (v k) = (a k : ℂ) * inner ℂ z.1 (v k).1 := by
    intro k
    refine ⟨hmem k, ?_⟩
    intro z hz
    have h := hu.2.2.2.2 k
      (ARM11.liftTo (THW005.domainSubmodule g 0 1 O true) z hz)
      (ARM11.liftTo (THW005.domainSubmodule g 0 1 O true) z hz).property
    simpa only [b, v, a, ARM11.jetEquiv_liftTo, ARM11.scalar_liftTo,
      THX001.scalar_jetEquiv] using h
  have hc : ∀ z ∈ THW005.domainSubmodule g 0 1 O true, z.1 ∈ closure
      (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g 1)) := by
    intro z hz
    change z.1 ∈ (Submodule.span ℂ (range (fun k =>
      SFLean.Full.Operators.scalar (u k)))).topologicalClosure
    rw [hu.2.2.1]
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨ARM11.liftTo (THW005.domainSubmodule g 0 1 O true) z hz,
      (ARM11.liftTo (THW005.domainSubmodule g 0 1 O true) z hz).property,
      ARM11.scalar_liftTo _ _ _⟩
  refine ⟨a, v, ⟨hv, ?_, ?_⟩, hc⟩
  · intro k
    have h := ARM11.ordered_weak_minmax (THW005.domainSubmodule g 0 1 O true)
      (THX001.form_scalar_injOn g 0 1 O true) hv hc hu.2.2.2.1 hweak k
    change minmaxOn (formDomain g 0 1 O true) (fieldEnergy (fun _ => 0)) k =
      (a k : EReal) at h
    have hz : (fieldEnergy (fun _ => 0) : Jet g 1 → ℝ) = kinetic := by
      funext z
      simp [fieldEnergy, potential, particleSum]
    rwa [hz] at h
  · intro k
    refine ⟨hmem k, ?_⟩
    intro z hz
    simpa [formPair, particleSum] using (hweak k).2 z hz


end SFLean.Full.W.RESID407
