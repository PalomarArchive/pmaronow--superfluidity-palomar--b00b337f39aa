module

public import SFLean.W.RESID311.Coordinates
public import SFLean.W.WSFK01.SmoothCore

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID404
open SFLean.Full.Defs.Paths
open SFLean.Full.Fix2.SAND
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Contrib.RESID311

variable (a : Contrib.CMM.Application) (ha : a.Valid) (L : Length)
  (hgeo : a.q.geometry = .torus L) (σ : Assignment a.q.N (a.nstar + 1))

theorem project_preserving :
    MeasurePreserving (project a.q.N L) (startLaw a.q.N L)
      (Contrib.BHYP.periodicLaw (Direction a.q.N) L) :=
  (RESID311.flatten_preserving a.q.N L).comp (DEDUP202.project_preserving a.q.N L)

include ha hgeo in
theorem project_restrict_preserving :
    MeasurePreserving (project a.q.N L) (Contrib.CMM08.sectorLaw a σ)
      ((Contrib.BHYP.periodicLaw (Direction a.q.N) L).restrict (allowed a L σ)) := by
  have h := (project_preserving a L).restrict_preimage
    (RESID311.allowed_measurable a ha L hgeo σ)
  have hp : (project a.q.N L) ⁻¹' allowed a L σ = colorAllowed a.geometry σ := by
    ext x
    change (fun i => Thermal.Slab.canonical (.torus L) (x i)) ∈ colorAllowed a.geometry σ ↔
      x ∈ colorAllowed a.geometry σ
    rw [← hgeo]
    exact F2SAN005.colorAllowed_canonical a σ x
  rw [hp] at h
  change MeasurePreserving _ ((Thermal.Slab.positionLaw a.q.geometry a.q.N).restrict _) _
  rw [hgeo]
  exact h

theorem extend_toLp (f : Start a.q.N → ℂ)
    (g : Flat a.q.N L → ℂ)
    (hf : MemLp f 2 (Contrib.CMM08.sectorLaw a σ))
    (hg : MemLp g 2 (Contrib.BHYP.periodicLaw (Direction a.q.N) L))
    (hzero : ∀ x ∉ allowed a L σ, g x = 0)
    (heq : ∀ x ∈ allowed a L σ, g x = f (representative a.q.N L x)) :
    RESID311.extendL2 a ha L hgeo σ (hf.toLp f) = hg.toLp g := by
  apply Lp.ext
  have ht := (RESID311.representative_restrict_preserving a ha L hgeo σ).quasiMeasurePreserving.ae
    hf.coeFn_toLp
  rw [ae_restrict_iff' (RESID311.allowed_measurable a ha L hgeo σ)] at ht
  filter_upwards [RESID311.extendL2_coe a ha L hgeo σ (hf.toLp f), hg.coeFn_toLp, ht]
    with x hx hgx ht
  rw [hx, hgx]
  by_cases hs : x ∈ allowed a L σ
  · rw [indicator_of_mem hs, ht hs, heq x hs]
  · rw [indicator_of_notMem hs, hzero x hs]

theorem periodic_derivative_zero {N : ℕ} (L : Length)
    (g : Flat N L → ℂ) (p : Direction N) (x : Flat N L)
    (hx : x ∉ tsupport g) :
    Contrib.BHYP.periodicDerivative (Direction N) L g p x = 0 := by
  have hp : Continuous (Contrib.BHYP.periodicProject (Direction N) L) := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' L.val).comp (continuous_apply i)
  have hr : Contrib.BHYP.periodicProject (Direction N) L
      (Contrib.BHYP.periodicRepresentative (Direction N) L x) = x := by
    funext i
    exact AddCircle.coe_equivIco
  unfold Contrib.BHYP.periodicDerivative
  rw [fderiv_of_notMem_tsupport ℝ]
  · rfl
  · intro h
    apply hx
    have ht := tsupport_comp_subset_preimage g hp h
    simpa only [mem_preimage, hr] using ht

end SFLean.Full.W.RESID404
