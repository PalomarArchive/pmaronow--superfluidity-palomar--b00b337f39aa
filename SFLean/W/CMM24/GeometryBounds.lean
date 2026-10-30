module

public import SFLean.Full.Contrib.CMM24.HalfKernel
public import SFLean.W.RESID21.Bounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.CMM24

open SFLean.Full.Contrib.CMM SFLean.Full.Contrib.CMM24
open SFLean.Full.Thermal.Sandwich SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

def bridgeBound (g : Geometry) (u : ℝ) : ℝ≥0∞ :=
  match g with
  | .torus L => SFLean.Full.W.RESID21.bridgeBound L u
  | .container _ => ENNReal.ofReal ((4 * Real.pi * (duration u).val) ^ (-3 / 2 : ℝ))

theorem bridgeBound_ne_top (g : Geometry) (u : ℝ) : bridgeBound g u ≠ ⊤ := by
  cases g <;> exact ENNReal.ofReal_ne_top

theorem freeBridge_uniform_bound (g : Geometry) (u : ℝ) (x y : R3) :
    freeBridge g 1 u (fun _ => x) (fun _ => y) univ ≤ bridgeBound g u := by
  cases g with
  | torus L => exact SFLean.Full.W.RESID21.freeBridge_uniform_bound L u x y
  | container U =>
    change euclideanBridge 1 (duration u) (fun _ => x) (fun _ => y) univ ≤ _
    rw [SFLean.Full.W.F2SAN009.euclideanBridge_mass]
    simp only [endpointWeight, Fin.prod_univ_one, bridgeBound]
    apply ENNReal.ofReal_le_ofReal
    unfold heatDensity
    have hpos := (duration u).property
    apply mul_le_of_le_one_right (Real.rpow_nonneg (by positivity) _)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

theorem sectorLaw_finite (a : Application) (ha : a.Valid)
    (σ : Assignment a.q.N (a.nstar + 1)) : IsFiniteMeasure (sectorLaw a σ) := by
  constructor
  cases hg : a.q.geometry with
  | torus L =>
    apply lt_of_le_of_lt (Measure.restrict_apply_le _ _)
    change positionLaw a.q.geometry a.q.N univ < ⊤
    simpa only [hg, positionLaw] using SFLean.Full.W.PATH024.startLaw_finite a.q.N L
  | container U =>
    have hU : Bornology.IsBounded U := by
      have h : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty := by
        simpa only [hg, geometricRanges] using ha.2.1.1
      exact h.2.1
    have hA : a.sites.Nonempty := ha.2.2.2.2.2.1
    let S := U ∪ ⋃ n : Fin (a.nstar + 1), neighborhood (.container U) a.sites n
    have hb : Bornology.IsBounded S :=
      hU.union (Bornology.isBounded_iUnion.mpr fun n =>
        SFLean.Full.W.F2SAN007.container_neighborhood_isBounded U a.sites hA n)
    have hs : colorAllowed a.geometry σ ⊆ univ.pi (fun _ : Fin a.q.N => S) := by
      intro X hX
      simp only [mem_pi, mem_univ, forall_const]
      intro i
      cases hσ : σ i with
      | none =>
        apply Or.inl
        have hi := hX.1 i hσ
        simpa only [Fix2.SAND.PathJob.geometry, hg, physicalRegion] using hi
      | some n =>
        apply Or.inr
        apply mem_iUnion.mpr
        refine ⟨n, ?_⟩
        have hi := hX.2.2 i n hσ
        simpa only [Fix2.SAND.PathJob.geometry, hg] using hi
    let : IsFiniteMeasureOnCompacts (configurationLebesgue a.q.N) := by
      unfold configurationLebesgue euclideanLebesgue
      infer_instance
    have hbounded := (Bornology.IsBounded.pi (fun _ : Fin a.q.N => hb)).subset hs
    change (positionLaw a.q.geometry a.q.N).restrict (colorAllowed a.geometry σ) univ < ⊤
    rw [Measure.restrict_apply_univ, hg, positionLaw]
    exact hbounded.measure_lt_top

end SFLean.Full.W.CMM24
