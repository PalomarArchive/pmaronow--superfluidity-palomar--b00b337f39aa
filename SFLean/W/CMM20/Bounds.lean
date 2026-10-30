module

public import SFLean.Full.Contrib.CMM20.NativeJets
public import SFLean.W.F2SAN004.CutoffBounds
public import SFLean.W.F2SAN007.ColorBounds
public import SFLean.W.AMM18.Geometry
public import SFLean.W.AMM20.Bounds
public import SFLean.W.LTX028.EndpointWindows
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace SFLean.Full.W.CMM20

open SFLean.Full.Contrib.CMM
open SFLean.Full.Contrib
open SFLean.Full.Contrib.CMM20
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3)

theorem path_colorBounds (a : Application) (ha : a.Valid) : ColorBounds a.geometry :=
  AMM18.geometry_colorBounds a ha

theorem colorLog_eq (a : Application) : colorLog a.geometry =
    Thermal.Slab.colorNormalization a.constants a.q
      a.event a.lam a.sites a.nstar := by
  funext x
  change (1 / 2 : ℝ) * Real.log (1 + ∑ n : Fin (a.nstar + 1),
    Thermal.Slab.eta a.constants a.q a.event a.lam n *
      Thermal.Slab.cutoff a.q.geometry a.sites n x ^ 2) = _
  exact congrArg (fun r : ℝ => (1 / 2 : ℝ) * Real.log (1 + r))
    (Fin.sum_univ_eq_sum_range (fun n : ℕ =>
      Thermal.Slab.eta a.constants a.q a.event a.lam n *
        Thermal.Slab.cutoff a.q.geometry a.sites n x ^ 2)
      (a.nstar + 1))

theorem colorLog_lipschitz (a : Application) (ha : a.Valid) :
    ∃ L : ℝ≥0, LipschitzWith L (colorLog a.geometry) := by
  let B := a.geometry
  have hc (n : Fin (a.nstar + 1)) : ∃ L : ℝ≥0,
      LipschitzWith L (fun x => B.weight n * B.cutoff n x ^ 2) := by
    have hcut := AMM20.cutoff_lipschitz a.q.geometry a.sites
      ha.2.2.2.2.2.1 n
    have hb (x : R3) : |B.cutoff n x| ≤ (1 : ℝ≥0) :=
      by
        change |Thermal.Slab.cutoff _ _ _ x| ≤ 1
        rw [abs_of_nonneg (F2SAN005.cutoff_nonneg _ _ _ _)]
        exact F2SAN005.cutoff_le_one _ _ _ _
    have hm := F2SAN004.bounded_lipschitz_mul hcut hcut hb hb
    refine ⟨‖B.weight n‖₊ * (1 * 1 + 1 * 1), ?_⟩
    convert! AMM20.lipschitz_const_mul hm (B.weight n) using 1
    simp only [pow_two]
    rfl
  have hsum (s : Finset (Fin (a.nstar + 1))) : ∃ L : ℝ≥0,
      LipschitzWith L (fun x => ∑ n ∈ s, B.weight n * B.cutoff n x ^ 2) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert n s hn ih =>
      obtain ⟨Ln, hLn⟩ := hc n
      obtain ⟨Ls, hLs⟩ := ih
      exact ⟨Ln + Ls, by simpa only [Finset.sum_insert hn] using hLn.add hLs⟩
  obtain ⟨L, hL⟩ := hsum Finset.univ
  have hw : LipschitzWith L (colorWeight B) := by
    convert! (LipschitzWith.const (1 : ℝ)).add hL using 1
    simp
  refine ⟨‖(1 / 2 : ℝ)‖₊ * L, ?_⟩
  have hlog : LipschitzWith L (fun x => Real.log (colorWeight B x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hx (z : R3) : colorWeight B z ∈ Ici 1 := by
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ =>
        mul_nonneg ((path_colorBounds a ha).1 n) (sq_nonneg _))
    have hh := AMM20.log_lipschitzOn.dist_le_mul _ (hx x) _ (hx y)
    simp only [NNReal.coe_one, one_mul] at hh
    exact hh.trans (hw.dist_le_mul x y)
  exact AMM20.lipschitz_const_mul hlog (1 / 2 : ℝ)

theorem coordinateDerivative_memLp (a : Application) (ha : a.Valid) : DerivativeBound a := by
  obtain ⟨L, hL⟩ := colorLog_lipschitz a ha
  rw [colorLog_eq] at hL
  intro σ p
  apply memLp_top_of_bound
    (((measurable_fderiv_apply_const ℝ _ _).comp
      (measurable_pi_apply p.1)).complex_ofReal.aestronglyMeasurable) L
  apply Filter.Eventually.of_forall
  intro X
  dsimp only [Function.comp_apply]
  rw [Complex.norm_real]
  calc
    _ ≤ ‖fderiv ℝ (colorLog a.geometry) (X p.1)‖ *
        ‖EuclideanSpace.basisFun (Fin 3) ℝ p.2‖ := by
      rw [colorLog_eq]
      exact (fderiv ℝ _ (X p.1)).le_opNorm _
    _ = ‖fderiv ℝ (colorLog a.geometry) (X p.1)‖ := by
      rw [OrthonormalBasis.norm_eq_one, mul_one]
    _ ≤ L := by rw [colorLog_eq]; exact norm_fderiv_le_of_lipschitz ℝ hL

theorem gradientValue_eq (a : Application) (X : SFLean.Full.Defs.Paths.Start a.q.N) :
    gradientValue a X = gradientField 3 (coordinateDerivative a) X := by
  unfold gradientValue gradientField coordinateDerivative
  simp_rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_dual]
  rw [Finset.mul_sum]

end SFLean.Full.W.CMM20
