module

public import SFLean.Full.Contrib.AMM20.NativeJets
public import SFLean.W.F2SAN004.CutoffBounds
public import SFLean.W.F2SAN007.ColorBounds
public import SFLean.W.LTX028.EndpointWindows
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace SFLean.Full.W.AMM20

open SFLean.Full.Contrib.AMM
open SFLean.Full.Contrib
open SFLean.Full.Contrib.AMM20
open SFLean.Full.Thermal.Sandwich
open SFLean.Full.Defs.Paths (R3)

theorem distanceTo_lipschitz (g : Thermal.Slab.Geometry)
    (A : Finset Thermal.Slab.Site) (hA : A.Nonempty) :
    LipschitzWith 1 (Thermal.Slab.distanceTo g A) := by
  cases g with
  | container U =>
    simpa only [funext (F2SAN007.container_distanceTo_eq_infDist U A hA)] using
      Metric.lipschitz_infDist_pt (Thermal.Slab.center '' (A : Set Thermal.Slab.Site))
  | torus L =>
    let Q := fun x : R3 => WithLp.toLp 2 (SFLean.Full.Defs.Paths.project L x)
    have hQ : LipschitzWith 1 Q := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (Q x) (Q y) ≤ (1 : ℝ) * dist x y
      rw [one_mul, show dist (Q x) (Q y) = _ from
        (LTX028.torusDistance_eq_dist L _ _).symm, dist_eq_norm]
      exact LTX028.torusDistance_project_le L x y
    have he (x : R3) : Thermal.Slab.distanceTo (.torus L) A x =
        Metric.infDist (Q x) ((fun v => Q (Thermal.Slab.center v)) ''
          (A : Set Thermal.Slab.Site)) := by
      let S := (fun v => Q (Thermal.Slab.center v)) '' (A : Set Thermal.Slab.Site)
      have hn : S.Nonempty := hA.to_set.image _
      have hs : {r : ℝ | ∃ v ∈ A, r = Thermal.Slab.distance (.torus L) x
          (Thermal.Slab.center v)} = (dist (Q x) ·) '' S := by
        ext r
        simp only [mem_setOf_eq, mem_image, Finset.mem_coe, S]
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨Q (Thermal.Slab.center v), ⟨v, hv, rfl⟩,
            LTX028.torusDistance_eq_dist L _ _ |>.symm⟩
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          exact ⟨v, hv, LTX028.torusDistance_eq_dist L _ _ |>.symm⟩
      unfold Thermal.Slab.distanceTo
      rw [hs]
      exact (Metric.isGLB_infDist hn).csInf_eq (hn.image _)
    have hf := (Metric.lipschitz_infDist_pt
      ((fun v => Q (Thermal.Slab.center v)) '' (A : Set Thermal.Slab.Site))).comp hQ
    simpa only [Function.comp_def, ← he, one_mul] using hf

theorem cutoff_lipschitz (g : Thermal.Slab.Geometry) (A : Finset Thermal.Slab.Site)
    (hA : A.Nonempty) (n : ℕ) : LipschitzWith 1 (Thermal.Slab.cutoff g A n) := by
  have h : LipschitzWith 1 (fun x => 32 * ((n : ℝ) + 1) + 1 -
      Thermal.Slab.distanceTo g A x) := by
    simpa using (LipschitzWith.const (32 * ((n : ℝ) + 1) + 1)).sub
      (distanceTo_lipschitz g A hA)
  exact (h.const_min 1).const_max 0

theorem path_colorBounds (a : Application) (ha : a.Valid) : ColorBounds a.pathJob.geometry := by
  have hP := ha.2.2
  have hA := hP.2.2.2.2.2.1
  refine ⟨F2SAN007.pathGeometry_weight_nonneg _ hP, ?_, ?_, ?_,
    (F2SAN005.originalAllowed_open _ hP).measurableSet, ?_⟩
  · intro n
    exact (cutoff_lipschitz _ _ hA n).continuous.measurable
  · intro n
    exact ⟨1, fun x => by
      change |Thermal.Slab.cutoff _ _ _ x| ≤ 1
      rw [abs_of_nonneg (F2SAN005.cutoff_nonneg _ _ _ _)]
      exact F2SAN005.cutoff_le_one _ _ _ _⟩
  · exact fun n x hx => F2SAN005.cutoff_eq_zero_of_not_mem _ _ _ _ hx
  · intro σ
    apply IsOpen.measurableSet
    apply F2SAN007.colorAllowed_isOpen
    · exact F2SAN005.physicalRegion_open _ hP
    · exact fun n => F2SAN005.neighborhood_open _ _ n
    · have hcont := F2SAN005.continuous_distance a.pathJob.q.geometry
      exact isOpen_lt continuous_const hcont

theorem colorLog_eq (a : Application) : colorLog a.pathJob.geometry =
    Thermal.Slab.colorNormalization a.k (SUPT.native a.q)
      a.E a.lam (sites a.q a.A) a.nstar := by
  funext x
  change (1 / 2 : ℝ) * Real.log (1 + ∑ n : Fin (a.nstar + 1),
    Thermal.Slab.eta a.k (SUPT.native a.q) a.E a.lam n *
      Thermal.Slab.cutoff (SUPT.native a.q).geometry (sites a.q a.A) n x ^ 2) = _
  exact congrArg (fun r : ℝ => (1 / 2 : ℝ) * Real.log (1 + r))
    (Fin.sum_univ_eq_sum_range (fun n : ℕ =>
      Thermal.Slab.eta a.k (SUPT.native a.q) a.E a.lam n *
        Thermal.Slab.cutoff (SUPT.native a.q).geometry (sites a.q a.A) n x ^ 2)
      (a.nstar + 1))

theorem log_lipschitzOn : LipschitzOnWith 1 Real.log (Ici 1) := by
  apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
    (fun x hx => Real.differentiableAt_log (by have : 1 ≤ x := hx; linarith)) ?_
    (convex_Ici 1)
  intro x hx
  change (1 : ℝ) ≤ x at hx
  change ‖deriv Real.log x‖ ≤ (1 : ℝ)
  rw [Real.deriv_log]
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hx))]
  exact inv_le_one_of_one_le₀ hx

theorem lipschitz_const_mul {Y : Type*} [PseudoMetricSpace Y]
    {f : Y → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) (c : ℝ) :
    LipschitzWith (‖c‖₊ * L) (fun x => c * f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul,
    coe_nnnorm, Real.norm_eq_abs, mul_assoc] using
    mul_le_mul_of_nonneg_left (hf.dist_le_mul x y) (abs_nonneg c)

theorem colorLog_lipschitz (a : Application) (ha : a.Valid) :
    ∃ L : ℝ≥0, LipschitzWith L (colorLog a.pathJob.geometry) := by
  let B := a.pathJob.geometry
  have hc (n : Fin (a.nstar + 1)) : ∃ L : ℝ≥0,
      LipschitzWith L (fun x => B.weight n * B.cutoff n x ^ 2) := by
    have hcut := cutoff_lipschitz a.pathJob.q.geometry a.pathJob.sites
      ha.2.2.2.2.2.2.2.1 n
    have hb (x : R3) : |B.cutoff n x| ≤ (1 : ℝ≥0) :=
      by
        change |Thermal.Slab.cutoff _ _ _ x| ≤ 1
        rw [abs_of_nonneg (F2SAN005.cutoff_nonneg _ _ _ _)]
        exact F2SAN005.cutoff_le_one _ _ _ _
    have hm := F2SAN004.bounded_lipschitz_mul hcut hcut hb hb
    refine ⟨‖B.weight n‖₊ * (1 * 1 + 1 * 1), ?_⟩
    convert! lipschitz_const_mul hm (B.weight n) using 1
    simp only [pow_two]
    rfl
  have hsum (s : Finset (Fin (a.nstar + 1))) : ∃ L : ℝ≥0,
      LipschitzWith L (fun x => ∑ n ∈ s, B.weight n * B.cutoff n x ^ 2) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simpa using LipschitzWith.const (0 : ℝ)⟩
    | @insert n s hn ih =>
      obtain ⟨Ln, hLn⟩ := hc n
      obtain ⟨Ls, hLs⟩ := ih
      exact ⟨Ln + Ls, by simpa only [Finset.sum_insert hn] using hLn.add hLs⟩
  obtain ⟨L, hL⟩ := hsum Finset.univ
  have hw : LipschitzWith L (colorWeight B) := by
    convert! (LipschitzWith.const (1 : ℝ)).add hL using 1 <;> simp [colorWeight]
  refine ⟨‖(1 / 2 : ℝ)‖₊ * L, ?_⟩
  have hlog : LipschitzWith L (fun x => Real.log (colorWeight B x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hx (z : R3) : colorWeight B z ∈ Ici 1 := by
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ =>
        mul_nonneg ((path_colorBounds a ha).1 n) (sq_nonneg _))
    have hh := log_lipschitzOn.dist_le_mul _ (hx x) _ (hx y)
    simp only [NNReal.coe_one, one_mul] at hh
    exact hh.trans (hw.dist_le_mul x y)
  exact lipschitz_const_mul hlog (1 / 2 : ℝ)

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
    _ ≤ ‖fderiv ℝ (colorLog a.pathJob.geometry) (X p.1)‖ *
        ‖EuclideanSpace.basisFun (Fin 3) ℝ p.2‖ := by
      rw [colorLog_eq]
      exact (fderiv ℝ _ (X p.1)).le_opNorm _
    _ = ‖fderiv ℝ (colorLog a.pathJob.geometry) (X p.1)‖ := by
      rw [OrthonormalBasis.norm_eq_one, mul_one]
    _ ≤ L := by rw [colorLog_eq]; exact norm_fderiv_le_of_lipschitz ℝ hL

theorem gradientValue_eq (a : Application) (X : SFLean.Full.Defs.Paths.Start a.q.N) :
    gradientValue a X = gradientField 3 (coordinateDerivative a) X := by
  unfold gradientValue gradientField coordinateDerivative
  simp_rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_dual]
  rw [Finset.mul_sum]

end SFLean.Full.W.AMM20
