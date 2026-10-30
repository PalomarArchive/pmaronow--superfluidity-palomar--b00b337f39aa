module

public import SFLean.Full.Contrib.AMM.OperatorLeaves
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace SFLean.Full.W.AMM19
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Contrib.AMM
open SFLean.Full.Contrib

theorem projected_lipschitz (L : Length) :
    LipschitzWith 1 (fun x : R3 => WithLp.toLp 2 (project L x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, PiLp.dist_eq_of_L2]
  gcongr with c
  rw [dist_eq_norm, dist_eq_norm]
  change ‖((x c : ℝ) : AddCircle L.val) - ((y c : ℝ) : AddCircle L.val)‖ ≤ ‖x c-y c‖
  rw [← QuotientAddGroup.mk_sub]
  exact QuotientAddGroup.norm_mk_le_norm

theorem distanceTo_infDist {Y : Type*} [MetricSpace Y] (g : Geometry) (f : R3 → Y)
    (hf : ∀ x y, distance g x y = dist (f x) (f y))
    (A : Finset Site) (hA : A.Nonempty) (x : R3) :
    distanceTo g A x = Metric.infDist (f x) (f '' (center '' (A : Set Site))) := by
  let S := f '' (center '' (A : Set Site))
  have hS : S.Nonempty := (hA.to_set.image center).image f
  have he : {d | ∃ v ∈ A, d = distance g x (center v)} = (dist (f x) ·) '' S := by
    ext d
    simp only [mem_ofPred_eq, S, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨f (center v), ⟨center v, ⟨v, hv, rfl⟩, rfl⟩, (hf _ _).symm⟩
    · rintro ⟨y, ⟨z, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      exact ⟨v, hv, (hf _ _).symm⟩
  rw [distanceTo, he]
  exact (Metric.isGLB_infDist hS).csInf_eq (hS.image _)

theorem distanceTo_lipschitz (g : Geometry) (A : Finset Site) (hA : A.Nonempty) :
    LipschitzWith 1 (distanceTo g A) := by
  cases g with
  | container U =>
    have he : distanceTo (.container U) A =
        fun x => Metric.infDist x (id '' (center '' (A : Set Site))) :=
      funext (distanceTo_infDist _ id (fun _ _ => (dist_eq_norm _ _).symm) A hA)
    rw [he]
    exact Metric.lipschitz_infDist_pt _
  | torus L =>
    let f : R3 → PiLp 2 (fun _ : Fin 3 => AddCircle L.val) :=
      fun x => WithLp.toLp 2 (project L x)
    have hf (x y : R3) : distance (.torus L) x y = dist (f x) (f y) :=
      (PiLp.dist_eq_of_L2 (f x) (f y)).symm
    have he := funext (distanceTo_infDist (.torus L) f hf A hA)
    rw [he]
    simpa only [one_mul, Function.comp_def] using
      (Metric.lipschitz_infDist_pt _).comp (projected_lipschitz L)

theorem cutoff_lipschitz (g : Geometry) (A : Finset Site) (hA : A.Nonempty) (n : ℕ) :
    LipschitzWith 1 (cutoff g A n) := by
  have h : LipschitzWith 1 (fun x : R3 => 32*((n:ℝ)+1)+1-distanceTo g A x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_sub_left, NNReal.coe_one, one_mul] using
      (distanceTo_lipschitz g A hA).dist_le_mul x y
  exact (h.const_min 1).const_max 0

theorem cutoff_square_lipschitz (g : Geometry) (A : Finset Site) (hA : A.Nonempty)
    (n : ℕ) : LipschitzWith 2 (fun x => cutoff g A n x ^ 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx := SFLean.Full.W.F2SAN005.cutoff_nonneg g A n x
  have hy := SFLean.Full.W.F2SAN005.cutoff_nonneg g A n y
  have hx' := SFLean.Full.W.F2SAN005.cutoff_le_one g A n x
  have hy' := SFLean.Full.W.F2SAN005.cutoff_le_one g A n y
  have hp := (cutoff_lipschitz g A hA n).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hp
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  calc
    _ = |cutoff g A n x-cutoff g A n y| * |cutoff g A n x+cutoff g A n y| := by
      rw [← abs_mul]; congr 1; ring
    _ ≤ dist x y * 2 := mul_le_mul hp (by rw [abs_of_nonneg (by linarith)]; linarith)
      (abs_nonneg _) (dist_nonneg)
    _ = _ := mul_comm _ _

theorem log_lipschitz_on : LipschitzOnWith 1 Real.log (Ici 1) := by
  apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
  · intro x hx
    change 1 ≤ x at hx
    exact Real.differentiableAt_log (by have : 1 ≤ x := hx; linarith)
  · intro x hx
    change 1 ≤ x at hx
    apply NNReal.coe_le_coe.mp
    change ‖deriv Real.log x‖ ≤ (1 : ℝ)
    rw [Real.deriv_log, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith : 0 ≤ x))]
    exact inv_le_one_of_one_le₀ hx
  · exact convex_Ici _

theorem normalization_lipschitz (a : Application) (ha : a.Valid) :
    ∃ K : ℝ≥0, LipschitzWith K (colorNormalization a.k (SUPT.native a.q)
      a.E a.lam (sites a.q a.A) a.nstar) := by
  let q := SUPT.native a.q
  let A := sites a.q a.A
  let w := eta a.k q a.E a.lam
  let S (x : R3) := 1+∑ n ∈ Finset.range (a.nstar+1), w n*cutoff q.geometry A n x^2
  let R : ℝ≥0 := ∑ n ∈ Finset.range (a.nstar+1), ‖w n‖₊*2
  have hA : A.Nonempty := ha.2.2.2.2.2.2.2.1
  have hw (n : ℕ) : 0 ≤ w n := by
    exact mul_nonneg (SFLean.Full.W.F2SAN005.ell_nonneg a.pathJob ha.2.2 n)
      (Real.exp_pos _).le
  have hS (x : R3) : 1 ≤ S x := by
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ => mul_nonneg (hw n) (sq_nonneg _))
  have hLip : LipschitzWith R S := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |S x-S y| ≤ (R : ℝ)*dist x y
    simp only [S, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, R, NNReal.coe_sum,
      NNReal.coe_mul, coe_nnnorm, NNReal.coe_ofNat]
    calc
      _ ≤ ∑ n ∈ Finset.range (a.nstar+1), |w n*cutoff q.geometry A n x^2-
          w n*cutoff q.geometry A n y^2| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.range (a.nstar+1), ‖w n‖*2*dist x y := by
        apply Finset.sum_le_sum
        intro n _
        rw [← mul_sub, abs_mul, ← Real.norm_eq_abs, mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact (cutoff_square_lipschitz q.geometry A hA n).dist_le_mul x y
      _ = _ := (Finset.sum_mul _ _ _).symm
  refine ⟨‖(1/2 : ℝ)‖₊*R, ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist ((1/2 : ℝ)*Real.log (S x)) ((1/2 : ℝ)*Real.log (S y)) ≤ _
  rw [Real.dist_eq, ← mul_sub, abs_mul, ← Real.norm_eq_abs,
    NNReal.coe_mul, coe_nnnorm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (log_lipschitz_on.dist_le_mul (S x) (hS x) (S y) (hS y)).trans (by
    simpa only [NNReal.coe_one, one_mul] using hLip.dist_le_mul x y)

end SFLean.Full.W.AMM19
