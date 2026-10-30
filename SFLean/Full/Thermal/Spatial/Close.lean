module

public import SFLean.Full.Thermal.Spatial.Filling
public import OAI.Analysis.HardSphere.Allocation.NormalizedNearestSeparated

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.Thermal.Spatial
open Energy

def spatialCutoff (d : ℝ) : ℝ := max 0 (min 1 (6-d)) ^ 2

def neighborCutoff (d : ℝ) : ℝ := max 0 (min 1 (2-d)) ^ 2

def nearestFactor {j : ℕ} (g : Geometry) (s : ℝ) (X : Config j) (i : Fin j) : ℝ :=
  sSup (insert 0 (Set.range (fun k : {k : Fin j // k ≠ i} =>
    neighborCutoff (distance g (X i) (X k.val) / s))))

def closeEnlargement {j : ℕ} (g : Geometry) (A : Finset Site) (s : ℝ) (X : Config j) : ℝ :=
  if A = ∅ then 0 else ∑ i, spatialCutoff (distanceTo g A (X i)) * nearestFactor g s X i

def NearestIncomingStatement (C : ℕ) : Prop :=
  ∀ g, geometryValid g → ∀ r j, 0 < r → ∀ X ∈ allowed g r j univ,
    ∀ ν : Fin j → Fin j,
    (∀ i, ν i ≠ i ∧
      ∀ k, k ≠ i → distance g (X i) (X (ν i)) ≤ distance g (X i) (X k)) →
    ∀ k, (Finset.univ.filter (fun i => ν i = k ∧ distance g (X i) (X k) < 1)).card ≤ C

def CloseComparisonStatement (p : Parameters) (b C0 : ℝ) : Prop :=
  ∀ A : Finset Site, sitesValid p.geometry A → ∀ X : Config p.N,
    0 ≤ closeEnlargement p.geometry A (scale p b) X ∧
    closeEnlargement p.geometry A (scale p b) X ≤ localizedClose p.geometry A (scale p b) X ∧
    (∑ v ∈ A, (closeCount p.geometry v (scale p b) X : ℝ)) ≤
      C0*closeEnlargement p.geometry A (scale p b) X

def CloseGradientStatement (p : Parameters) (b C : ℝ) : Prop :=
  ∀ A : Finset Site, sitesValid p.geometry A →
    multiplierValid p.geometry p.N (closeEnlargement p.geometry A (scale p b)) ∧
    (∀ᵐ X ∂configLaw p.geometry p.N,
      DifferentiableAt ℝ (closeEnlargement p.geometry A (scale p b)) X ∧
      gradientSq (closeEnlargement p.geometry A (scale p b)) X ≤
        C / (scale p b)^2 * closeEnlargement p.geometry A (scale p b) X)

def tiltedMean (p : Parameters) (d : ThermalData p.geometry)
    (Q : Config p.N → ℝ) (lambda : ℝ) : ℝ :=
  (∫ X, Q X * Real.exp (2*lambda*Q X) ∂equilibriumLaw p d) /
    (∫ X, Real.exp (2*lambda*Q X) ∂equilibriumLaw p d)

def CloseTiltExpectationStatement (p : Parameters) (d : ThermalData p.geometry)
    (b B : ℝ) : Prop :=
  ∀ A : Finset Site, A.Nonempty → sitesValid p.geometry A → ∀ lambda ∈ Icc 0 (scale p b),
    Integrable (fun X => Real.exp (2*lambda*closeEnlargement p.geometry A (scale p b) X))
      (equilibriumLaw p d) ∧
    0 < (∫ X, Real.exp (2*lambda*closeEnlargement p.geometry A (scale p b) X) ∂equilibriumLaw p d) ∧
    Integrable (fun X => closeEnlargement p.geometry A (scale p b) X *
      Real.exp (2*lambda*closeEnlargement p.geometry A (scale p b) X)) (equilibriumLaw p d) ∧
    tiltedMean p d (closeEnlargement p.geometry A (scale p b)) lambda ≤
      B*b^3*density p*(A.card : ℝ)

def CloseMomentStatement (p : Parameters) (d : ThermalData p.geometry)
    (b B : ℝ) (A : Finset Site) : Prop :=
  exponentialMoment (equilibriumLaw p d) (closeEnlargement p.geometry A (scale p b)) (2*scale p b) ≤
    ENNReal.ofReal (Real.exp (B*scale p b*b^3*density p*(A.card : ℝ)))

def CloseTailStatement (p : Parameters) (d : ThermalData p.geometry) (theta b c : ℝ) : Prop :=
  ∀ A : Finset Site, sitesValid p.geometry A → closeTail p d theta b c A

theorem scale_mul_density (p : Parameters) (b : ℝ) (hD : 0 < density p) :
    scale p b*density p = b*Real.rpow (density p) (2/3 : ℝ) := by
  unfold scale
  simp only [Real.rpow_eq_pow]
  rw [mul_assoc, ← Real.rpow_add_one (ne_of_gt hD)]
  norm_num

theorem closeTail_from_moment (p : Parameters) (d : ThermalData p.geometry)
    (A : Finset Site) (theta b B C0 : ℝ) (hD : 0 < density p) (hb : 0 < b) (hC0 : 0 < C0)
    (hsmall : B*b^3 ≤ theta/C0) (hgeom : CloseComparisonStatement p b C0)
    (hA : sitesValid p.geometry A)
    (hQ : Measurable (closeEnlargement (j:=p.N) p.geometry A (scale p b)))
    (hM : CloseMomentStatement p d b B A) : closeTail p d theta b C0⁻¹ A := by
  have hs : 0 ≤ scale p b := mul_nonneg hb.le (Real.rpow_nonneg hD.le _)
  have hevent : ∀ X ∈ closeEvent p theta b A,
      0 ≤ (2*scale p b)*(closeEnlargement p.geometry A (scale p b) X -
        theta*density p*(A.card : ℝ)/C0) := by
    intro X hX
    have hcount : theta*density p*(A.card : ℝ) ≤
        ∑ v ∈ A, (closeCount p.geometry v (scale p b) X : ℝ) := by
      calc
        _ = ∑ v ∈ A, theta*density p := by simp; ring
        _ ≤ _ := Finset.sum_le_sum (fun v hv => hX v hv)
    have hm := (hgeom A hA X).2.2
    have hq : theta*density p*(A.card : ℝ)/C0 ≤
        closeEnlargement p.geometry A (scale p b) X := by
      apply (div_le_iff₀ hC0).2
      nlinarith
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hq)
  have h := exponentialMarkov (Config p.N) (equilibriumLaw p d)
    (closeEnlargement p.geometry A (scale p b)) hQ (closeEvent p theta b A) (2*scale p b)
    (theta*density p*(A.card : ℝ)/C0) (B*scale p b*b^3*density p*(A.card : ℝ)) hevent hM
  have hmul := mul_le_mul_of_nonneg_right hsmall
    (show 0 ≤ scale p b*density p*(A.card : ℝ) by positivity)
  have hexp : B*scale p b*b^3*density p*(A.card : ℝ) -
      2*scale p b*(theta*density p*(A.card : ℝ)/C0) ≤
      -(theta/C0)*scale p b*density p*(A.card : ℝ) := by
    convert (sub_le_sub_right hmul (2*(theta/C0)*(scale p b*density p*(A.card : ℝ)))) using 1 <;> ring
  have hscale := scale_mul_density p b hD
  unfold closeTail
  refine h.trans ((ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hexp)).trans_eq ?_)
  congr 2
  calc
    -(theta/C0)*scale p b*density p*(A.card : ℝ) =
        -(theta/C0)*(scale p b*density p)*(A.card : ℝ) := by ring
    _ = -(theta/C0)*(b*Real.rpow (density p) (2/3 : ℝ))*(A.card : ℝ) := by rw [hscale]
    _ = _ := by ring

end SFLean.Full.Thermal.Spatial
