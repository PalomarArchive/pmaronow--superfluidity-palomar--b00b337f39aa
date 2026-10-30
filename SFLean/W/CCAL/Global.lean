module

public import SFLean.Full.Contrib.CCAL.Global
public import SFLean.W.THX010.Poincare

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.CCAL
open SFLean.Full.Contrib.CCAL
open SFLean.Full.Contrib
open SFLean.Full.Thermal.Energy

theorem dense_sparse_algebra (c a D n m K : ℝ)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (ha : 0 ≤ a) (hD : 0 < D) (hn : 0 < n)
    (hm : m ≤ n) (hs : a*(n-m) ≤ K)
    (hd : c*a/(2*n)*m^2 - c*Real.rpow a (5/2 : ℝ)/D*m ≤ K) :
    (3*c/16*a - c/2*Real.rpow a (5/2 : ℝ)/D)*n ≤ K := by
  let A := c*a/(2*n)
  let E := c*Real.rpow a (5/2 : ℝ)/D
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hAn : A*n = c*a/2 := by dsimp [A]; field_simp
  have hcoef : A*n ≤ a := by rw [hAn]; nlinarith [mul_le_mul_of_nonneg_right hc1 ha]
  have hs' : A*n*(n-m) ≤ K :=
    (mul_le_mul_of_nonneg_right hcoef (sub_nonneg.mpr hm)).trans hs
  have hpoly : 3/4*n^2 ≤ m^2+n*(n-m) := by nlinarith [sq_nonneg (m-n/2)]
  have hp := mul_le_mul_of_nonneg_left hpoly hA
  have herror := mul_le_mul_of_nonneg_left hm hE
  have hid : A*(3/4*n^2) = 3*c/8*a*n := by dsimp [A]; field_simp; ring
  have hd' : A*m^2-E*m ≤ K := hd
  have ht : 3*c/16*a*n-E/2*n ≤ K := by nlinarith [hp, herror, hid]
  convert ht using 1
  dsimp [E]
  ring

theorem VolumeKineticVectorStatement_holds : CCAL.VolumeKineticVectorStatement := by
  intro hsparse hdense hcount hgrid p U hg hp ha u hu hn
  obtain ⟨_, _, hmN, hs⟩ := hsparse SFLean.Full.W.THX010.SparseCubePoincareStatement_holds
    p U hg hp ha u hu hn
  have hd := hdense hcount hgrid p U hg hp ha u hu hn
  have hroot : 1 ≤ Real.sqrt 3 := by
    exact (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hc : 0 ≤ cubeConstant := by unfold cubeConstant; positivity
  have hc1 : cubeConstant ≤ 1 := by
    unfold cubeConstant
    apply (div_le_one (by positivity : 0 < 64*Real.sqrt 3)).mpr
    linarith
  have hh := dense_sparse_algebra cubeConstant p.alpha (density p) (p.N : ℝ)
    (denseMean p U u) (kinetic u) hc hc1 hp.2.2.1.le hp.2.2.2.2
    (by exact_mod_cast hp.2.1) hmN hs hd
  simpa only [globalCoefficient, hg] using hh

theorem GlobalKineticStatement_holds : CCAL.GlobalKineticStatement := by
  intro hvector p U _ hp ha U' hg sigma hs hk
  let C := globalCoefficient p*(p.N : ℝ)
  have hsum : HasSum (fun k => sigma.weight k*C) C := by
    simpa using hs.2.1.mul_right C
  have ht : ∀ k, sigma.weight k*C ≤ sigma.weight k*kinetic (sigma.vector k) := by
    intro k
    by_cases h0 : sigma.weight k = 0
    · simp [h0]
    · have hpw : 0 < sigma.weight k := lt_of_le_of_ne (hs.1 k) (Ne.symm h0)
      obtain ⟨hu, hn⟩ := hs.2.2.1 k hpw
      exact mul_le_mul_of_nonneg_left
        (hvector p U' hg hp ha (sigma.vector k)
          (bosonicDomain_subset_labelled _ _ _ _ hu) hn) (hs.1 k)
  have hh := hasSum_le ht hsum hk.hasSum
  simpa only [C, globalCoefficient, hg, stateKinetic] using hh

end SFLean.Full.W.CCAL
