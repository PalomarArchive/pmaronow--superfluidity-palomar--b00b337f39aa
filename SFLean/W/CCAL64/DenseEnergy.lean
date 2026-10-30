module

public import SFLean.W.CCAL64.Expectation

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.CCAL64
open SFLean.Full.Contrib.CCAL SFLean.Full.Thermal.Energy

theorem dense_scale (a : ℝ) (ha : 0 < a) :
    a / (Real.rpow a (-(1 / 2) : ℝ)) ^ 3 = Real.rpow a (5 / 2 : ℝ) := by
  change a / (a ^ (-(1 / 2) : ℝ)) ^ (3 : ℕ) = a ^ (5 / 2 : ℝ)
  rw [← Real.rpow_mul_natCast ha.le (-(1 / 2) : ℝ) 3]
  conv_lhs => lhs; rw [← Real.rpow_one a]
  rw [← Real.rpow_sub ha]
  norm_num

theorem DenseEnergyStatement_holds : SFLean.Full.Contrib.CCAL.DenseEnergyStatement := by
  intro hcount hgrid p U hg hp _ha
  rcases p with ⟨g, N, a, T⟩
  change g = .container U at hg
  subst g
  let p : Parameters := ⟨.container U, N, a, T⟩
  change parametersValid p at hp
  intro u hu hn
  let l := Real.rpow a (-(1 / 2) : ℝ)
  have ha : 0 < a := hp.2.2.1
  have hV : 0 < size (.container U) := hp.1.2
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.2.1
  have hD : 0 < density p := hp.2.2.2.2
  have hl : 0 < l := Real.rpow_pos_of_pos ha _
  have hr : 0 < radius p := div_pos ha hD
  obtain ⟨hs, hcard⟩ := hcount U hp.1 l hl
  obtain ⟨hP, henergy⟩ := hgrid U hp.1 (radius p) l hr hl N Finset.univ u hu
  have hexpect := dense_expect_pairs U l (size (.container U)) hl hV hs hcard u hn hP
  let k := cubeConstant * radius p / l ^ 3
  have hk : 0 ≤ k := by
    dsimp [k, cubeConstant]
    positivity
  have hbound := (mul_le_mul_of_nonneg_left hexpect hk).trans henergy
  have hcoef : k * (l ^ 3 / (2 * size (.container U))) = cubeConstant * a / (2 * (N : ℝ)) := by
    dsimp [k, radius, density, p]
    field_simp
  have hscale : k = cubeConstant * Real.rpow a (5 / 2 : ℝ) / density p := by
    dsimp [k, radius]
    rw [show cubeConstant * (a / density p) / l ^ 3 =
      cubeConstant * (a / l ^ 3) / density p by ring]
    rw [dense_scale a ha]
    rfl
  have hkinetic : selectedKinetic Finset.univ u = kinetic u := by
    simp only [selectedKinetic, kinetic, Fintype.sum_prod_type]
  rw [hkinetic, mul_sub, ← mul_assoc, hcoef, hscale] at hbound
  exact hbound

end SFLean.Full.W.CCAL64
