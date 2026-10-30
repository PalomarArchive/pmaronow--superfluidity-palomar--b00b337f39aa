module

public import SFLean.Full.Contrib.ACAL.Energy
public import SFLean.W.ACAL23.Counts
public import SFLean.W.THW045.CellEnergy

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.ACAL23

open SFLean.Full.Thermal.Energy

theorem normalized_torus_kinetic_lower (L : OAI.HardSphere.Length)
    (hg : geometryValid (.torus L)) {r : ℝ} (hr : 0 < r) {j : ℕ}
    (u : Jet (.torus L) j) (hu : u ∈ formDomain (.torus L) r j univ true)
    (hnorm : ‖u.1‖ = 1) :
    cubeConstant * r * ((j : ℝ) ^ 2 / L.val ^ 3 - j) ≤ kinetic u := by
  obtain ⟨K, hK, hL⟩ := hg.1
  have hKpos : 0 < K := by omega
  obtain ⟨hint, hcell⟩ := THW045.CellEnergyStatement_holds (.torus L) hg r j
    Finset.univ u hr (bosonicDomain_subset_labelled _ _ _ _ hu)
  have hnormint : Integrable (fun X => ‖u.1 X‖ ^ 2) (configLaw (.torus L) j) :=
    (Lp.memLp u.1).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hexpect : (j : ℝ) ^ 2 / L.val ^ 3 - j ≤
      vectorExpect u (pairCount (.torus L) Finset.univ) := by
    calc
      _ = ∫ X, ((j : ℝ) ^ 2 / L.val ^ 3 - j) * ‖u.1 X‖ ^ 2
          ∂configLaw (.torus L) j := by
        rw [integral_const_mul, ← THW045.norm_sq_eq_integral, hnorm]
        ring
      _ ≤ _ := integral_mono
        (hnormint.const_mul ((j : ℝ) ^ 2 / L.val ^ 3 - j)) hint
        (fun X => mul_le_mul_of_nonneg_right
          (torus_pairCount_lower hKpos L hL X) (sq_nonneg _))
  have hcoeff : 0 ≤ cubeConstant * r := by
    unfold cubeConstant
    positivity
  calc
    _ ≤ cubeConstant * r * vectorExpect u (pairCount (.torus L) Finset.univ) :=
      mul_le_mul_of_nonneg_left hexpect hcoeff
    _ ≤ selectedKinetic Finset.univ u := hcell
    _ = kinetic u := by rw [selectedKinetic, kinetic, Fintype.sum_prod_type]

theorem torus_state_kinetic_lower (L : OAI.HardSphere.Length)
    (hg : geometryValid (.torus L)) {r : ℝ} (hr : 0 < r) {j : ℕ}
    (σ : State (.torus L) j) (hσ : stateValid r univ σ) (hfin : finiteKinetic σ) :
    cubeConstant * r * ((j : ℝ) ^ 2 / L.val ^ 3 - j) ≤ stateKinetic σ := by
  let C : ℝ := cubeConstant * r * ((j : ℝ) ^ 2 / L.val ^ 3 - j)
  have hsum : HasSum (fun k => σ.weight k * C) C := by
    simpa using hσ.2.1.mul_right C
  have hterm (k : ℕ) : σ.weight k * C ≤ σ.weight k * kinetic (σ.vector k) := by
    by_cases hk : σ.weight k = 0
    · simp [hk]
    · have hkpos : 0 < σ.weight k := lt_of_le_of_ne (hσ.1 k) (Ne.symm hk)
      exact mul_le_mul_of_nonneg_left
        (normalized_torus_kinetic_lower L hg hr (σ.vector k)
          (hσ.2.2.1 k hkpos).1 (hσ.2.2.1 k hkpos).2) (hσ.1 k)
  calc
    _ = ∑' k, σ.weight k * C := hsum.tsum_eq.symm
    _ ≤ _ := Summable.tsum_le_tsum hterm hsum.summable hfin

theorem GlobalKineticStatement_holds : SFLean.Full.Contrib.ACAL.GlobalKineticStatement := by
  intro p hp _ L hg σ hσ hfin
  rcases p with ⟨g, N, α, T⟩
  dsimp only at hg
  subst g
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp.2.1)
  have hL : L.val ≠ 0 := ne_of_gt L.property
  have hr : 0 < radius (Parameters.mk (.torus L) N α T) :=
    div_pos hp.2.2.1 hp.2.2.2.2
  calc
    _ = cubeConstant * radius (Parameters.mk (.torus L) N α T) *
        ((N : ℝ) ^ 2 / L.val ^ 3 - N) := by
      simp only [radius, density, size]
      field_simp
    _ ≤ _ := torus_state_kinetic_lower L hp.1 hr σ hσ hfin

end SFLean.Full.W.ACAL23
