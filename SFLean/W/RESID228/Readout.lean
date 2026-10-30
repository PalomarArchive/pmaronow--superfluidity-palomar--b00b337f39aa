module

public import SFLean.Full.Contrib.RESID228.Slices
public import SFLean.W.RESID12.PhysicalPair
public import SFLean.W.RESID12.Zero
public import SFLean.W.ACAL20.EnergyTransport
public import SFLean.W.AFD26.CovarianceDomain

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID228
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071 SFLean.Full.W.AFD27
open SFLean.Full.Contrib.RESID228
open SFLean.Full.W.RESID12

theorem ContainerSectorKineticReadoutStatement_of_slicedColorForm
    (hform : ContainerSlicedColorFormStatement) :
    SFLean.Full.Contrib.RESID2.ContainerSectorKineticReadoutStatement := by
  intro p hp hcontainer J O m σ l hm hσ hk hl hv j
  let g := p.geometry
  let r := radius p
  let hi := Nat.le_of_lt_succ j.isLt
  let v := fun n => colorJet hm (firstLabels J j.val) (σ.vector n)
  have hscalar : Summable (fun n => σ.weight n * ‖(v n).1‖ ^ 2) :=
    weighted_scalar_summable hσ (colorMultiplier hm (firstLabels J j.val))
  have hkin : Summable (fun n => σ.weight n * kinetic (v n)) :=
    weighted_color_summable hm hσ hk (firstLabels J j.val)
  have hleft := selected_summable (leftDirection hi) σ.weight v hσ.1 hkin (leftKinetic_le hi)
  have hright := selected_summable (rightDirection hi) σ.weight v hσ.1 hkin (rightKinetic_le hi)
  have hD (n : ℕ) (hn : 0 < σ.weight n) :=
    hform p hp hcontainer J j.val hi O m hm (σ.vector n) (hσ.2.2.1 n hn).1
  by_cases hj : 0 < l.weight j
  · let c := (Nat.choose J j.val : ℝ) / l.weight j
    let w := fun n => c * σ.weight n
    have hc : 0 < c := div_pos (choose_pos j) hj
    have hw (n : ℕ) : 0 ≤ w n := mul_nonneg hc.le (hσ.1 n)
    have hsw : Summable (fun n => w n * ‖(v n).1‖ ^ 2) := by
      simpa only [w, mul_assoc] using hscalar.mul_left c
    have hlw : Summable (fun n => w n * ∑ p, ‖(v n).2 (leftDirection hi p)‖ ^ 2) := by
      simpa only [w, mul_assoc] using hleft.mul_left c
    have hrw : Summable (fun n => w n * ∑ p, ‖(v n).2 (rightDirection hi p)‖ ^ 2) := by
      simpa only [w, mul_assoc] using hright.mul_left c
    have hsource (n : ℕ) (hn : 0 < w n) : 0 < σ.weight n :=
      pos_of_mul_pos_right hn hc.le
    have hmass : (∑' n, w n * ‖(v n).1‖ ^ 2) = 1 := by
      simp only [w, mul_assoc, tsum_mul_left]
      have hm := sector_mass hσ hm hl j
      change (Nat.choose J j.val : ℝ) * (∑' n, σ.weight n * ‖(v n).1‖ ^ 2) = _ at hm
      dsimp only [c]
      rw [div_mul_eq_mul_div, hm, div_self hj.ne']
    have hml := coordinateEnsemble_memLp (leftCoordinates_preserving g hi)
      (leftCoordinates_embedding hi) (leftDirection hi) w v hw hsw hlw
    have hmr := coordinateEnsemble_memLp (rightCoordinates_preserving g hi)
      (rightCoordinates_embedding hi) (rightDirection hi) w v hw hsw hrw
    have hfl := coordinateEnsemble_mem_form (leftCoordinates_preserving g hi)
      (leftDirection hi) w v hw r (fun n hn => (hD n (hsource n hn)).1)
    have hfr := coordinateEnsemble_mem_form (rightCoordinates_preserving g hi)
      (rightDirection hi) w v hw r (fun n hn => (hD n (hsource n hn)).2)
    have hmassl : (∫ z, ‖(coordinateEnsemble (leftCoordinates hi) (leftDirection hi) w v z).1‖ ^ 2
        ∂Measure.count.prod (configLaw g (J-j.val))) = 1 := by
      rw [coordinateEnsemble_scalar_integral (leftCoordinates_preserving g hi)
        (leftCoordinates_embedding hi) (leftDirection hi) w v hw hsw, hmass]
    have hmassr : (∫ z, ‖(coordinateEnsemble (rightCoordinates hi) (rightDirection hi) w v z).1‖ ^ 2
        ∂Measure.count.prod (configLaw g j.val)) = 1 := by
      rw [coordinateEnsemble_scalar_integral (rightCoordinates_preserving g hi)
        (rightCoordinates_embedding hi) (rightDirection hi) w v hw hsw, hmass]
    have hpair := hl.2 j hj
    have hvalid := hv.2.2 j hj
    have hpl := color_marginal_pair hm hσ j.val
      (leftCoordinates_preserving g hi) (leftCoordinates_embedding hi) (leftDirection hi) hj
      (THW025.stateValid_spectralStateValid hvalid.1)
      (by
        filter_upwards [hpair.1] with X hX
        filter_upwards [hX] with Y hY
        exact hY.2)
    have hpr := color_marginal_pair hm hσ j.val
      (rightCoordinates_preserving g hi) (rightCoordinates_embedding hi) (rightDirection hi) hj
      (THW025.stateValid_spectralStateValid hvalid.2.2.2.1)
      (by
        filter_upwards [hpair.2] with X hX
        filter_upwards [hX] with Y hY
        exact hY.2)
    have hvl := AFD26.stateValid_region_mono (subset_univ O) hvalid.1
    have hvr := hvalid.2.2.2.1
    have hel := (ACAL20.covariance_kinetic hp.1 hml hfl hmassl hvl hpl).2
    have her := (ACAL20.covariance_kinetic hp.1 hmr hfr hmassr hvr hpr).2
    rw [hel, her,
      coordinateEnsemble_kinetic_integral (leftCoordinates_preserving g hi)
        (leftCoordinates_embedding hi) (leftDirection hi) w v hw hlw,
      coordinateEnsemble_kinetic_integral (rightCoordinates_preserving g hi)
        (rightCoordinates_embedding hi) (rightDirection hi) w v hw hrw,
      ← hlw.tsum_add hrw]
    have he (n : ℕ) :
        w n * (∑ p, ‖(v n).2 (leftDirection hi p)‖ ^ 2) +
          w n * (∑ p, ‖(v n).2 (rightDirection hi p)‖ ^ 2) = w n * kinetic (v n) := by
      rw [← mul_add, directions_split hi]
    simp_rw [he, w, mul_assoc, tsum_mul_left]
    dsimp only [c]
    rw [← mul_assoc, mul_div_cancel₀ _ hj.ne']
  · have hj0 : l.weight j = 0 := le_antisymm (le_of_not_gt hj) (hv.1 j)
    have hz (n : ℕ) : σ.weight n * kinetic (v n) = 0 := by
      by_cases hn : 0 < σ.weight n
      · have hs := sector_mass_zero hσ hm hl j hj0 n hn
        have he := kinetic_zero_of_slices hp.1 hi r (v n) hs (hD n hn).1 (hD n hn).2
        rw [he, mul_zero]
      · rw [le_antisymm (le_of_not_gt hn) (hσ.1 n), zero_mul]
    change l.weight j * _ = (Nat.choose J j.val : ℝ) * ∑' n, σ.weight n * kinetic (v n)
    simp only [hj0, hz, tsum_zero, mul_zero, zero_mul]

end SFLean.Full.W.RESID228
