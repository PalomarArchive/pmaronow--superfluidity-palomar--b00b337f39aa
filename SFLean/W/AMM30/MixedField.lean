module

public import SFLean.W.AMM30.ColorBlocks

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Classical MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.AMM30
open SFLean.Full.Contrib SFLean.Full.Contrib.AMM SFLean.Full.Contrib.AMM30
open SFLean.Full.Thermal.Slab
open SFLean.Full.Thermal.Sandwich (kineticCoefficient colorAllowed)
open SFLean.Full.Defs.Paths (R3 Time Start)
open SFLean.Full.W.F2SAN005 (assemblePaths)

theorem mixed_integrand_blocks (a : Application) (W : R3 → ℝ)
    (hW : boundedField (SUPT.native a.q).geometry W)
    (o : Fin (a.nstar+1) → Fin (a.q.N+1)) (ho : occupationTotal a o ≤ a.q.N)
    (w : Fin a.q.N → Path 1) :
    ({w : Fin a.q.N → Path 1 | ∀ t : Time,
      (fun i => canonical (SUPT.native a.q).geometry (w i t 0)) ∈
        colorAllowed a.pathJob.geometry (occupationAssignment a o)}.indicator
      (fun w => pathFieldWeight W (beta (SUPT.native a.q)) (assemblePaths a.q.N w)) w) =
      ∏ c : Option (Fin (a.nstar+1)), blockPathFactor a W o c
        (fun j => w (blockEquiv a o ho ⟨c,j⟩)) := by
  by_cases hs : ∀ c : Option (Fin (a.nstar+1)),
      (fun j => w (blockEquiv a o ho ⟨c,j⟩)) ∈ blockSurvival a o c
  · have hmem : w ∈ {w : Fin a.q.N → Path 1 | ∀ t : Time,
        (fun i => canonical (SUPT.native a.q).geometry (w i t 0)) ∈
          colorAllowed a.pathJob.geometry (occupationAssignment a o)} :=
      (colorSurvival_blocks a o ho w).mpr hs
    rw [indicator_of_mem hmem, pathFieldWeight_assemble _ W hW]
    calc
      _ = ∏ c : Option (Fin (a.nstar+1)), ∏ j,
          pathFieldWeight W (beta (SUPT.native a.q)) (w (blockEquiv a o ho ⟨c,j⟩)) := by
        simpa only [Fintype.prod_sigma] using
          ((blockEquiv a o ho).prod_comp
            (fun i => pathFieldWeight W (beta (SUPT.native a.q)) (w i))).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro c _
        exact (indicator_of_mem (hs c)
          (fun v => ∏ j, pathFieldWeight W (beta (SUPT.native a.q)) (v j))).symm
  · have hmem : w ∉ {w : Fin a.q.N → Path 1 | ∀ t : Time,
        (fun i => canonical (SUPT.native a.q).geometry (w i t 0)) ∈
          colorAllowed a.pathJob.geometry (occupationAssignment a o)} :=
      fun hw => hs ((colorSurvival_blocks a o ho w).mp hw)
    rw [indicator_of_notMem hmem]
    obtain ⟨c, hc⟩ := not_forall.mp hs
    exact (Finset.prod_eq_zero (Finset.mem_univ c) (indicator_of_notMem hc _)).symm

theorem MixedFieldSpeciesStatement_holds : MixedFieldSpeciesStatement := by
  intro a ha W hW o ho X Y
  let μ (i : Fin a.q.N) : Measure (Path 1) :=
    freeBridge (SUPT.native a.q).geometry 1
      (kineticCoefficient 3 (occupationAssignment a o) i*beta (SUPT.native a.q))
      (fun _ => X i) (fun _ => Y i)
  have (i : Fin a.q.N) : IsFiniteMeasure (μ i) :=
    SFLean.Full.W.F2SAN005.freeBridge_finite _ _ _ _ _
  have hS : MeasurableSet {w : Fin a.q.N → Path 1 | ∀ t : Time,
      (fun i => canonical (SUPT.native a.q).geometry (w i t 0)) ∈
        colorAllowed a.pathJob.geometry (occupationAssignment a o)} :=
    SFLean.Full.W.F2SAN005.measurable_colorSurvival a.pathJob ha.2.2 (occupationAssignment a o)
  have hi : (∫⁻ w in {w : Fin a.q.N → Path 1 | ∀ t : Time,
        (fun i => canonical (SUPT.native a.q).geometry (w i t 0)) ∈
          colorAllowed a.pathJob.geometry (occupationAssignment a o)},
        pathFieldWeight W (beta (SUPT.native a.q)) (assemblePaths a.q.N w) ∂Measure.pi μ) =
      ∏ c : Option (Fin (a.nstar+1)), ∫⁻ w, blockPathFactor a W o c w
        ∂Measure.pi (fun j => μ (blockEquiv a o ho ⟨c,j⟩)) := by
    rw [← lintegral_indicator hS]
    simp_rw [mixed_integrand_blocks a W hW o ho]
    exact lintegral_block_product (blockSize a o) (blockEquiv a o ho) μ
      (blockPathFactor a W o) (measurable_blockPathFactor a ha W hW o)
  change ENNReal.ofReal (Real.exp (-beta (SUPT.native a.q)*
    SFLean.Full.Thermal.Sandwich.sectorGap a.pathJob.geometry (occupationAssignment a o))) *
      (∫⁻ w in {w : Fin a.q.N → Path 1 | ∀ t : Time,
        (fun i => canonical (SUPT.native a.q).geometry (w i t 0)) ∈
          colorAllowed a.pathJob.geometry (occupationAssignment a o)},
        pathFieldWeight W (beta (SUPT.native a.q)) (assemblePaths a.q.N w) ∂Measure.pi μ) = _
  rw [hi, speciesGap_product a o ho, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro c _
  cases c with
  | none =>
    have hm : (fun j => μ (blockEquiv a o ho ⟨none,j⟩)) =
        (fun j => freeBridge (SUPT.native a.q).geometry 1 (beta (SUPT.native a.q))
          (fun _ => splitStart a o ho X none j) (fun _ => splitStart a o ho Y none j)) := by
      funext j
      simp only [μ, kineticCoefficient, blockIndex_color, one_mul, splitStart]
    rw [hm]
    change 1 * _ = _
    rw [one_mul]
    exact original_factor_integral a ha W hW o (splitStart a o ho X none) (splitStart a o ho Y none)
  | some n =>
    have hm : (fun j => μ (blockEquiv a o ho ⟨some n,j⟩)) =
        (fun j => freeBridge (SUPT.native a.q).geometry 1 (3*beta (SUPT.native a.q))
          (fun _ => splitStart a o ho X (some n) j) (fun _ => splitStart a o ho Y (some n) j)) := by
      funext j
      simp only [μ, kineticCoefficient, blockIndex_color, splitStart]
    rw [hm]
    change _ * _ = _ * _
    congr 1
    exact marked_factor_integral a ha W hW o n (splitStart a o ho X (some n))
      (splitStart a o ho Y (some n))

end SFLean.Full.W.AMM30
