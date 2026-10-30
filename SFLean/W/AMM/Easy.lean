module

public import SFLean.Full.Contrib.AMM.TraceLeaves
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Classical MeasureTheory Set
open scoped ENNReal BigOperators Topology
namespace SFLean.Full.W.AMM
open SFLean.Full.Contrib.AMM
open SFLean.Full.Contrib
open SFLean.Full.Thermal.Slab

theorem sites_card (q : SUPT.Job) (A : Finset (Fin 3 → Fin q.K.val)) :
    (sites q A).card = A.card := Finset.card_map _

theorem sites_nonempty (q : SUPT.Job) (A : Finset (Fin 3 → Fin q.K.val)) :
    (sites q A).Nonempty ↔ A.Nonempty := Finset.map_nonempty

theorem sites_lattice (q : SUPT.Job) (A : Finset (Fin 3 → Fin q.K.val)) :
    latticeSet (SUPT.native q).geometry (sites q A) := by
  intro v hv c
  obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hv
  exact ⟨by change (0:ℤ) ≤ ((w c).val:ℤ); positivity, by
    change ((w c).val : ℝ) < (q.K.val : ℝ)
    exact_mod_cast (w c).isLt⟩

theorem spatial_ranges {s : SFLean.Full.Challenge.V2.Stiffness.SpatialData}
    (hs : SUPT.GoodSpatial s) : spatialRanges (SUPT.spatial s) :=
  ⟨hs.1.1.1, hs.1.1.2.1, hs.1.1.2.2.2.1, hs.1.1.2.2.2.2.1,
    hs.1.1.2.2.2.2.2.1, hs.1.1.2.2.2.2.2.2.1, hs.1.2.2⟩

theorem projected_measurable (q : SUPT.Job) : Measurable (projected q) := by
  apply Continuous.measurable
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path q.N × SFLean.Full.Defs.Paths.Time =>
    fun i c => ((p.1 p.2 i c : ℝ) : AddCircle (SUPT.length q).val))
  fun_prop

theorem native_common (a : Application) (ha : a.Valid) :
    purifiedPaths (SUPT.native a.q) = commonPaths (SUPT.native a.q) :=
  SFLean.Full.W.F2SAN006.purifiedPaths_eq_commonPaths _ ha.2.2.2.1 isOpen_univ

theorem GapSummabilityStatement_holds : SFLean.Full.Contrib.AMM.GapSummabilityStatement := by
  intro q hq k _
  have ht : 0 < q.T := hq.2.2.2.2.2.1
  have hd : 0 < delta q := by unfold delta; linarith [hq.2.2.2.2.2.2.1]
  let r : ℝ := (2*delta q*q.T)⁻¹
  have hr : 0 < r := inv_pos.mpr (by positivity)
  have h := (summable_nat_add_iff 1).mpr (Real.summable_pow_mul_exp_neg_nat_mul 3 hr)
  have he : Summable (fun n : ℕ => ((n:ℝ)+1)^3*Real.exp (-r*((n:ℝ)+1))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using h
  convert he.mul_left (Real.exp (r*(1-k.m0))) using 1
  ext n
  rw [mul_left_comm, ← Real.exp_add]
  congr 1
  dsimp [r]
  ring

theorem StatisticDictionaryStatement_holds :
    SFLean.Full.Contrib.AMM.StatisticDictionaryStatement := by
  intro hd hr s hs q hq hscale E A x
  have he (i : Fin q.N) :
      SUPT.pathEvent s q E (SFLean.Full.Challenge.V2.Stiffness.Paths.particlePath q.N (SUPT.length q)
        (projected q x) i) ↔ pathEvent (SUPT.spatial s) (SUPT.native q) E (particle x i) := by
    cases E with
    | all => rfl
    | diameter => exact Iff.of_eq (congrArg (1 < ·) (hd q (particle x i)))
    | irregular => exact not_congr (hr s hs q hq hscale (particle x i))
  have hv (v : Fin 3 → Fin q.K.val) (i : Fin q.N) :
      SFLean.Full.Challenge.V2.Stiffness.Thermal.visits (SUPT.length q)
        (SFLean.Full.Challenge.V2.Stiffness.Thermal.cellCenter (SUPT.length q) v)
        i (projected q x) ↔ visits (SUPT.native q).geometry (siteEmbedding q v) (particle x i) := by
    rfl
  simp only [SUPT.statistic, SUPT.markedCount, markedStatistic, visitsTo,
    Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  dsimp only [SUPT.native] at *
  simp_rw [he, hv]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [sites, Finset.sum_map]
  split_ifs with h
  · simp [h]
  · simp [h]

end SFLean.Full.W.AMM
