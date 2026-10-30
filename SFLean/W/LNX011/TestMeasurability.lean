module

public import SFLean.Full.NCRI.BridgeNodes
public import SFLean.W.PATH007.AreaBorel

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX011
open SFLean.Full.NCRI

def distanceMap (a b : Time) (z : Path) : C((Icc a b) × (Icc a b), ℝ) :=
  ⟨fun p => dist (z p.1.val) (z p.2.val), by fun_prop⟩

theorem diameter_eq_norm (a b : Time) (z : Path) :
    diameter a b z = ‖distanceMap a b z‖ := by
  have hb : Bornology.IsBounded (z '' Icc a b) :=
    (isCompact_Icc.image z.continuous).isBounded
  unfold diameter
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (norm_nonneg (distanceMap a b z))
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (le_abs_self _).trans
      (ContinuousMap.norm_coe_le_norm (distanceMap a b z) (⟨x, hx⟩, ⟨y, hy⟩))
  · apply (ContinuousMap.norm_le _ Metric.diam_nonneg).mpr
    intro p
    change |dist (z p.1.val) (z p.2.val)| ≤ _
    rw [abs_of_nonneg dist_nonneg]
    exact Metric.dist_le_diam_of_mem hb ⟨_, p.1.property, rfl⟩ ⟨_, p.2.property, rfl⟩

theorem continuous_diameter (a b : Time) : Continuous (diameter a b) := by
  have h : Continuous (distanceMap a b) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Path × ((Icc a b) × (Icc a b)) =>
      dist (p.1 p.2.1.val) (p.1 p.2.2.val))
    fun_prop
  have hn : Continuous (fun z => ‖distanceMap a b z‖) :=
    Continuous.norm (f := distanceMap a b) h
  exact hn.congr (fun z => (diameter_eq_norm a b z).symm)

theorem continuous_meshPath {q : ℕ} (j : Fin q) : Continuous (meshPath j) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path × Time => p.1 (meshTime j p.2))
  unfold meshTime
  fun_prop

theorem measurableSet_regular (s : Spatial) (D α t : ℝ) :
    MeasurableSet {z : Path | regular s D α t z} := by
  unfold regular
  apply MeasurableSet.inter
  · exact measurableSet_setOfPred.mpr (Measurable.forall (fun j =>
      measurableSet_setOfPred.mp (measurableSet_le
        (((continuous_diameter 0 1).comp (continuous_meshPath j)).div_const _).measurable
        measurable_const)))
  · apply MeasurableSet.inter
    · change MeasurableSet {z : Path | _ ≤ s.Creg}
      apply measurableSet_le _ measurable_const
      apply Measurable.const_mul
      apply Finset.measurable_sum
      intro j hj
      exact (measurable_const.add
        (((continuous_diameter 0 1).comp (continuous_meshPath j)).div_const _).measurable).pow_const 3
    · exact (measurableSet_le (continuous_diameter 0 _).measurable measurable_const).inter
        (measurableSet_le (continuous_diameter _ 1).measurable measurable_const)

theorem isClosed_confined (v : Cell) :
    IsClosed {z : Path | ∀ u : Time, dist (z u) (center v) ≤ 10} := by
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro u
  exact isClosed_le ((continuous_eval_const u).dist continuous_const) continuous_const

theorem measurableSet_confinedRegular (s : Spatial) (D α t : ℝ) (v : Cell) :
    MeasurableSet (confinedRegular s D α t v) :=
  (measurableSet_regular s D α t).inter (isClosed_confined v).measurableSet

theorem isClosed_collision (r : ℝ) (c : Path) : IsClosed (collision r c) := by
  have h : IsClosed {p : Path × Time | dist (p.1 p.2) (c p.2) ≤ r} := by
    apply isClosed_le _ continuous_const
    fun_prop
  convert isClosedMap_fst_of_compactSpace _ h using 1
  ext z
  simp only [collision, mem_ofPred_eq, mem_image, Prod.exists]
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨z, u, hu, rfl⟩
  · rintro ⟨w, u, hu, rfl⟩
    exact ⟨u, hu⟩

theorem continuous_particle {N : ℕ} (i : Fin N) :
    Continuous (fun x : ConfigurationPath N => particle x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : ConfigurationPath N × Time => p.1 p.2 i)
  fun_prop

theorem measurable_visits {N : ℕ} (v : Cell) (i : Fin N) :
    Measurable (fun x : ConfigurationPath N => visits v i x) := by
  have hm := (isClosed_collision 12 (ContinuousMap.const Time (center v))).measurableSet.preimage
    (continuous_particle i).measurable
  exact measurableSet_setOfPred.mp hm

theorem measurable_filterCard {A : Type*} [MeasurableSpace A] {ι : Type*} [Fintype ι]
    (p : ι → A → Prop) [∀ i x, Decidable (p i x)] (hp : ∀ i, Measurable (p i)) :
    Measurable (fun x => ((Finset.univ.filter (fun i => p i x)).card : ℝ)) := by
  have he (x : A) : ((Finset.univ.filter (fun i => p i x)).card : ℝ) =
      ∑ i : ι, if p i x then (1 : ℝ) else 0 := by
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [he]
  exact Finset.measurable_sum _ fun i _hi =>
    Measurable.ite (hp i).setOf measurable_const measurable_const

theorem measurableSet_cell (v : Cell) : MeasurableSet (cell v) := by
  apply Measurable.setOf
  apply Measurable.forall
  intro c
  exact measurableSet_setOfPred.mp
    (measurableSet_Ico.preimage (by fun_prop : Measurable (fun x : R3 => x c - (v c : ℝ))))

theorem measurable_closeLabels {N : ℕ} (s : Spatial) (D : ℝ) (v : Cell) (a : Time) :
    Measurable (fun x : ConfigurationPath N => ((closeLabels s D v (x a)).card : ℝ)) := by
  unfold closeLabels
  refine measurable_filterCard
    (fun i (x : ConfigurationPath N) => dist (x a i) (center v) ≤ 5 ∧
      ∃ j : Fin N, j ≠ i ∧ dist (x a i) (x a j) ≤ closeScale s D) ?_
  intro i
  apply Measurable.and
  · exact measurableSet_setOfPred.mp (measurableSet_le
      (by fun_prop : Continuous (fun x : ConfigurationPath N => dist (x a i) (center v))).measurable
      measurable_const)
  · apply Measurable.exists
    intro j
    exact measurable_const.and
      (measurableSet_setOfPred.mp (measurableSet_le
        (by fun_prop : Continuous (fun x : ConfigurationPath N => dist (x a i) (x a j))).measurable
        measurable_const))

theorem measurableSet_certificate (s : Spatial) (H D α t : ℝ) (N : ℕ) (v : Cell) :
    MeasurableSet {x : ConfigurationPath N | certificate s H D α t v x} := by
  have hstart : Measurable (fun x : ConfigurationPath N => ((starters v (x 0)).card : ℝ)) := by
    unfold starters
    apply measurable_filterCard
    intro i
    exact measurableSet_setOfPred.mp
      ((measurableSet_cell v).preimage
        ((by fun_prop : Continuous (fun x : ConfigurationPath N => x 0 i))).measurable)
  have hvis : Measurable (fun x : ConfigurationPath N => ((visitors v x).card : ℝ)) :=
    measurable_filterCard (fun i x => visits v i x) (measurable_visits v)
  have hlong : Measurable (fun x : ConfigurationPath N => ((longVisitors v x).card : ℝ)) := by
    unfold longVisitors
    refine measurable_filterCard
      (fun i (x : ConfigurationPath N) => visits v i x ∧ 1 < diameter 0 1 (particle x i)) ?_
    intro i
    exact (measurable_visits v i).and (measurableSet_setOfPred.mp
      (measurableSet_lt measurable_const
        ((continuous_diameter 0 1).comp (continuous_particle i)).measurable))
  have hreg : Measurable (fun x : ConfigurationPath N =>
      ∀ i, visits v i x → regular s D α t (particle x i)) := by
    apply Measurable.forall
    intro i
    exact (measurable_visits v i).imp (measurableSet_setOfPred.mp
      ((measurableSet_regular s D α t).preimage (continuous_particle i).measurable))
  exact (measurableSet_le measurable_const hstart).inter
    ((measurableSet_lt (measurable_closeLabels s D v 0) measurable_const).inter
      ((measurableSet_lt (measurable_closeLabels s D v 1) measurable_const).inter
        ((measurableSet_le hvis measurable_const).inter
          (hreg.setOf.inter (measurableSet_lt hlong measurable_const)))))

theorem TestMeasurabilityStatement_holds : SFLean.Full.NCRI.TestMeasurabilityStatement := by
  intro s H D α t _hs _hD _hα _ht
  refine ⟨?_, measurableSet_confinedRegular s D α t,
    fun c => (isClosed_collision (α/D) c).measurableSet,
    measurableSet_certificate s H D α t⟩
  intro z
  exact (by fun_prop : Measurable (fun v : R3 => v 2)).comp
    (SFLean.Full.W.PATH007.AreaBorelStatement_holds z).1

end SFLean.Full.W.LNX011
