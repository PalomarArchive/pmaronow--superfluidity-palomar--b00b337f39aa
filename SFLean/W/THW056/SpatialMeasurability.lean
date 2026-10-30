module

public import SFLean.Full.Thermal.Spatial.Definitions
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped BigOperators Topology

namespace SFLean.Full.W.THW056

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

theorem continuous_distance (g : Geometry) :
    Continuous (fun xy : Point × Point => distance g xy.1 xy.2) := by
  cases g with
  | torus L =>
    unfold distance OAI.HardSphere.torusDistance
    fun_prop
  | container U =>
    unfold distance
    fun_prop

theorem measurable_distanceTo (g : Geometry) (A : Finset Site) :
    Measurable (distanceTo g A) := by
  unfold distanceTo
  split_ifs with hA
  · exact measurable_const
  · have hm : Measurable (fun x : Point =>
        sInf ((fun v => distance g x (sitePoint v)) '' (A : Set Site))) :=
        Measurable.sInf A.countable_toSet (fun v _ =>
          ((continuous_distance g).comp (continuous_id.prodMk continuous_const)).measurable)
    simpa only [Set.image, Finset.mem_coe, eq_comm] using hm

theorem measurable_cellIndex (g : Geometry) : Measurable (cellIndex g) := by
  cases g with
  | torus L =>
    apply Measurable.of_eval
    intro c
    exact (measurable_of_countable (fun z : ℤ => z % ⌊L.val⌋)).comp
      (((measurable_pi_apply c : Measurable (fun x : Point => x c)).add_const
        (1/2 : ℝ)).floor)
  | container U =>
    apply Measurable.of_eval
    intro c
    exact ((measurable_pi_apply c : Measurable (fun x : Point => x c)).add_const
      (1/2 : ℝ)).floor

theorem measurable_filter_card {α ι : Type*} [MeasurableSpace α]
    (I : Finset ι) (P : ι → α → Prop) [∀ i x, Decidable (P i x)]
    (hP : ∀ i ∈ I, MeasurableSet {x | P i x}) :
    Measurable (fun x => (I.filter (fun i => P i x)).card) := by
  simp only [Finset.card_filter]
  apply Finset.measurable_sum
  intro i hi
  exact Measurable.ite (hP i hi) measurable_const measurable_const

theorem measurable_cellCount {j : ℕ} (g : Geometry) (I : Finset (Fin j)) (v : Site) :
    Measurable (cellCount g I v) := by
  unfold cellCount
  refine measurable_filter_card I (fun i (X : Config j) => cellIndex g (X i) = v) ?_
  intro i hi
  exact measurableSet_eq_fun ((measurable_cellIndex g).comp (measurable_pi_apply i))
    measurable_const

theorem measurable_weightedCount {j : ℕ} (g : Geometry) (A : Finset Site) :
    Measurable (weightedCount (j := j) g A) := by
  unfold weightedCount
  split_ifs with hA
  · exact measurable_const
  · apply Finset.measurable_sum
    intro i hi
    exact ((measurable_distanceTo g A).comp (measurable_pi_apply i)).neg.exp

theorem measurable_cellTotal {j : ℕ} (g : Geometry) (A : Finset Site) :
    Measurable (cellTotal (j := j) g A) := by
  unfold cellTotal
  apply Finset.measurable_sum
  intro v hv
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
    (measurable_cellCount g Finset.univ v)

theorem measurableSet_has_close_neighbor {j : ℕ} (g : Geometry) (i : Fin j) (s : ℝ) :
    MeasurableSet {X : Config j | ∃ k : Fin j, k ≠ i ∧ distance g (X i) (X k) ≤ s} := by
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  have hd : Measurable (fun X : Config j => distance g (X i) (X k)) :=
    ((continuous_distance g).comp
      ((show Continuous (fun X : Config j => X i) from continuous_apply i).prodMk
        (show Continuous (fun X : Config j => X k) from continuous_apply k))).measurable
  exact (MeasurableSet.const (k ≠ i)).inter (measurableSet_le hd measurable_const)

theorem measurable_localizedClose {j : ℕ} (g : Geometry) (A : Finset Site) (s : ℝ) :
    Measurable (localizedClose (j := j) g A s) := by
  unfold localizedClose
  apply (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
  refine measurable_filter_card Finset.univ
    (fun i (X : Config j) => distanceTo g A (X i) ≤ 6 ∧
      ∃ k : Fin j, k ≠ i ∧ distance g (X i) (X k) ≤ 2*s) ?_
  intro i hi
  exact (measurableSet_le ((measurable_distanceTo g A).comp
    (measurable_pi_apply i)) measurable_const).inter
      (measurableSet_has_close_neighbor g i (2*s))

theorem measurable_closeCount {j : ℕ} (g : Geometry) (v : Site) (s : ℝ) :
    Measurable (closeCount (j := j) g v s) := by
  unfold closeCount
  refine measurable_filter_card Finset.univ
    (fun i (X : Config j) => distance g (X i) (sitePoint v) ≤ 5 ∧
      ∃ k : Fin j, k ≠ i ∧ distance g (X i) (X k) ≤ s) ?_
  intro i hi
  have hd : Measurable (fun x : Point => distance g x (sitePoint v)) :=
    ((continuous_distance g).comp (continuous_id.prodMk continuous_const)).measurable
  exact (measurableSet_le (hd.comp (measurable_pi_apply i)) measurable_const).inter
    (measurableSet_has_close_neighbor g i s)

theorem SpatialMeasurabilityStatement_holds (p : Parameters) :
    SFLean.Full.Thermal.Spatial.SpatialMeasurabilityStatement p := by
  intro j A _
  exact ⟨measurable_weightedCount p.geometry A, measurable_cellTotal p.geometry A,
    fun s => ⟨measurable_localizedClose p.geometry A s,
      fun v => measurable_closeCount p.geometry v s⟩⟩

end SFLean.Full.W.THW056
