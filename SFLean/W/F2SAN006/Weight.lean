module

public import SFLean.Full.Fix2.SAND.Paths
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Topology

namespace SFLean.Full.W.F2SAN006
open SFLean.Full.Defs.Paths
open SFLean.Full.Thermal.Slab
open SFLean.Full.Fix2.SAND

def exitCandidates (p : SinglePath × Time) : Set ℝ :=
  {a | p.2.val ≤ a ∧ a ≤ 1/2 ∧
    1 ≤ ‖p.1 (clampTime a) - p.1 p.2‖} ∪ {1}

theorem exitCandidates_compact (p : SinglePath × Time) : IsCompact (exitCandidates p) := by
  refine (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).of_isClosed_subset ?_ ?_
  · have hn : Continuous (fun a : ℝ => ‖p.1 (clampTime a) - p.1 p.2‖) := by
      unfold clampTime
      fun_prop
    exact ((isClosed_le continuous_const continuous_id).inter
      ((isClosed_le continuous_id continuous_const).inter
        (isClosed_le continuous_const hn))).union isClosed_singleton
  · rintro a (ha | ha)
    · exact ⟨p.2.property.1.trans ha.1, ha.2.1.trans (by norm_num)⟩
    · obtain rfl : a = 1 := ha
      exact ⟨zero_le_one, le_rfl⟩

theorem exitCandidates_nonempty (p : SinglePath × Time) : (exitCandidates p).Nonempty :=
  ⟨1, Or.inr rfl⟩

def nextExit (p : SinglePath × Time) : ℝ := sInf (exitCandidates p)

theorem nextExit_mem (p : SinglePath × Time) : nextExit p ∈ exitCandidates p :=
  (exitCandidates_compact p).sInf_mem (exitCandidates_nonempty p)

theorem nextExit_nonneg (p : SinglePath × Time) : 0 ≤ nextExit p := by
  rcases nextExit_mem p with h | h
  · exact p.2.property.1.trans h.1
  · obtain h : nextExit p = 1 := h
    rw [h]
    exact zero_le_one

theorem nextExit_le_one (p : SinglePath × Time) : nextExit p ≤ 1 :=
  csInf_le (exitCandidates_compact p).bddBelow (Or.inr rfl)

theorem measurable_nextExit : Measurable nextExit := by
  apply measurable_of_Iic
  intro r
  let E : Set (Time × (SinglePath × Time)) :=
    {p | p.2.2.val ≤ p.1.val ∧ p.1.val ≤ 1/2 ∧
      1 ≤ ‖p.2.1 p.1 - p.2.1 p.2.2‖ ∧ p.1.val ≤ r}
  have hE : IsClosed E := by
    dsimp only [E]
    simp only [ofPred_and]
    apply IsClosed.inter
    · exact isClosed_le (by fun_prop) (by fun_prop)
    · apply IsClosed.inter
      · exact isClosed_le (by fun_prop) continuous_const
      · apply IsClosed.inter
        · exact isClosed_le continuous_const (by fun_prop)
        · exact isClosed_le (by fun_prop) continuous_const
  have him : IsClosed (Prod.snd '' E) := isClosedMap_snd_of_compactSpace E hE
  have heq : nextExit ⁻¹' Iic r =
      (if 1 ≤ r then univ else Prod.snd '' E) := by
    ext p
    by_cases hr : 1 ≤ r
    · simp only [hr, ↓reduceIte, mem_preimage, mem_Iic, mem_univ, iff_true]
      exact (nextExit_le_one p).trans hr
    · simp only [hr, ↓reduceIte, mem_preimage, mem_Iic]
      constructor
      · intro hp
        rcases nextExit_mem p with h | h
        · let a : Time := ⟨nextExit p, nextExit_nonneg p, nextExit_le_one p⟩
          refine ⟨(a,p), ?_, rfl⟩
          change p.2.val ≤ nextExit p ∧ nextExit p ≤ 1/2 ∧
            1 ≤ ‖p.1 a - p.1 p.2‖ ∧ nextExit p ≤ r
          have ha : clampTime (nextExit p) = a := by
            apply Subtype.ext
            simp [clampTime, a, max_eq_right (nextExit_nonneg p),
              min_eq_right (nextExit_le_one p)]
          exact ⟨h.1, h.2.1, by simpa only [ha] using h.2.2, hp⟩
        · exact (hr ((show nextExit p = 1 from h) ▸ hp)).elim
      · rintro ⟨⟨a,q⟩, ha, rfl⟩
        apply le_trans (csInf_le (exitCandidates_compact q).bddBelow ?_) ha.2.2.2
        apply Or.inl
        have he : clampTime a.val = a := by
          apply Subtype.ext
          simp [clampTime, max_eq_right a.property.1, min_eq_right a.property.2]
        exact ⟨ha.1, ha.2.1, by simpa only [he] using ha.2.2.1⟩
  rw [heq]
  split
  · exact MeasurableSet.univ
  · exact him.measurableSet

theorem clampTime_coe (a : Time) : clampTime a.val = a := by
  apply Subtype.ext
  simp [clampTime, max_eq_right a.property.1, min_eq_right a.property.2]

theorem exitTime_range (z : SinglePath) (n : ℕ) :
    0 ≤ exitTime z n ∧ exitTime z n ≤ 1 := by
  induction n with
  | zero => simp [exitTime]
  | succ n ih =>
    let a : Time := ⟨exitTime z n, ih⟩
    have he : exitTime z (n+1) = nextExit (z,a) := by
      have ha := clampTime_coe a
      change clampTime (exitTime z n) = a at ha
      simp only [exitTime, nextExit, exitCandidates, ha]
      rfl
    rw [he]
    exact ⟨nextExit_nonneg _, nextExit_le_one _⟩

theorem measurable_exitTime (n : ℕ) : Measurable (fun z : SinglePath => exitTime z n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let a : SinglePath → Time := fun z => ⟨exitTime z n, exitTime_range z n⟩
    have ha : Measurable a := ih.subtype_mk
    convert measurable_nextExit.comp (measurable_id.prodMk ha) using 1
    funext z
    simp only [exitTime]
    congr 1
    congr 1
    ext t
    have he := clampTime_coe (a z)
    change clampTime (exitTime z n) = a z at he
    simp only [mem_ofPred_eq, id_eq, he]
    rfl

theorem measurable_nat_sInf {A : Type*} [MeasurableSpace A] (S : A → Set ℕ)
    (hm : ∀ n, MeasurableSet {a | n ∈ S a}) : Measurable (fun a => sInf (S a)) := by
  classical
  apply measurable_to_countable'
  intro n
  have heq : {a | sInf (S a) = n} =
      ({a | n ∈ S a} ∩ ⋂ k < n, {a | k ∉ S a}) ∪
        (if n = 0 then ⋂ k, {a | k ∉ S a} else ∅) := by
    ext a
    by_cases hS : (S a).Nonempty
    · have hn : sInf (S a) = n ↔ n ∈ S a ∧ ∀ k < n, k ∉ S a := by
        constructor
        · rintro rfl
          exact ⟨Nat.sInf_mem hS, fun _ hk => Nat.notMem_of_lt_sInf hk⟩
        · rintro ⟨hn, hk⟩
          exact le_antisymm (Nat.sInf_le hn)
            (le_of_not_gt fun h => hk _ h (Nat.sInf_mem hS))
      have hnot : ¬ ∀ k, k ∉ S a := by
        obtain ⟨k,hk⟩ := hS
        exact fun h => h k hk
      simp [hn, hnot]
    · have hs : S a = ∅ := not_nonempty_iff_eq_empty.mp hS
      simp [hs, eq_comm]
  change MeasurableSet {a | sInf (S a) = n}
  rw [heq]
  apply MeasurableSet.union
  · exact (hm n).inter (MeasurableSet.iInter fun k =>
      MeasurableSet.iInter fun _ => (hm k).compl)
  · split
    · exact MeasurableSet.iInter fun k => (hm k).compl
    · exact MeasurableSet.empty

theorem measurable_halfExitCount : Measurable halfExitCount := by
  apply Measurable.sub_const
  exact measurable_nat_sInf _ fun n => measurableSet_lt measurable_const (measurable_exitTime n)

theorem continuous_reversed : Continuous reversed := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SinglePath × Time => p.1 (clampTime (1-p.2.val)))
  unfold clampTime
  fun_prop

theorem measurable_exitCount : Measurable exitCount :=
  measurable_halfExitCount.add (measurable_halfExitCount.comp continuous_reversed.measurable)

theorem continuous_diameterOn (a b : ℝ) : Continuous (diameterOn a b) := by
  let F : SinglePath → C(Time × Time, ℝ) := fun z =>
    ⟨fun u => ‖z (intervalTime a b u.1) - z (intervalTime a b u.2)‖, by
      unfold intervalTime clampTime
      fun_prop⟩
  have hF : Continuous F := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : SinglePath × (Time × Time) =>
      ‖p.1 (intervalTime a b p.2.1) - p.1 (intervalTime a b p.2.2)‖)
    unfold intervalTime clampTime
    fun_prop
  exact continuous_norm.comp hF

theorem measurable_regular (s : Spatial) (q : Parameters) :
    MeasurableSet {z | regular s q z} := by
  have hm (j : Fin (meshCount q)) : Measurable (meshOscillation q j) :=
    (continuous_diameterOn _ _).measurable.div_const _
  unfold regular
  simp only [ofPred_and, ofPred_forall]
  refine (MeasurableSet.iInter fun j => measurableSet_le (hm j) measurable_const).inter
    ((measurableSet_le ?_ measurable_const).inter
      ((measurableSet_le (continuous_diameterOn _ _).measurable measurable_const).inter
        (measurableSet_le (continuous_diameterOn _ _).measurable measurable_const)))
  exact (Finset.measurable_sum _ fun j _ => (measurable_const.add (hm j)).pow_const 3).const_mul _

theorem measurable_pathEvent (s : Spatial) (q : Parameters) (E : Event) :
    MeasurableSet {z | pathEvent s q E z} := by
  cases E with
  | all => exact MeasurableSet.univ
  | diameter => exact measurableSet_lt measurable_const (continuous_diameterOn 0 1).measurable
  | irregular => exact (measurable_regular s q).compl

theorem continuous_distance (g : Geometry) : Continuous (fun p : R3 × R3 => distance g p.1 p.2) := by
  cases g with
  | container U => change Continuous (fun p : R3 × R3 => ‖p.1 - p.2‖); fun_prop
  | torus L =>
    change Continuous (fun p : R3 × R3 =>
      Real.sqrt (∑ c : Fin 3, dist ((p.1 c : ℝ) : AddCircle L.val)
        ((p.2 c : ℝ) : AddCircle L.val) ^ 2))
    fun_prop

theorem isClosed_visits (g : Geometry) (v : Site) : IsClosed {z | visits g v z} := by
  let E : Set (Time × SinglePath) := {p | distance g (p.2 p.1) (center v) ≤ 12}
  have hp : Continuous (fun p : Time × SinglePath => (p.2 p.1, center v)) := by fun_prop
  have hn : Continuous (fun p : Time × SinglePath => distance g (p.2 p.1) (center v)) :=
    (continuous_distance g).comp (f := fun p : Time × SinglePath => (p.2 p.1, center v)) hp
  have hE : IsClosed E := isClosed_le hn continuous_const
  have he : {z | visits g v z} = Prod.snd '' E := by
    ext z
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(u,z), hu, rfl⟩
    · rintro ⟨⟨u,w⟩, hu, rfl⟩
      exact ⟨u,hu⟩
  rw [he]
  exact isClosedMap_snd_of_compactSpace E hE

theorem measurable_visitsTo (g : Geometry) (A : Finset Site) : Measurable (visitsTo g A) := by
  classical
  have he : visitsTo g A = fun z => ∑ v ∈ A, if visits g v z then (1 : ℕ) else 0 := by
    funext z
    simp only [visitsTo, Finset.card_filter]
  rw [he]
  exact Finset.measurable_sum _ fun v _ =>
    measurable_const.ite (isClosed_visits g v).measurableSet measurable_const

theorem continuous_particle (N : ℕ) (i : Fin N) : Continuous (fun x : Path N => particle x i) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Path N × Time => p.1 p.2 i)
  fun_prop

theorem measurable_weight (P : PathJob) : Measurable P.weight := by
  classical
  apply Finset.measurable_prod
  intro i _
  have hi := (continuous_particle P.q.N i).measurable
  have hc : MeasurableSet {x : Path P.q.N |
      pathEvent P.s P.q P.event (particle x i) ∧ exitCount (particle x i) ≤ P.nstar} :=
    ((measurable_pathEvent P.s P.q P.event).preimage hi).inter
      (measurableSet_le (measurable_exitCount.comp hi) measurable_const)
  have hv : Measurable (fun x : Path P.q.N =>
      (visitsTo P.q.geometry P.sites (particle x i) : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((measurable_visitsTo P.q.geometry P.sites).comp hi)
  exact measurable_const.add
    (((measurable_const.mul hv).exp.sub
      measurable_const).ennreal_ofReal.mul (measurable_const.ite hc measurable_const))

theorem weight_bound (P : PathJob) (hl : 0 ≤ P.lam) (x : Path P.q.N) :
    P.weight x ≤ ENNReal.ofReal (Real.exp (P.lam * P.sites.card)) ^ P.q.N := by
  classical
  change (∏ i, _) ≤ _
  calc
    _ ≤ ∏ _i : Fin P.q.N, ENNReal.ofReal (Real.exp (P.lam * P.sites.card)) := by
      apply Finset.prod_le_prod
      intro i _
      have hv : (visitsTo P.q.geometry P.sites (particle x i) : ℝ) ≤ P.sites.card :=
        Nat.cast_le.mpr (Finset.card_filter_le _ _)
      have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv hl)
      have hp : 0 ≤ Real.exp (P.lam * visitsTo P.q.geometry P.sites (particle x i)) - 1 := by
        exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
      split_ifs
      · rw [mul_one, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hp]
        simpa only [add_sub_cancel] using ENNReal.ofReal_le_ofReal he
      · simp only [mul_zero, add_zero]
        exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by positivity))
    _ = _ := by simp

end SFLean.Full.W.F2SAN006
