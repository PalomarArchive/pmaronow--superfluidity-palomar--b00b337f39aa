module

public import SFLean.Full.Torus.Exposure
public import SFLean.Full.Defs.Paths.LiftNodes
public import SFLean.W.PATH013.Winding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.F2LTO020
open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem lift_difference_eq (L : Length) (x : C(Time, Torus L))
    (z : C(Time, R3)) (hz : isLift L x z) (s t : Time) :
    liftedPath L x s - liftedPath L x t = z s - z t := by
  have hx : isLift L x (liftedPath L x) := Classical.epsilon_spec (lift_exists L x)
  let : Fact (0 < L.val) := ⟨L.property⟩
  ext c
  have hc (u : Time) : ((liftedPath L x u c - z u c : ℝ) : AddCircle L.val) = 0 := by
    rw [AddCircle.coe_sub, hx u c, hz u c, sub_self]
  have hh := (AddCircle.isCoveringMap_coe L.val).const_of_comp
    (show Continuous (fun u : Time => liftedPath L x u c - z u c) by fun_prop)
    (fun u v => (hc u).trans (hc v).symm) t s
  change liftedPath L x s c - liftedPath L x t c = z s c - z t c
  linarith

theorem measurable_lift_difference (p : SlabParams) (s t : Time) :
    Measurable (fun ω : RowPath p => lift p ω s - lift p ω t) := by
  let q : C(Time, R3) → RowPath p := fun z =>
    ⟨fun u => project (side p) (z u), by unfold project; fun_prop⟩
  have hq : Measurable q := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun v : C(Time, R3) × Time => project (side p) (v.1 v.2))
    unfold project
    fun_prop
  have hs : Function.Surjective q := by
    intro ω
    obtain ⟨z, hz⟩ := lift_exists (side p) ω
    exact ⟨z, by ext u c; exact hz u c⟩
  apply (hq.measurable_comp_iff_of_surjective hs).mp
  have he : (fun ω : RowPath p => lift p ω s - lift p ω t) ∘ q =
      fun z : C(Time, R3) => z s - z t := by
    funext z
    exact lift_difference_eq (side p) (q z) z (fun _ _ => rfl) s t
  rw [he]
  exact (by fun_prop : Continuous (fun z : C(Time, R3) => z s - z t)).measurable

theorem diameterOn_eq_sup (p : SlabParams) (ω : RowPath p) (A : Set Time) :
    diameterOn p ω A =
      (⨆ v : A × A, ENNReal.ofReal (‖lift p ω v.1.val - lift p ω v.2.val‖)).toReal := by
  rw [ENNReal.toReal_iSup (fun _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_ofReal (norm_nonneg _)]
  change sSup _ = sSup _
  congr 1
  ext d
  constructor
  · rintro ⟨s, hs, t, ht, rfl⟩
    exact ⟨(⟨s, hs⟩, ⟨t, ht⟩), rfl⟩
  · rintro ⟨⟨s, t⟩, rfl⟩
    exact ⟨s.val, s.property, t.val, t.property, rfl⟩

theorem measurable_diameterOn (p : SlabParams) (A : Set Time) :
    Measurable (fun ω : RowPath p => diameterOn p ω A) := by
  have hm : Measurable (fun ω : RowPath p =>
      ⨆ v : A × A, ENNReal.ofReal (‖lift p ω v.1.val - lift p ω v.2.val‖)) := by
    have hh := measurable_iSup_of_lowerSemicontinuous
      (f := fun (v : A × A) (ω : RowPath p) =>
        ENNReal.ofReal (‖lift p ω v.1.val - lift p ω v.2.val‖))
      (fun v => (measurable_lift_difference p v.1.val v.2.val).norm.ennreal_ofReal)
      (fun ω => (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous
        (fun v : A × A => ‖lift p ω v.1.val - lift p ω v.2.val‖))).lowerSemicontinuous)
    convert hh using 1
    funext ω
    simp only [iSup_apply]
  simpa only [diameterOn_eq_sup] using hm.ennreal_toReal

theorem measurable_lift_radius (p : SlabParams) (A : Set Time) (t : Time) :
    Measurable (fun ω : RowPath p =>
      ⨆ s : A, ENNReal.ofReal (‖lift p ω s.val - lift p ω t‖)) := by
  have hh := measurable_iSup_of_lowerSemicontinuous
    (f := fun (s : A) (ω : RowPath p) =>
      ENNReal.ofReal (‖lift p ω s.val - lift p ω t‖))
    (fun s => (measurable_lift_difference p s.val t).norm.ennreal_ofReal)
    (fun ω => (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous
      (fun s : A => ‖lift p ω s.val - lift p ω t‖))).lowerSemicontinuous)
  convert hh using 1
  funext ω
  simp only [iSup_apply]

theorem measurableSet_lift_radius_le (p : SlabParams) (A : Set Time) (t : Time)
    (b : ℝ) (hb : 0 ≤ b) :
    MeasurableSet {ω : RowPath p | ∀ s ∈ A, ‖lift p ω s - lift p ω t‖ ≤ b} := by
  convert measurableSet_le (measurable_lift_radius p A t)
    (measurable_const (a := ENNReal.ofReal b)) using 1
  ext ω
  simp only [mem_setOf_eq, iSup_le_iff, ENNReal.ofReal_le_ofReal_iff hb, Subtype.forall]

theorem measurable_oscillation (p : SlabParams) (k : ℕ) :
    Measurable (fun ω : RowPath p => oscillation p ω k) :=
  (measurable_diameterOn p (meshWindow p k)).div_const _

theorem measurableSet_halfMinus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfMinus p z.1 z.2} := by
  have he : MeasurableSet {z : Torus (side p) × RowPath p | z.2 zeroTime = z.1} :=
    measurableSet_eq_fun
    ((ContinuousMap.measurable_eval zeroTime).comp measurable_snd) measurable_fst
  have hr : MeasurableSet {z : Torus (side p) × RowPath p |
      ∀ s : Time, s.val ≤ 1 / 2 → ‖lift p z.2 s - lift p z.2 zeroTime‖ ≤ 20} :=
    (measurableSet_lift_radius_le p {s | s.val ≤ 1 / 2} zeroTime 20
      (by norm_num)).preimage measurable_snd
  have hm : MeasurableSet {z : Torus (side p) × RowPath p |
      ∀ k ∈ Finset.range (mt p), oscillation p z.2 k ≤ D p ^ (1 / 12 : ℝ)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_oscillation p k).comp measurable_snd) measurable_const
  have hs : Measurable (fun z : Torus (side p) × RowPath p =>
      (∑ k ∈ Finset.range (mt p), (1 + oscillation p z.2 k) ^ 3) / (mt p : ℝ)) := by
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_const.add ((measurable_oscillation p k).comp measurable_snd)).pow_const 3
  have hw : MeasurableSet {z : Torus (side p) × RowPath p |
      diameterOn p z.2 (firstWindow p) ≤ s0 p / 8} := measurableSet_le
    ((measurable_diameterOn p (firstWindow p)).comp
      (measurable_snd (α := Torus (side p)))) (measurable_const (a := s0 p / 8))
  exact he.inter (hr.inter (hm.inter ((measurableSet_le hs measurable_const).inter hw)))

theorem measurableSet_halfPlus (p : SlabParams) :
    MeasurableSet {z : Torus (side p) × RowPath p | halfPlus p z.1 z.2} := by
  have he : MeasurableSet {z : Torus (side p) × RowPath p | z.2 oneTime = z.1} :=
    measurableSet_eq_fun
    ((ContinuousMap.measurable_eval oneTime).comp measurable_snd) measurable_fst
  have hr : MeasurableSet {z : Torus (side p) × RowPath p |
      ∀ s : Time, 1 / 2 ≤ s.val → ‖lift p z.2 s - lift p z.2 oneTime‖ ≤ 20} :=
    (measurableSet_lift_radius_le p {s | 1 / 2 ≤ s.val} oneTime 20
      (by norm_num)).preimage measurable_snd
  have hm : MeasurableSet {z : Torus (side p) × RowPath p |
      ∀ k ∈ Finset.Ico (mt p) (2 * mt p), oscillation p z.2 k ≤ D p ^ (1 / 12 : ℝ)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_le ((measurable_oscillation p k).comp measurable_snd) measurable_const
  have hs : Measurable (fun z : Torus (side p) × RowPath p =>
      (∑ k ∈ Finset.Ico (mt p) (2 * mt p), (1 + oscillation p z.2 k) ^ 3) / (mt p : ℝ)) := by
    apply Measurable.div_const
    exact Finset.measurable_sum _ fun k _ =>
      (measurable_const.add ((measurable_oscillation p k).comp measurable_snd)).pow_const 3
  have hw : MeasurableSet {z : Torus (side p) × RowPath p |
      diameterOn p z.2 (lastWindow p) ≤ s0 p / 8} := measurableSet_le
    ((measurable_diameterOn p (lastWindow p)).comp
      (measurable_snd (α := Torus (side p)))) (measurable_const (a := s0 p / 8))
  exact he.inter (hr.inter (hm.inter ((measurableSet_le hs measurable_const).inter hw)))

theorem measurableSet_inCell (p : SlabParams) (v : Cell p) :
    MeasurableSet {x : Torus (side p) | inCell p v x} := by
  letI : Fact (0 < (side p).val) := ⟨(side p).property⟩
  have hK : (1 : ℝ) ≤ (side p).val := by
    change (1 : ℝ) ≤ p.K.val
    exact_mod_cast p.K.property
  have hc (c : Fin 3) : MeasurableSet {x : Torus (side p) |
      ∃ u ∈ Ico (-(1 / 2 : ℝ)) (1 / 2), x c = ((v c).val + u : ℝ)} := by
    let a : ℝ := (v c).val - 1 / 2
    let e := AddCircle.measurableEquivIco (T := (side p).val) a
    have he : Measurable (fun x : Torus (side p) => (e (x c)).val) :=
      measurable_subtype_coe.comp (e.measurable.comp (measurable_pi_apply c))
    convert measurableSet_lt he (measurable_const (a := ((v c).val : ℝ) + 1 / 2)) using 1
    ext x
    constructor
    · rintro ⟨u, hu, hx⟩
      have hu' : ((v c).val : ℝ) + u ∈ Ico a (a + (side p).val) := by
        dsimp [a]
        constructor <;> linarith [hu.1, hu.2]
      have hrep : (e (x c)).val = (v c).val + u := by
        rw [hx]
        exact AddCircle.equivIco_coe_of_mem hu'
      change (e (x c)).val < _
      rw [hrep]
      linarith [hu.2]
    · intro hx
      change (e (x c)).val < _ at hx
      refine ⟨(e (x c)).val - (v c).val, ⟨?_, ?_⟩, ?_⟩
      · have hh := (e (x c)).property.1
        dsimp [a] at hh
        linarith
      · linarith
      · rw [add_sub_cancel]
        exact (e.symm_apply_apply (x c)).symm
  simp only [inCell, setOf_forall]
  exact MeasurableSet.iInter hc

theorem measurable_pathOf (p : SlabParams) (i : Row p) : Measurable (fun s => pathOf p s i) := by
  have hm : Measurable (fun ω : ConfigurationPath p.N (side p) =>
      particlePath p.N (side p) ω i) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ConfigurationPath p.N (side p) × Time => z.1 z.2 i)
    fun_prop
  exact hm.comp measurable_snd.snd

theorem measurableSet_eligible (p : SlabParams) (i : Row p) :
    MeasurableSet {s : SlabSample p | eligible p s i} := by
  have hπ : Measurable (fun s : SlabSample p => s.2.1.val i) :=
    (measurable_of_countable (fun π : PermCode p.N => π.val i)).comp measurable_snd.fst
  have hy (k : Row p) : Measurable (fun s : SlabSample p => s.1.1 k) := by fun_prop
  have hz (k : Row p) : Measurable (fun s : SlabSample p => s.1.2 k) := by fun_prop
  have hzi : Measurable (fun s : SlabSample p => s.1.2 (s.2.1.val i)) := by
    have hm : Measurable (fun z : Configuration p.N (side p) × PermCode p.N => z.1 (z.2.val i)) :=
      measurable_from_prod_countable_left fun π => measurable_pi_apply (π.val i)
    exact hm.comp (measurable_fst.snd.prodMk measurable_snd.fst)
  have hdy (k : Row p) : Measurable (fun s : SlabSample p =>
      torusDistance (side p) (s.1.1 i) (s.1.1 k)) := by
    unfold torusDistance
    fun_prop
  have hdz (k : Row p) : Measurable (fun s : SlabSample p =>
      torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 k)) := by
    unfold torusDistance
    fun_prop
  have hsy : MeasurableSet {s : SlabSample p | ∀ k, k ≠ i →
      s0 p < torusDistance (side p) (s.1.1 i) (s.1.1 k)} := by
    simp only [setOf_forall]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const (hdy k)
  have hsz : MeasurableSet {s : SlabSample p | ∀ l, l ≠ s.2.1.val i →
      s0 p < torusDistance (side p) (s.1.2 (s.2.1.val i)) (s.1.2 l)} := by
    simp only [setOf_forall, ne_eq, imp_iff_not_or, not_not, setOf_or]
    exact MeasurableSet.iInter fun l =>
      (measurableSet_eq_fun measurable_const hπ).union (measurableSet_lt measurable_const (hdz l))
  have hm := (measurableSet_halfMinus p).preimage ((hy i).prodMk (measurable_pathOf p i))
  have hp := (measurableSet_halfPlus p).preimage (hzi.prodMk (measurable_pathOf p i))
  exact hsy.inter (hsz.inter (hm.inter hp))

end SFLean.Full.W.F2LTO020
