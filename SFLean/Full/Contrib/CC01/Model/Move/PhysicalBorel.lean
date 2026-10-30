module

public import SFLean.Full.Contrib.CC01.Model.Move.AreaSupport
public import SFLean.W.LNX011.TestMeasurability

@[expose] public section

set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators Classical
namespace SFLean.Full.Contrib.CC01.Model.Move
open SFLean.Full.NCRI SFLean.Full.NCRI.Local Concrete

theorem measurable_routeLabel {N : ℕ} (k : ℕ) :
    Measurable (fun m : SFLean.Full.NCRI.Move N => routeLabel m k) :=
  (measurable_pi_apply k).comp measurable_snd.snd.snd

theorem measurable_routeVertex {N : ℕ} (k : ℕ) :
    Measurable (fun m : SFLean.Full.NCRI.Move N => routeVertex m k) :=
  (measurable_pi_apply k).comp measurable_snd.snd.fst

theorem measurable_nextLabel {N : ℕ} (k : ℕ) :
    Measurable (fun m : SFLean.Full.NCRI.Move N => routeLabel m ((k+1)%routeLength m)) := by
  have he : Measurable (fun z : (ℕ → Fin N) × ℕ => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact he.comp (measurable_snd.snd.snd.prodMk
    ((measurable_of_countable (fun n : ℕ => (k+1)%n)).comp measurable_snd.fst))

theorem measurable_nextVertex {N : ℕ} (k : ℕ) :
    Measurable (fun m : SFLean.Full.NCRI.Move N => routeVertex m ((k+1)%routeLength m)) := by
  have he : Measurable (fun z : (ℕ → Cell) × ℕ => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  exact he.comp (measurable_snd.snd.fst.prodMk
    ((measurable_of_countable (fun n : ℕ => (k+1)%n)).comp measurable_snd.fst))

theorem measurable_move_eval {N : ℕ} (side : Bool) (t : Time)
    (l : SFLean.Full.NCRI.Move N → Fin N) (hl : Measurable l) :
    Measurable (fun m => (if side then destination m else source m) t (l m)) := by
  have he : Measurable (fun z : (Fin N → R3) × Fin N => z.1 z.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have ht : Measurable (fun m : SFLean.Full.NCRI.Move N =>
      (if side then destination m else source m) t) := by
    cases side
    · exact (ContinuousMap.measurable_eval t).comp measurable_fst.fst
    · exact (ContinuousMap.measurable_eval t).comp measurable_fst.snd
  exact he.comp (ht.prodMk hl)

theorem measurableSet_physical (N : ℕ) :
    MeasurableSet {m : SFLean.Full.NCRI.Move N | physical m} := by
  have hc : MeasurableSet {z : Cell × R3 | z.2 ∈ cell z.1} := by
    have h := MeasurableSet.iUnion fun v : Cell =>
      (measurableSet_singleton v).prod (SFLean.Full.W.LNX011.measurableSet_cell v)
    convert h using 1
    ext z
    simp
  have hr (k : ℕ) : MeasurableSet {m : SFLean.Full.NCRI.Move N |
      k < routeLength m →
      source m 0 (routeLabel m k) ∈ cell (routeVertex m k) ∧
      dist (SFLean.Full.NCRI.center (routeVertex m k))
        (SFLean.Full.NCRI.center (routeVertex m ((k+1)%routeLength m))) = 1 ∧
      dist (source m 0 (routeLabel m k)) (source m 1 (routeLabel m k)) ≤ 40 ∧
      destination m 1 (routeLabel m k) = source m 1 (routeLabel m ((k+1)%routeLength m))} := by
    have hs0 := measurable_move_eval false 0 _ (measurable_routeLabel (N:=N) k)
    have hs1 := measurable_move_eval false 1 _ (measurable_routeLabel (N:=N) k)
    have ht1 := measurable_move_eval true 1 _ (measurable_routeLabel (N:=N) k)
    have hn1 := measurable_move_eval false 1 _ (measurable_nextLabel (N:=N) k)
    exact (measurableSet_lt measurable_const measurable_snd.fst).imp
      ((hc.preimage ((measurable_routeVertex k).prodMk hs0)).inter
        ((measurableSet_eq_fun
          (((measurable_of_countable SFLean.Full.NCRI.center).comp
            (measurable_routeVertex k)).dist
            ((measurable_of_countable SFLean.Full.NCRI.center).comp (measurable_nextVertex k)))
          measurable_const).inter
          ((measurableSet_le (hs0.dist hs1) measurable_const).inter
            (measurableSet_eq_fun ht1 hn1))))
  have hstart (i : Fin N) : MeasurableSet {m : SFLean.Full.NCRI.Move N |
      destination m 0 i = source m 0 i} :=
    measurableSet_eq_fun (measurable_move_eval true 0 _ measurable_const)
      (measurable_move_eval false 0 _ measurable_const)
  have hfreeze (i : Fin N) : MeasurableSet {m : SFLean.Full.NCRI.Move N |
      (∀ k < routeLength m, routeLabel m k ≠ i) →
      particle (destination m) i = particle (source m) i} := by
    have hn : MeasurableSet {m : SFLean.Full.NCRI.Move N |
        ∀ k, k < routeLength m → routeLabel m k ≠ i} := by
      simp only [Set.setOf_forall]
      exact MeasurableSet.iInter fun k =>
        (measurableSet_lt measurable_const measurable_snd.fst).imp
          (measurableSet_eq_fun (measurable_routeLabel k) measurable_const).compl
    exact hn.imp (measurableSet_eq_fun
      ((SFLean.Full.W.LNX052.continuous_particle i).measurable.comp measurable_fst.snd)
      ((SFLean.Full.W.LNX052.continuous_particle i).measurable.comp measurable_fst.fst))
  change MeasurableSet {m : SFLean.Full.NCRI.Move N |
    (∀ k, _) ∧ (∀ i, _) ∧ ∀ i, _}
  simp only [Set.setOf_and,Set.setOf_forall]
  exact (MeasurableSet.iInter hr).inter
    ((MeasurableSet.iInter hstart).inter (MeasurableSet.iInter hfreeze))

theorem measurableSet_physicalArea (N : ℕ) :
    MeasurableSet {m : SFLean.Full.NCRI.Move N |
      physical m ∧ hasArea (source m) ∧ hasArea (destination m)} :=
  (measurableSet_physical N).inter
    (((measurableSet_hasArea N).preimage measurable_fst.fst).inter
      ((measurableSet_hasArea N).preimage measurable_fst.snd))

end SFLean.Full.Contrib.CC01.Model.Move
