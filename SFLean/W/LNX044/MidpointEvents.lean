module

public import SFLean.W.LNX044.HalfDependence
public import SFLean.W.PATH018.Split

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology BigOperators Classical

namespace SFLean.Full.W.LNX044

open SFLean.Full.NCRI SFLean.Full.NCRI.Local

def minusSet (p : Parameters) (E : Exposed p) (i : Row p) : Set Path :=
  {z | halfMinus p (E.1.1 i) (minusExtension z) ∧
    ∀ k j w, E.2.2.2 k = Sum.inr (j,w) → ∀ s : Time, s.val ≤ 1/2 →
      r p < dist (minusExtension z s) (w s)}

def plusSet (p : Parameters) (E : Exposed p) (j : Row p) : Set Path :=
  {z | halfPlus p (E.1.2 j) (plusExtension z) ∧
    ∀ k l w, E.2.2.2 k = Sum.inr (l,w) → ∀ s : Time, 1/2 ≤ s.val →
      r p < dist (plusExtension z s) (w s)}

theorem minusSet_measurable (p : Parameters) (E : Exposed p) (i : Row p) :
    MeasurableSet (minusSet p E i) := (minus_event_measurable p i).preimage measurable_prodMk_left

theorem plusSet_measurable (p : Parameters) (E : Exposed p) (j : Row p) :
    MeasurableSet (plusSet p E j) := (plus_event_measurable p j).preimage measurable_prodMk_left

theorem singleBridge_endpoints (t : Duration) (x y : R3) :
    ∀ᵐ z ∂bridgeLaw t x y, z 0 = x ∧ z 1 = y := by
  have hc : Measurable (fun z : SFLean.Full.Defs.Paths.ContainerPath 1 =>
      SFLean.Full.Defs.Paths.containerParticlePath 1 z 0) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun q : SFLean.Full.Defs.Paths.ContainerPath 1 × Time => q.1 q.2 0)
    fun_prop
  apply (ae_map_iff hc.aemeasurable
    ((measurableSet_eq_fun (ContinuousMap.measurable_eval (0 : Time)) measurable_const).inter
      (measurableSet_eq_fun (ContinuousMap.measurable_eval (1 : Time)) measurable_const))).2
  filter_upwards [SFLean.Full.Defs.Paths.OAIBridge.euclidean_endpoint 1 t
    (fun _ => x) (fun _ => y) |>.2] with z hz
  exact ⟨congrFun hz.1 0, congrFun hz.2 0⟩

theorem pPlus_eq_measure (p : Parameters) (E : Exposed p) (j : Row p) (u : R3) :
    pPlus p E j u = bridgeLaw p.t u (E.1.2 j) (plusSet p E j) := by
  unfold pPlus
  split_ifs with hd
  · rfl
  · symm
    have hn : ∀ᵐ z ∂bridgeLaw p.t u (E.1.2 j), z ∉ plusSet p E j := by
      filter_upwards [singleBridge_endpoints p.t u (E.1.2 j)] with z hz
      intro h
      let mid : Time := ⟨1/2, by norm_num, by norm_num⟩
      have hb := h.1.2.1 mid (by norm_num [mid])
      have hm : rightTime mid = 0 := by ext; norm_num [rightTime, mid]
      have h1 : rightTime 1 = 1 := by ext; norm_num [rightTime]
      apply hd
      simpa only [plusExtension, ContinuousMap.coe_mk, hm, h1, hz.1, hz.2, dist_eq_norm] using hb
    simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hn

def prefixPath (t : Duration) (w : Path) : Path :=
  ⟨fun s => w (SFLean.Full.Defs.Paths.prefixTime t t s), by
    unfold SFLean.Full.Defs.Paths.prefixTime
    fun_prop⟩

def suffixPath (t : Duration) (w : Path) : Path :=
  ⟨fun s => w (SFLean.Full.Defs.Paths.suffixTime t t s), by
    unfold SFLean.Full.Defs.Paths.suffixTime
    fun_prop⟩

theorem minus_prefix (t : Duration) (w : Path) (s : Time) (hs : s.val ≤ 1/2) :
    minusExtension (prefixPath t w) s = w s := by
  change w _ = w s
  congr 1
  apply Subtype.ext
  change t.val/(t.val+t.val) * min (2*s.val) 1 = s.val
  rw [min_eq_left (by linarith)]
  field_simp [t.property.ne']
  <;> ring

theorem plus_suffix (t : Duration) (w : Path) (s : Time) (hs : 1/2 ≤ s.val) :
    plusExtension (suffixPath t w) s = w s := by
  change w _ = w s
  congr 1
  apply Subtype.ext
  change (t.val+t.val*max (2*s.val-1) 0)/(t.val+t.val) = s.val
  rw [max_eq_left (by linarith)]
  field_simp [t.property.ne']
  <;> ring

theorem permitted_halves (p : Parameters) (hp : standing p) (E : Exposed p)
    (i j : Row p) (w : Path) : w ∈ permitted p E i j ↔
      prefixPath p.t w ∈ minusSet p E i ∧ suffixPath p.t w ∈ plusSet p E j := by
  have hm := halfMinus_congr p hp (E.1.1 i) (minusExtension (prefixPath p.t w)) w
    (minus_prefix p.t w)
  have hp' := halfPlus_congr p hp (E.1.2 j) (plusExtension (suffixPath p.t w)) w
    (plus_suffix p.t w)
  constructor
  · rintro ⟨hminus, hplus, hav⟩
    exact ⟨⟨hm.mpr hminus, fun k l z he s hs => by
      rw [minus_prefix p.t w s hs]; exact hav k l z he s⟩,
      ⟨hp'.mpr hplus, fun k l z he s hs => by
        rw [plus_suffix p.t w s hs]; exact hav k l z he s⟩⟩
  · rintro ⟨⟨hminus, havm⟩, ⟨hplus, havp⟩⟩
    refine ⟨hm.mp hminus, hp'.mp hplus, ?_⟩
    intro k l z he s
    by_cases hs : s.val ≤ 1/2
    · simpa only [minus_prefix p.t w s hs] using havm k l z he s hs
    · have hs' : 1/2 ≤ s.val := le_of_not_ge hs
      simpa only [plus_suffix p.t w s hs'] using havp k l z he s hs'

theorem permitted_measurable (p : Parameters) (E : Exposed p) (i j : Row p) :
    MeasurableSet (permitted p E i j) := by
  have hm := (halfMinus_closed p).measurableSet.preimage
    (show Measurable (fun w : Path => (E.1.1 i, w)) from measurable_const.prodMk measurable_id)
  have hp := (halfPlus_closed p).measurableSet.preimage
    (show Measurable (fun w : Path => (E.1.2 j, w)) from measurable_const.prodMk measurable_id)
  have hc := (frozen_clearance_measurable p univ isCompact_univ).preimage
    (measurable_prodMk_left (x := E))
  convert (hm.inter hp).inter hc using 1
  ext w
  simp only [permitted, avoidsFrozen, mem_inter_iff, mem_preimage, mem_setOf_eq,
    mem_univ, forall_const, and_assoc]

end SFLean.Full.W.LNX044
