module

public import SFLean.W.RTW044.StepBounds
public import SFLean.Full.Routes.NominalNodes

@[expose] public section

noncomputable section
open scoped Classical
namespace SFLean.Full.W.RTW044
open SFLean.Full.Routes

theorem filter_flatMap_length_bound {A B C : Type*} [DecidableEq C] (l : List A)
    (f : A → List B) (level : B → C) (baseLevel : A → C) (t : C) (bound : ℕ)
    (hn : (l.map baseLevel).Nodup)
    (hb : ∀ a ∈ l, (f a).length ≤ bound)
    (hl : ∀ a ∈ l, ∀ z ∈ f a, level z = baseLevel a) :
    ((l.flatMap f).filter fun z => level z = t).length ≤ bound := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    have hbl : ∀ b ∈ l, (f b).length ≤ bound :=
      fun b h => hb b (List.mem_cons_of_mem a h)
    have hll : ∀ b ∈ l, ∀ z ∈ f b, level z = baseLevel b :=
      fun b h => hl b (List.mem_cons_of_mem a h)
    by_cases he : baseLevel a = t
    · have hz : ((l.flatMap f).filter fun z => level z = t) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z h
        obtain ⟨b, hbm, hzm⟩ := List.mem_flatMap.mp h
        have hne : baseLevel b ≠ t := by
          intro hbt
          exact hn'.1 (List.mem_map.mpr ⟨b, hbm, hbt.trans he.symm⟩)
        simpa only [hll b hbm z hzm, decide_eq_true_eq] using hne
      simp only [List.flatMap_cons, List.filter_append, hz, List.append_nil]
      exact (List.length_filter_le _ _).trans (hb a List.mem_cons_self)
    · have hz : ((f a).filter fun z => level z = t) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z h
        simpa only [hl a List.mem_cons_self z h, decide_eq_true_eq] using he
      simp only [List.flatMap_cons, List.filter_append, hz, List.nil_append]
      exact ih hn'.2 hbl hll

theorem filter_flatMap_cons_length {A B : Type*} (l : List A)
    (f : A → B) (q : A → List B) (p : B → Bool) :
    ((l.flatMap fun a => f a :: q a).filter p).length =
      ((l.map f).filter p).length + ((l.flatMap q).filter p).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.cons_append, List.filter_cons, List.filter_append,
      List.map_cons, List.length_append]
    split <;> simp_all <;> omega

theorem periodic_levels_nodup (K : ℕ) (c : ZMod K) :
    ((List.range K).map fun s : ℕ => (s : ZMod K) + c).Nodup := by
  apply List.Nodup.map_on (f := fun s : ℕ => (s : ZMod K) + c) _ List.nodup_range
  intro s hs r hr he
  have hc : (s : ZMod K) = (r : ZMod K) := add_right_cancel he
  have hv := congrArg ZMod.val hc
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (List.mem_range.mp hs),
    Nat.mod_eq_of_lt (List.mem_range.mp hr)] using hv

def windingRemainder (K : ℕ) (ω : WindingSeed K) (s : ℕ) : List Vertex :=
  ((refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast).tail

theorem winding_step_decomposition (K s : ℕ) (ω : WindingSeed K) :
    (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast =
      windingBase K ω s :: windingRemainder K ω s ∧
    (windingRemainder K ω s).length ≤ 2 ∧
    ∀ z ∈ windingRemainder K ω s,
      intCoord z 0 = (s+1 : ℕ) ∧ dist z (windingBase K ω (s+1)) ≤ 1 := by
  obtain ⟨q, hq, hlen, hmem⟩ := refine_remainder
    (windingBase K ω s) (windingBase K ω (s+1))
    (by simp only [windingBase_level, Nat.cast_add, Nat.cast_one])
    (windingBase_increment K s ω).1 (windingBase_increment K s ω).2
  have heq : windingRemainder K ω s = q := by
    simp only [windingRemainder, hq, List.tail_cons]
  rw [heq]
  refine ⟨hq, hlen, ?_⟩
  intro z hz
  simpa only [windingBase_level] using hmem z hz

theorem winding_periodic_levels (K : ℕ) (ω : WindingSeed K) (t : ZMod K) :
    ((winding K ω).filter fun z => z.coord 0 = t).length ≤ 3 := by
  classical
  let base := windingBase K ω
  let q := windingRemainder K ω
  let level := fun z : Vertex => (intCoord z 0 : ZMod K)
  have heq : (windingLift K ω).dropLast =
      (List.range K).flatMap (fun s => base s :: q s) := by
    simp only [windingLift, SFLean.Full.Routes.segment, List.dropLast_concat]
    apply List.flatMap_congr
    intro s hs
    exact (winding_step_decomposition K s ω).1
  have hbase : (((List.range K).map base).filter fun z => level z = t).length ≤ 1 := by
    have hh := filter_flatMap_length_bound (List.range K) (fun s => [base s]) level
      (fun s : ℕ => (s : ZMod K)) t 1
      (by simpa using periodic_levels_nodup K 0)
      (by intro s hs; simp)
      (by
        intro s hs z hz
        have hz' : z = base s := List.mem_singleton.mp hz
        subst z
        simp only [level, base, windingBase_level, Int.cast_natCast])
    simpa only [← List.map_eq_flatMap] using hh
  have hq : (((List.range K).flatMap q).filter fun z => level z = t).length ≤ 2 := by
    apply filter_flatMap_length_bound (List.range K) q level
      (fun s : ℕ => (s : ZMod K) + 1) t 2
      (periodic_levels_nodup K 1)
    · intro s hs
      exact (winding_step_decomposition K s ω).2.1
    · intro s hs z hz
      have hh := ((winding_step_decomposition K s ω).2.2 z hz).1
      simp only [level, hh, Int.cast_natCast, Nat.cast_add, Nat.cast_one,
        Int.cast_add, Int.cast_one]
  have hcount : ((winding K ω).filter fun z => z.coord 0 = t).length =
      (((List.range K).map base).filter fun z => level z = t).length +
      (((List.range K).flatMap q).filter fun z => level z = t).length := by
    rw [winding, List.filter_map, List.length_map, heq]
    exact filter_flatMap_cons_length (List.range K) base q (fun z => decide (level z = t))
  omega

end SFLean.Full.W.RTW044
