module

public import SFLean.W.LTX034.Tables

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.LTX034

open SFLean.Full.Defs.Paths SFLean.Full.Torus

theorem reverseTime_twice (s : Time) : reverseTime (reverseTime s) = s := by
  apply Subtype.ext
  change 1 - (1 - s.val) = s.val
  ring

theorem reversePath_twice (p : SlabParams) (ω : RowPath p) :
    reversePath p (reversePath p ω) = ω := by
  ext s c
  change ω (reverseTime (reverseTime s)) c = ω s c
  rw [reverseTime_twice]

theorem reversePath_continuous (p : SlabParams) : Continuous (reversePath p) := by
  exact ContinuousMap.continuous_precomp
    (⟨reverseTime, by unfold reverseTime; fun_prop⟩ : C(Time, Time))

theorem half_reversal (hrev : BridgeReversalStatement) (p : SlabParams)
    (hp : standing p) (E : Exposed p) (i : Row p)
    (y : Torus (side p)) (ω : RowPath p) :
    halfMinus p y ω ↔ halfPlus p y (reversePath p ω) := by
  let F : Exposed p := ((fun _ => y, E.1.2), E.2)
  exact (hrev p hp F i i).2 ω

theorem halfMinus_reverse (hrev : BridgeReversalStatement) (p : SlabParams)
    (hp : standing p) (E : Exposed p) (i : Row p)
    (y : Torus (side p)) (ω : RowPath p) :
    halfMinus p y (reversePath p ω) ↔ halfPlus p y ω := by
  simpa only [reversePath_twice] using
    half_reversal hrev p hp E i y (reversePath p ω)

theorem second_half_bound (hrev : BridgeReversalStatement) (C : ℝ)
    (hhalf : halfCollisionBound C) (p : SlabParams) (hp : standing p)
    (E : Exposed p) (hsep : separated p E)
    (i : Row p) (hi : i ∈ rows p E) (j : Row p) (hj : j ∈ slots p E)
    (k : Row p) (hk : k ∈ rows p E) (hki : k ≠ i)
    (l : Row p) (hl : l ∈ slots p E) (hlj : l ≠ j)
    (η : RowPath p) (hη : η ∈ permitted p E k l) :
    (singleBridge p E i j) {ω | ω ∈ widened p E i j ∧
      collidesOn p η ω {s | 1/2 ≤ s.val}} ≤
        ENNReal.ofReal (C * p.sc.α0 * p.t.val^(-3/2 : ℝ) * D p^(-1/4 : ℝ)) := by
  obtain ⟨v, hv⟩ := cell_cover p (E.1.2 j)
  obtain ⟨w, hw⟩ := cell_cover p (E.1.2 l)
  obtain ⟨e, hej, hel⟩ := exists_pair_permutation j l i k hlj.symm hki.symm
  let n : ℕ := if v = w then 2 else 1
  let q := regroup p n
  have hq : standing q := standing_regroup p hp n (by dsimp [n]; split_ifs <;> norm_num)
  let ηr := reversePath p η
  let ζ := displacedPath p ηr
  let Z : Configuration p.N (side p) := fun a => E.1.1 (e a)
  let F := pairExposed q j l v w E.1.2 Z ζ
  have hvalid : ValidTables q F :=
    pair_valid q j l hlj.symm v w E.1.2 Z ζ hv hw
      (by change 1 * n = n; exact Nat.one_mul n)
  have hrows : rows q F = {j, l} := pair_rows q j l v w E.1.2 Z ζ
  have hslots : slots q F = {j, l} := pair_slots q j l v w E.1.2 Z ζ
  have hseparated : separated q F := by
    constructor
    · intro a ha b hba
      have ha' : a = j ∨ a = l := by
        rw [hrows] at ha
        exact Finset.mem_insert.mp ha |>.imp_right Finset.mem_singleton.mp
      change s0 p < torusDistance (side p) (E.1.2 a) (E.1.2 b)
      rcases ha' with h | h
      · subst a
        exact hsep.2 j hj b hba
      · subst a
        exact hsep.2 l hl b hba
    · intro a ha b hba
      have ha' : a = j ∨ a = l := by
        rw [hslots] at ha
        exact Finset.mem_insert.mp ha |>.imp_right Finset.mem_singleton.mp
      change s0 p < torusDistance (side p) (E.1.1 (e a)) (E.1.1 (e b))
      rcases ha' with h | h
      · subst a
        rw [hej]
        exact hsep.1 i hi (e b) (by intro h; exact hba (e.injective (h.trans hej.symm)))
      · subst a
        rw [hel]
        exact hsep.1 k hk (e b) (by intro h; exact hba (e.injective (h.trans hel.symm)))
  have hpermitted : ηr ∈ permitted q F l l := by
    refine ⟨?_, ?_, ?_⟩
    · exact (halfMinus_reverse hrev p hp E i (E.1.2 l) η).mpr hη.2.1
    · change halfPlus p (E.1.1 (e l)) ηr
      rw [hel]
      exact (half_reversal hrev p hp E i (E.1.1 k) η).mp hη.1
    · apply pair_avoids q j l v w E.1.2 Z ηr ζ
      intro s
      change r p < torusDistance (side p) (ηr s) (displacedPath p ηr s)
      rw [displacedPath_distance p hp]
      exact radius_lt_one p hp
  have hfirst := hhalf q hq F hvalid hseparated
    j (by rw [hrows]; exact Finset.mem_insert_self _ _)
    j (by rw [hslots]; exact Finset.mem_insert_self _ _)
    l (by rw [hrows]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hlj
    l (by rw [hslots]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hlj ηr hpermitted
  have hmap : (singleBridge p E i j).map (reversePath p) = singleBridge q F j j := by
    change (singleBridge p E i j).map (reversePath p) =
      (torusBridge 1 (side p) (slabDuration p)
        (fun _ => representative p.N (side p) E.1.2 j)
        (fun _ => representative p.N (side p) (fun a => E.1.1 (e a)) j)).map
          (fun ω => particlePath 1 (side p) ω 0)
    convert (hrev p hp E i j).1 using 1 <;> simp only [representative, hej]
  let A : Set (RowPath p) := {ω | ω ∈ widened q F j j ∧
    collidesOn q ηr ω {s | s.val ≤ 1/2}}
  have hsub : {ω | ω ∈ widened p E i j ∧ collidesOn p η ω {s | 1/2 ≤ s.val}} ⊆
      reversePath p ⁻¹' A := by
    intro ω hω
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (halfMinus_reverse hrev p hp E i (E.1.2 j) ω).mpr hω.1.2
    · change halfPlus p (E.1.1 (e j)) (reversePath p ω)
      rw [hej]
      exact (half_reversal hrev p hp E i (E.1.1 i) ω).mp hω.1.1
    · obtain ⟨s, hs, hd⟩ := hω.2
      refine ⟨reverseTime s, ?_, ?_⟩
      · change 1/2 ≤ s.val at hs
        change 1 - s.val ≤ 1/2
        linarith
      · change torusDistance (side p) (ω (reverseTime (reverseTime s)))
          (η (reverseTime (reverseTime s))) ≤ r p
        simpa only [reverseTime_twice] using hd
  have hle := (measure_mono (μ := singleBridge p E i j) hsub).trans
    (Measure.le_map_apply (reversePath_continuous p).measurable.aemeasurable A)
  rw [hmap] at hle
  exact hle.trans hfirst

end SFLean.Full.W.LTX034
