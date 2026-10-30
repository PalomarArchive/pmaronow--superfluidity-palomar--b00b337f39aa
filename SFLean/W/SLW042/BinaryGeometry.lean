module

public import SFLean.Full.Slabs.Refinements
public import Mathlib.Topology.ContinuousMap.Interval

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.SLW042
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem measurable_variable_apply {A B I : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    {f : A → I → B} {g : A → I} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a => f a (g a)) := by
  have he : Measurable (fun p : (I → B) × I => p.1 p.2) :=
    measurable_from_prod_countable_left (fun i : I => measurable_pi_apply i)
  exact he.comp (hf.prodMk hg)

theorem continuous_clampTime : Continuous clampTime := by
  unfold clampTime
  fun_prop

theorem clampTime_of_mem (u : ℝ) (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    (clampTime u).val = u := by
  simp [clampTime, min_eq_right h₁, max_eq_right h₀]

theorem time_covered (s t : Duration) (u : Time) :
    (∃ v, prefixTime s t v = u) ∨ (∃ v, suffixTime s t v = u) := by
  have hs := s.property
  have ht := t.property
  have hst := add_pos hs ht
  by_cases hu : u.val ≤ s.val / (s.val + t.val)
  · left
    refine ⟨⟨(s.val + t.val) * u.val / s.val,
      div_nonneg (mul_nonneg hst.le u.property.1) hs.le,
      (div_le_one hs).2 (by nlinarith [(le_div_iff₀ hst).1 hu])⟩, ?_⟩
    apply Subtype.ext
    change s.val / (s.val + t.val) * ((s.val + t.val) * u.val / s.val) = u.val
    field_simp
  · right
    refine ⟨⟨((s.val + t.val) * u.val - s.val) / t.val,
      div_nonneg (by nlinarith [(div_lt_iff₀ hst).1 (lt_of_not_ge hu)]) ht.le,
      (div_le_one ht).2 (by nlinarith [u.property.2])⟩, ?_⟩
    apply Subtype.ext
    change (s.val + t.val * (((s.val + t.val) * u.val - s.val) / t.val)) /
      (s.val + t.val) = u.val
    field_simp
    <;> ring

theorem binaryJoins_unique (s t : Duration) (d e : Slab N X) (x y : SlabPath N X)
    (hx : binaryJoins s t d e x) (hy : binaryJoins s t d e y) : x = y := by
  ext u i
  rcases time_covered s t u with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact congrFun ((hx.1 v).trans (hy.1 v).symm) i
  · exact (hx.2 v i).trans (hy.2 v i).symm

theorem binaryCat_of_joins (G : Gas N X) (s t : Duration) (d e : Slab N X)
    (x : SlabPath N X) (hx : binaryJoins s t d e x) :
    (binaryCat G s t d e).2 = x := by
  classical
  have hex : ∃ y, binaryJoins s t d e y := ⟨x, hx⟩
  simp only [binaryCat, dif_pos hex]
  exact binaryJoins_unique s t d e _ x hex.choose_spec hx

def relabelPath (σ : Fin N → Fin N) (x : SlabPath N X) : SlabPath N X :=
  ⟨fun u i => x u (σ i), by fun_prop⟩

theorem continuous_relabelPath (σ : Fin N → Fin N) : Continuous (relabelPath (X := X) σ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : SlabPath N X × Time => fun i => p.1 p.2 (σ i))
  fun_prop

def compatiblePair (d e : Slab N X) : Prop :=
  d.2 oneTime = fun i => e.2 zeroTime (d.1.val i)

theorem compatible_of_joins (s t : Duration) (d e : Slab N X) (x : SlabPath N X)
    (hx : binaryJoins s t d e x) : compatiblePair d e := by
  have htime : prefixTime s t oneTime = suffixTime s t zeroTime := by
    apply Subtype.ext
    simp [prefixTime, suffixTime, oneTime, zeroTime]
  funext i
  exact (congrFun (hx.1 oneTime) i).symm.trans (htime ▸ hx.2 zeroTime i)

def joinedPath (s t : Duration) (x y : SlabPath N X) (h : x oneTime = y zeroTime) :
    SlabPath N X := by
  let f : Time → Config N X := fun u => x (clampTime ((s.val + t.val) * u.val / s.val))
  let g : Time → Config N X := fun u => y (clampTime (((s.val + t.val) * u.val - s.val) / t.val))
  have hf : Continuous f := x.continuous.comp (continuous_clampTime.comp (by fun_prop))
  have hg : Continuous g := y.continuous.comp (continuous_clampTime.comp (by fun_prop))
  refine ⟨fun u => if u.val ≤ s.val / (s.val + t.val) then f u else g u, ?_⟩
  apply Continuous.if_le hf hg continuous_subtype_val continuous_const
  intro u hu
  have hs := s.property.ne'
  have ht := t.property.ne'
  have hst := (add_pos s.property t.property).ne'
  have hl : clampTime ((s.val + t.val) * u.val / s.val) = oneTime := by
    apply Subtype.ext
    rw [hu]
    have he : (s.val + t.val) * (s.val / (s.val + t.val)) / s.val = 1 := by field_simp
    simp [he, clampTime, oneTime]
  have hr : clampTime (((s.val + t.val) * u.val - s.val) / t.val) = zeroTime := by
    apply Subtype.ext
    rw [hu]
    have he : ((s.val + t.val) * (s.val / (s.val + t.val)) - s.val) / t.val = 0 := by
      field_simp
      <;> ring
    simp [he, clampTime, zeroTime]
  dsimp [f, g]
  rw [hl, hr, h]

theorem joinedPath_prefix (s t : Duration) (x y : SlabPath N X)
    (h : x oneTime = y zeroTime) (u : Time) :
    joinedPath s t x y h (prefixTime s t u) = x u := by
  have hs := s.property
  have ht := t.property
  have hst := add_pos hs ht
  have hu : (prefixTime s t u).val ≤ s.val / (s.val + t.val) :=
    mul_le_of_le_one_right (div_nonneg hs.le hst.le) u.property.2
  simp only [joinedPath, ContinuousMap.coe_mk, if_pos hu]
  congr 1
  apply Subtype.ext
  change (clampTime ((s.val + t.val) * (s.val / (s.val + t.val) * u.val) / s.val)).val = u.val
  have he : (s.val + t.val) * (s.val / (s.val + t.val) * u.val) / s.val = u.val := by
    field_simp
  rw [he]
  exact clampTime_of_mem _ u.property.1 u.property.2

theorem joinedPath_suffix (s t : Duration) (x y : SlabPath N X)
    (h : x oneTime = y zeroTime) (u : Time) :
    joinedPath s t x y h (suffixTime s t u) = y u := by
  have hs := s.property
  have ht := t.property
  have hst := add_pos hs ht
  by_cases hu : (suffixTime s t u).val ≤ s.val / (s.val + t.val)
  · have hz : u = zeroTime := by
      apply Subtype.ext
      change u.val = 0
      have hh := (div_le_div_iff_of_pos_right hst).1 hu
      change s.val + t.val * u.val ≤ s.val at hh
      nlinarith [u.property.1]
    subst u
    have he : suffixTime s t zeroTime = prefixTime s t oneTime := by
      apply Subtype.ext
      simp [prefixTime, suffixTime, zeroTime, oneTime]
    rw [he, joinedPath_prefix, h]
  · simp only [joinedPath, ContinuousMap.coe_mk, if_neg hu]
    congr 1
    apply Subtype.ext
    change (clampTime (((s.val + t.val) * ((s.val + t.val * u.val) / (s.val + t.val)) -
      s.val) / t.val)).val = u.val
    have he : ((s.val + t.val) * ((s.val + t.val * u.val) / (s.val + t.val)) - s.val) /
        t.val = u.val := by
      field_simp
      <;> ring
    rw [he]
    exact clampTime_of_mem _ u.property.1 u.property.2

theorem joins_joinedPath (s t : Duration) (d e : Slab N X) (h : compatiblePair d e) :
    binaryJoins s t d e (joinedPath s t d.2 (relabelPath d.1.val e.2) h) := by
  exact ⟨joinedPath_prefix s t d.2 (relabelPath d.1.val e.2) h,
    fun u i => congrFun (joinedPath_suffix s t d.2 (relabelPath d.1.val e.2) h u) i⟩

theorem binaryJoins_exists_iff (s t : Duration) (d e : Slab N X) :
    (∃ x, binaryJoins s t d e x) ↔ compatiblePair d e := by
  constructor
  · rintro ⟨x, hx⟩
    exact compatible_of_joins s t d e x hx
  · intro h
    exact ⟨_, joins_joinedPath s t d e h⟩

theorem binaryCat_path_of_compatible (G : Gas N X) (s t : Duration) (d e : Slab N X)
    (h : compatiblePair d e) :
    (binaryCat G s t d e).2 = joinedPath s t d.2 (relabelPath d.1.val e.2) h :=
  binaryCat_of_joins G s t d e _ (joins_joinedPath s t d e h)

theorem binaryCat_path_of_incompatible (G : Gas N X) (s t : Duration) (d e : Slab N X)
    (h : ¬ compatiblePair d e) :
    (binaryCat G s t d e).2 = ContinuousMap.const Time (fun _ => G.point) := by
  have he : ¬∃ x, binaryJoins s t d e x := mt (binaryJoins_exists_iff s t d e).1 h
  simp [binaryCat, he]

theorem measurable_binaryCat [T2Space X] [RegularSpace X] [SecondCountableTopology X]
    [BorelSpace X] (G : Gas N X) (s t : Duration) :
    Measurable (fun p : Slab N X × Slab N X => binaryCat G s t p.1 p.2) := by
  classical
  have hcode : Measurable (fun p : Slab N X × Slab N X => p.1.1.val) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)
  apply Measurable.prodMk
  · change Measurable (fun p : Slab N X × Slab N X =>
      (⟨fun i => p.2.1.val (p.1.1.val i), p.2.1.property.comp p.1.1.property⟩ : PermCode N))
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    exact measurable_variable_apply
      (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)) (hcode.eval (a := i))
  · apply ContinuousMap.measurable_iff_eval.2
    intro u
    have hc : MeasurableSet {p : Slab N X × Slab N X | compatiblePair p.1 p.2} := by
      apply measurableSet_eq_fun
      · fun_prop
      · apply Measurable.of_eval
        intro i
        exact measurable_variable_apply (by fun_prop) (hcode.eval (a := i))
    let f : Slab N X × Slab N X → Config N X := fun p =>
      if u.val ≤ s.val / (s.val + t.val) then
        p.1.2 (clampTime ((s.val + t.val) * u.val / s.val))
      else fun i => p.2.2 (clampTime (((s.val + t.val) * u.val - s.val) / t.val))
        (p.1.1.val i)
    have hf : Measurable f := by
      dsimp only [f]
      split_ifs
      · fun_prop
      · apply Measurable.of_eval
        intro i
        exact measurable_variable_apply (by fun_prop) (hcode.eval (a := i))
    have hm : Measurable (fun p : Slab N X × Slab N X =>
        if compatiblePair p.1 p.2 then f p else fun _ : Fin N => G.point) :=
      hf.ite hc measurable_const
    convert hm using 1
    funext p
    change (binaryCat G s t p.1 p.2).2 u =
      if compatiblePair p.1 p.2 then f p else fun _ : Fin N => G.point
    by_cases h : compatiblePair p.1 p.2
    · rw [binaryCat_path_of_compatible G s t p.1 p.2 h, if_pos h]
      rfl
    · rw [binaryCat_path_of_incompatible G s t p.1 p.2 h, if_neg h]
      rfl

def splitPaths (s t : Duration) (x : SlabPath N X) : SlabPath N X × SlabPath N X :=
  (⟨fun u => x (prefixTime s t u), by unfold prefixTime; fun_prop⟩,
    ⟨fun u => x (suffixTime s t u), by unfold suffixTime; fun_prop⟩)

theorem continuous_splitPaths (s t : Duration) : Continuous (splitPaths (N := N) (X := X) s t) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : SlabPath N X × Time => p.1 (prefixTime s t p.2))
    unfold prefixTime
    fun_prop
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : SlabPath N X × Time => p.1 (suffixTime s t p.2))
    unfold suffixTime
    fun_prop

def concatPaths (G : Gas N X) (s t : Duration) (p : SlabPath N X × SlabPath N X) :
    SlabPath N X := (binaryCat G s t (identityCode N, p.1) (identityCode N, p.2)).2

theorem concatPaths_splitPaths (G : Gas N X) (s t : Duration) (x : SlabPath N X) :
    concatPaths G s t (splitPaths s t x) = x := by
  apply binaryCat_of_joins
  exact ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem measurable_concatPaths [T2Space X] [RegularSpace X] [SecondCountableTopology X]
    [BorelSpace X] (G : Gas N X) (s t : Duration) : Measurable (concatPaths G s t) :=
  measurable_snd.comp ((measurable_binaryCat G s t).comp
    ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))

theorem joins_survival_iff (D : Set (Config N X))
    (hD : ∀ (π : Equiv.Perm (Fin N)) (Y : Config N X), (fun i => Y (π i)) ∈ D ↔ Y ∈ D)
    (s t : Duration) (d e : Slab N X) (x : SlabPath N X) (hx : binaryJoins s t d e x) :
    (∀ u, x u ∈ D) ↔ (∀ u, d.2 u ∈ D) ∧ (∀ u, e.2 u ∈ D) := by
  constructor
  · intro h
    refine ⟨fun u => hx.1 u ▸ h _, fun u => ?_⟩
    apply (hD (codeEquiv d.1) (e.2 u)).1
    have he : x (suffixTime s t u) = fun i => e.2 u (d.1.val i) := funext (hx.2 u)
    exact he ▸ h _
  · rintro ⟨h₁, h₂⟩ u
    rcases time_covered s t u with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [hx.1]
      exact h₁ v
    · have he : x (suffixTime s t v) = fun i => e.2 v (d.1.val i) := funext (hx.2 v)
      rw [he]
      exact (hD (codeEquiv d.1) (e.2 v)).2 (h₂ v)

theorem binaryCat_survival_iff (G : Gas N X) (D : Set (Config N X))
    (hD : ∀ (π : Equiv.Perm (Fin N)) (Y : Config N X), (fun i => Y (π i)) ∈ D ↔ Y ∈ D)
    (s t : Duration) (d e : Slab N X) (h : compatiblePair d e) :
    (∀ u, (binaryCat G s t d e).2 u ∈ D) ↔
      (∀ u, d.2 u ∈ D) ∧ (∀ u, e.2 u ∈ D) := by
  rw [binaryCat_path_of_compatible G s t d e h]
  exact joins_survival_iff D hD s t d e _ (joins_joinedPath s t d e h)

end SFLean.Full.W.SLW042
