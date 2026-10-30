module

public import SFLean.Full.Slabs.Refinements
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.SLW040

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {E : Type*} [TopologicalSpace E]

def splitPair (s t : Duration) (x : C(Time, E)) : C(Time, E) × C(Time, E) :=
  (⟨fun u => x (prefixTime s t u), by unfold prefixTime; fun_prop⟩,
   ⟨fun u => x (suffixTime s t u), by unfold suffixTime; fun_prop⟩)

theorem continuous_splitPair (s t : Duration) : Continuous (splitPair (E := E) s t) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(Time, E) × Time => p.1 (prefixTime s t p.2))
    unfold prefixTime
    fun_prop
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : C(Time, E) × Time => p.1 (suffixTime s t p.2))
    unfold suffixTime
    fun_prop

theorem time_coverage (s t : Duration) (v : Time) :
    (∃ u, prefixTime s t u = v) ∨ (∃ u, suffixTime s t u = v) := by
  have hs := s.property
  have ht := t.property
  have hst : 0 < s.val + t.val := add_pos hs ht
  by_cases hv : v.val ≤ s.val / (s.val + t.val)
  · left
    refine ⟨⟨(s.val + t.val) * v.val / s.val,
      div_nonneg (mul_nonneg hst.le v.property.1) hs.le,
      (div_le_one hs).2 (by nlinarith [(le_div_iff₀ hst).1 hv])⟩, ?_⟩
    apply Subtype.ext
    change s.val / (s.val + t.val) * ((s.val + t.val) * v.val / s.val) = v.val
    field_simp
  · right
    refine ⟨⟨((s.val + t.val) * v.val - s.val) / t.val,
      div_nonneg (by nlinarith [(div_lt_iff₀ hst).1 (lt_of_not_ge hv)]) ht.le,
      (div_le_one ht).2 (by nlinarith [v.property.2])⟩, ?_⟩
    apply Subtype.ext
    change (s.val + t.val * (((s.val + t.val) * v.val - s.val) / t.val)) /
      (s.val + t.val) = v.val
    field_simp
    <;> ring

theorem splitPair_injective (s t : Duration) : Function.Injective (splitPair (E := E) s t) := by
  intro x y h
  ext v
  rcases time_coverage s t v with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact congrArg (fun p : C(Time, E) × C(Time, E) => p.1 u) h
  · exact congrArg (fun p : C(Time, E) × C(Time, E) => p.2 u) h

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

def identityPaste (G : Gas N X) (s t : Duration)
    (p : SlabPath N X × SlabPath N X) : SlabPath N X :=
  (binaryCat G s t (identityCode N, p.1) (identityCode N, p.2)).2

theorem binaryJoins_identity_iff (s t : Duration)
    (p : SlabPath N X × SlabPath N X) (x : SlabPath N X) :
    binaryJoins s t (identityCode N, p.1) (identityCode N, p.2) x ↔
      splitPair s t x = p := by
  constructor
  · rintro ⟨hl, hr⟩
    apply Prod.ext
    · ext u i
      exact congrFun (hl u) i
    · ext u i
      exact hr u i
  · intro h
    constructor
    · intro u
      exact congrArg (fun q : SlabPath N X × SlabPath N X => q.1 u) h
    · intro u i
      exact congrArg (fun q : SlabPath N X × SlabPath N X => q.2 u i) h

theorem identityPaste_splitPair (G : Gas N X) (s t : Duration) (x : SlabPath N X) :
    identityPaste G s t (splitPair s t x) = x := by
  classical
  have hx : ∃ z, binaryJoins s t
      (identityCode N, (splitPair s t x).1) (identityCode N, (splitPair s t x).2) z :=
    ⟨x, (binaryJoins_identity_iff s t _ x).2 rfl⟩
  unfold identityPaste binaryCat
  simp only [dif_pos hx]
  apply splitPair_injective s t
  exact (binaryJoins_identity_iff s t _ _).1 hx.choose_spec

theorem identityPaste_eq_extend (G : Gas N X) (s t : Duration) :
    identityPaste G s t = Function.extend (splitPair s t) id
      (fun _ => ContinuousMap.const Time (fun _ => G.point)) := by
  classical
  funext p
  by_cases hp : ∃ x, splitPair s t x = p
  · obtain ⟨x, rfl⟩ := hp
    rw [identityPaste_splitPair, (splitPair_injective s t).extend_apply]
    rfl
  · have hn : ¬ ∃ x, binaryJoins s t (identityCode N, p.1) (identityCode N, p.2) x := by
      simpa only [binaryJoins_identity_iff] using hp
    simp only [Function.extend_apply' id _ p hp, identityPaste, binaryCat, dif_neg hn]

theorem measurable_identityPaste [SecondCountableTopology X] [BorelSpace X]
    [StandardBorelSpace (SlabPath N X)] (G : Gas N X) (s t : Duration) :
    Measurable (identityPaste G s t) := by
  rw [identityPaste_eq_extend]
  exact ((continuous_splitPair s t).measurable.measurableEmbedding
    (splitPair_injective s t)).measurable_extend measurable_id measurable_const

theorem map_bind_eq {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (K : A → Measure B) (hK : Measurable K)
    (f : B → C) (hf : Measurable f) :
    (μ.bind K).map f = μ.bind (fun a => (K a).map f) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hf, Measure.map_map (Measure.measurable_map f hf) hK]
  rfl

end SFLean.Full.W.SLW040
