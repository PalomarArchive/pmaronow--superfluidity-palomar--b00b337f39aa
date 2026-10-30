module

public import SFLean.Full.Routes.ConsumerBridge

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.RTW003

open SFLean.Full.Routes

theorem rawStability_of_stability {K : ℕ} {Ω : Type}
    (walk : Ω → List (Cell K))
    (router : Set (Cell K) → Ω → Option (List (Cell K)))
    (R Rc : ℕ) (hs : StabilityStatement) (hK : validPeriod K) (hRc : R + 2 ≤ Rc)
    (hw : ∀ ω, closed (walk ω) ∧ 0 < (walk ω).length ∧
      componentLocal (walk ω) (fun B => router B ω)) :
    RawStability walk router R Rc (54 * (2 * (R : ℝ) + 1)^3) := by
  intro ω ω' V B₀ hB₀
  have hctx : stabilityContext (walk ω) (walk ω')
      (fun B => router B ω) (fun B => router B ω') R Rc :=
    ⟨hK, (hw ω).1, (hw ω').1, (hw ω).2.1, (hw ω').2.1,
      (hw ω).2.2, (hw ω').2.2, hRc⟩
  refine ⟨hs.2.1 K _ _ _ _ R Rc hctx V B₀ hB₀, ?_, ?_⟩
  · intro hA B₁ B₂ γ γ' hB₁ hB₂ hchange
    exact hs.2.2.1 K _ _ _ _ R Rc hctx V B₀ B₁ B₂ γ γ' hB₀ hB₁ hB₂ hA hchange
  · intro B₁ B₂ hB₁ hB₂
    have h := hs.2.2.2 K _ _ _ _ R Rc hctx V B₁ B₂ hB₁ hB₂
    exact_mod_cast h

theorem L1RealizationStatement_holds : SFLean.Full.Routes.L1RealizationStatement := by
  let : (K : ℕ) → MeasurableSpace (List (Cell K)) := fun _ => ⊤
  let : (K : ℕ) → MeasurableSpace (Option (List (Cell K))) := fun _ => ⊤
  intro hr hg hseed hstat hs R Rc hRc
  constructor
  · intro K hK
    have hwalk : ∀ ω : WindingSeed K,
        closed (winding K ω) ∧ 0 < (winding K ω).length ∧
          componentLocal (winding K ω) (fun B => windingRouter K B ω) := by
      intro ω
      have hlen := (hg.1 K hK ω).2.1
      exact ⟨(hg.1 K hK ω).1, by omega, (hr.1 K hK ω).1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change StandardBorelSpace (WindingSeed K) ∧ _
      refine ⟨(hseed.1 K hK).2.1, (hseed.1 K hK).2.2,
        (hstat.1 K R Rc hK).1, (hstat.1 K R Rc hK).2.1, ?_⟩
      exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (hstat.1 K R Rc hK).2.2
    · change (∀ B, Measurable (windingRouter K B)) ∧ _
      exact ⟨(hr.2.2.1.1.1 K hK).1,
        measurable_of_countable (List.toFinset : List (Cell K) → Finset (Cell K)),
        (hr.2.2.1.1.1 K hK).2⟩
    · exact ⟨rfl, fun ω => ⟨(hwalk ω).1, (hwalk ω).2.1⟩,
        fun B ω γ hγ => (hr.1 K hK ω).1.1 B γ hγ⟩
    · exact fun ω => (hwalk ω).2.2
    · exact rawStability_of_stability _ _ R Rc hs (Or.inr (by omega)) hRc hwalk
  · intro H hH x
    have hwalk : ∀ ω : AreaSeed H,
        closed (polygon H x ω) ∧ 0 < (polygon H x ω).length ∧
          componentLocal (polygon H x ω) (fun B => areaRouter H x B ω) := by
      intro ω
      exact ⟨(hg.2 H hH x ω).1, polygon_length_pos H x ω (hg.2 H hH x ω),
        (hr.2.1 H hH x ω).1⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change StandardBorelSpace (AreaSeed H) ∧ _
      refine ⟨(hseed.2 H hH).2.1, (hseed.2 H hH).2.2 x,
        (hstat.2 H R Rc hH x).1, (hstat.2 H R Rc hH x).2.1, ?_⟩
      exact (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (hstat.2 H R Rc hH x).2.2
    · change (∀ B, Measurable (areaRouter H x B)) ∧ _
      exact ⟨(hr.2.2.1.1.2 H hH x).1,
        measurable_of_countable (List.toFinset : List Vertex → Finset Vertex),
        (hr.2.2.1.1.2 H hH x).2⟩
    · exact ⟨rfl, fun ω => ⟨(hwalk ω).1, (hwalk ω).2.1⟩,
        fun B ω γ hγ => (hr.2.1 H hH x ω).1.1 B γ hγ⟩
    · exact fun ω => (hwalk ω).2.2
    · exact rawStability_of_stability _ _ R Rc hs (Or.inl rfl) hRc hwalk

end SFLean.Full.W.RTW003
