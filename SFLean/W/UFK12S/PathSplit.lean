module

public import SFLean.W.HFKA.BridgeWeights
public import SFLean.W.MGX066.TimeIntegral

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology

namespace SFLean.Full.W.UFK12S
open SFLean.Full.Contrib.BHYP SFLean.Full.Defs.Paths

theorem split_range {X : Type*} (s t : Duration) (p : Time → X) (G : Set X) :
    (∀ u, p u ∈ G) ↔
      (∀ u, p (prefixTime s t u) ∈ G) ∧ (∀ u, p (suffixTime s t u) ∈ G) := by
  constructor
  · intro h
    exact ⟨fun u => h _, fun u => h _⟩
  · rintro ⟨h₁, h₂⟩ u
    have hs := s.property
    have ht := t.property
    have hst := add_pos hs ht
    by_cases hu : u.val ≤ s.val / (s.val + t.val)
    · let v : Time := ⟨(s.val + t.val) * u.val / s.val,
        div_nonneg (mul_nonneg hst.le u.property.1) hs.le,
        (div_le_one hs).2 (by nlinarith [(le_div_iff₀ hst).1 hu])⟩
      have hv : prefixTime s t v = u := by
        apply Subtype.ext
        change s.val / (s.val + t.val) * ((s.val + t.val) * u.val / s.val) = u.val
        field_simp
      simpa only [hv] using h₁ v
    · let v : Time := ⟨((s.val + t.val) * u.val - s.val) / t.val,
        div_nonneg (by nlinarith [(div_lt_iff₀ hst).1 (lt_of_not_ge hu)]) ht.le,
        (div_le_one ht).2 (by nlinarith [u.property.2])⟩
      have hv : suffixTime s t v = u := by
        apply Subtype.ext
        change (s.val + t.val * (((s.val + t.val) * u.val - s.val) / t.val)) /
          (s.val + t.val) = u.val
        field_simp
        <;> ring
      simpa only [hv] using h₂ v

theorem timeLaw_eq_magnetic : Fix2.OP.timeLaw = Magnetic.timeLaw := by
  unfold Fix2.OP.timeLaw Magnetic.timeLaw
  congr 1
  funext r
  apply Subtype.ext
  simp [Fix2.OP.clampTime, Magnetic.clampTime, max_min_distrib_left]

theorem pathWeight_split {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (G : Set X) (V : X → ℝ) (hV : Measurable V)
    (M : ℝ) (hbound : ∀ x, |V x| ≤ M) (s t : Duration) (p : C(Time, X)) :
    pathWeight G V (addDuration s t) p =
      pathWeight G V s (fun u => p (prefixTime s t u)) *
        pathWeight G V t (fun u => p (suffixTime s t u)) := by
  have hI : (s.val + t.val) * (∫ u, V (p u) ∂Fix2.OP.timeLaw) =
      s.val * (∫ u, V (p (prefixTime s t u)) ∂Fix2.OP.timeLaw) +
      t.val * (∫ u, V (p (suffixTime s t u)) ∂Fix2.OP.timeLaw) := by
    rw [timeLaw_eq_magnetic]
    exact MGX066.time_integral_split s t (fun u => V (p u))
      (hV.comp p.continuous.measurable) M (fun u => by
        simpa only [Real.norm_eq_abs] using hbound (p u))
  by_cases hp : ∀ u, p u ∈ G
  · obtain ⟨hp₁, hp₂⟩ := (split_range s t p G).mp hp
    simp only [pathWeight, ite_eq_left hp, ite_eq_left hp₁, ite_eq_left hp₂, addDuration]
    rw [neg_mul, hI, neg_add, Real.exp_add]
    simp only [neg_mul]
  · rcases not_and_or.mp (mt (split_range s t p G).mpr hp) with hp₁ | hp₂
    · simp only [pathWeight, ite_eq_right hp, ite_eq_right hp₁, zero_mul]
    · simp only [pathWeight, ite_eq_right hp, ite_eq_right hp₂, mul_zero]

end SFLean.Full.W.UFK12S
