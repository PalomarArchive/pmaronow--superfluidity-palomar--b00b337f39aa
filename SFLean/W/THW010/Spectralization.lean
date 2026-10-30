module

public import SFLean.W.THW010.Eigenbasis
public import SFLean.Full.Thermal.Energy.AnalyticLeaves

@[expose] public section

noncomputable section

open SFLean.Full.Thermal.Energy

namespace SFLean.Full.W.THW010

theorem DensitySpectralizationStatement_holds :
    SFLean.Full.Thermal.Energy.DensitySpectralizationStatement := by
  classical
  intro g j A
  obtain ⟨I, b, p, hp, hs, he⟩ := density_positive_eigenbasis A
  let S := Function.support p
  let : Encodable S := hs.summable.countable_support.toEncodable
  let f : S → ℕ := Encodable.encode
  have hf : Function.Injective f := Encodable.encode_injective
  let w : ℕ → ℝ := Function.extend f (fun s : S => p s.val) 0
  let q : ℕ → Scalar g j := Function.extend f (fun s : S => b s.val) 0
  have hw (s : S) : w (f s) = p s.val := hf.extend_apply _ _ s
  have hq (s : S) : q (f s) = b s.val := hf.extend_apply _ _ s
  have hwzero (n : ℕ) (hn : n ∉ Set.range f) : w n = 0 :=
    Function.extend_apply' _ _ n hn
  have hwrange (n : ℕ) (hn : 0 < w n) : n ∈ Set.range f := by
    by_contra h
    exact (lt_irrefl (0 : ℝ)) (hwzero n h ▸ hn)
  let σ : State g j := ⟨w, fun n => (q n, 0)⟩
  refine ⟨σ, ?_, ?_⟩
  · change (∀ n, 0 ≤ w n) ∧ HasSum w 1 ∧
      (∀ n, 0 < w n → ‖q n‖ = 1) ∧
      ∀ n m, 0 < w n → 0 < w m → n ≠ m → inner ℂ (q n) (q m) = 0
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      by_cases hn : n ∈ Set.range f
      · obtain ⟨s, rfl⟩ := hn
        rw [hw]
        exact hp s.val
      · rw [hwzero n hn]
    · exact (hasSum_extend_zero hf).2 (hasSum_subtype_support.2 hs)
    · intro n hn
      obtain ⟨s, rfl⟩ := hwrange n hn
      rw [hq]
      exact b.orthonormal.norm_eq_one _
    · intro n m hn hm hnm
      obtain ⟨s, rfl⟩ := hwrange n hn
      obtain ⟨t, rfl⟩ := hwrange m hm
      rw [hq, hq]
      apply b.orthonormal.inner_eq_zero
      intro hst
      exact hnm (congrArg f (Subtype.ext hst))
  · intro u v
    change (∑' n, (w n : ℂ) * inner ℂ u (q n) * inner ℂ (q n) v) =
      inner ℂ u (A.toCLM v)
    apply HasSum.tsum_eq
    apply (hf.hasSum_iff ?_).1
    · have hpair := eigenbasis_hasSum_pair b A.toCLM p he u v
      have hsub : HasSum
          (fun s : S => (p s.val : ℂ) * inner ℂ u (b s.val) * inner ℂ (b s.val) v)
          (inner ℂ u (A.toCLM v)) := by
        apply (hasSum_subtype_iff_of_support_subset ?_).2 hpair
        intro i hi
        change p i ≠ 0
        intro hz
        exact hi (by simp [hz])
      simpa only [Function.comp_def, hw, hq] using hsub
    · intro n hn
      simp only [hwzero n hn, Complex.ofReal_zero, zero_mul]

end SFLean.Full.W.THW010
