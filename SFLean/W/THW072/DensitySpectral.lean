module

public import SFLean.Full.Thermal.Spatial.QuantumLeaves
public import SFLean.Full.Entropy.Vendor.TraceSpectral

@[expose] public section

noncomputable section

open Classical MeasureTheory
open scoped BigOperators ENNReal Topology

namespace SFLean.Full.W.THW072

open Thermal.Energy

theorem stateValid_spectral {g : Geometry} {j : ℕ} {r : ℝ}
    {O : Set Point} {σ : State g j} (hσ : stateValid r O σ) :
    spectralStateValid σ :=
  ⟨hσ.1, hσ.2.1, fun k hk => (hσ.2.2.1 k hk).2, hσ.2.2.2⟩

theorem state_of_eigenbasis {g : Geometry} {j : ℕ} {I : Type*}
    (b : HilbertBasis I ℂ (Scalar g j)) (A : Scalar g j →L[ℂ] Scalar g j)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : HasSum p 1)
    (he : ∀ i, A (b i) = (p i : ℂ) • b i) :
    ∃ σ : State g j, spectralStateValid σ ∧
      ∀ u v : Scalar g j, statePair σ u v = inner ℂ u (A v) := by
  let S := Function.support p
  let : Encodable S := hs.summable.countable_support.toEncodable
  let code : S → ℕ := Encodable.encode
  have hinj : Function.Injective code := Encodable.encode_injective
  let w : ℕ → ℝ := Function.extend code (fun i : S => p i.val) 0
  let vec : ℕ → Jet g j :=
    Function.extend code (fun i : S => (b i.val, 0)) 0
  have hw (i : S) : w (code i) = p i.val := hinj.extend_apply _ _ i
  have hv (i : S) : vec (code i) = (b i.val, 0) := hinj.extend_apply _ _ i
  have hz (n : ℕ) (hn : n ∉ Set.range code) : w n = 0 :=
    Function.extend_apply' _ _ _ hn
  let σ : State g j := ⟨w, vec⟩
  have hσ : spectralStateValid σ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n
      change 0 ≤ w n
      by_cases hn : n ∈ Set.range code
      · obtain ⟨i, rfl⟩ := hn
        rw [hw]
        exact hp _
      · rw [hz n hn]
    · exact (hasSum_extend_zero hinj).mpr (hasSum_subtype_support.mpr hs)
    · intro n hn
      change 0 < w n at hn
      change ‖(vec n).1‖ = 1
      by_cases hr : n ∈ Set.range code
      · obtain ⟨i, rfl⟩ := hr
        rw [hv]
        exact b.orthonormal.norm_eq_one _
      · rw [hz n hr] at hn
        exact (lt_irrefl _ hn).elim
    · intro n m hn hm hnm
      change 0 < w n at hn
      change 0 < w m at hm
      change inner ℂ (vec n).1 (vec m).1 = 0
      have hrn : n ∈ Set.range code := by
        by_contra h
        rw [hz n h] at hn
        exact lt_irrefl _ hn
      have hrm : m ∈ Set.range code := by
        by_contra h
        rw [hz m h] at hm
        exact lt_irrefl _ hm
      obtain ⟨i, rfl⟩ := hrn
      obtain ⟨k, rfl⟩ := hrm
      rw [hv, hv]
      apply b.orthonormal.inner_eq_zero
      intro hik
      exact hnm (congrArg code (Subtype.ext hik))
  refine ⟨σ, hσ, ?_⟩
  intro u v
  let f : I → ℂ := fun i => (p i : ℂ) * inner ℂ u (b i) * inner ℂ (b i) v
  have hc : HasSum f (inner ℂ u (A v)) := by
    have h := (A.hasSum (b.hasSum_repr v)).mapL (innerSL ℂ u)
    convert h using 1
    · ext i
      simp only [f, innerSL_apply_apply, HilbertBasis.repr_apply_apply,
        ContinuousLinearMap.map_smul, he]
      ring
    · rfl
  calc
    statePair σ u v = ∑' n, Function.extend code (fun i : S => f i.val) 0 n := by
      apply tsum_congr
      intro n
      change (w n : ℂ) * inner ℂ u (vec n).1 * inner ℂ (vec n).1 v = _
      by_cases hn : n ∈ Set.range code
      · obtain ⟨i, rfl⟩ := hn
        rw [hw, hv, hinj.extend_apply]
      · rw [hz n hn, Function.extend_apply' _ _ _ hn]
        simp
    _ = ∑' i : S, f i.val := tsum_extend_zero hinj _
    _ = ∑' i, f i := by
      apply tsum_subtype_eq_of_support_subset
      intro i hi
      change p i ≠ 0
      intro hpi
      apply hi
      simp [f, hpi]
    _ = inner ℂ u (A v) := hc.tsum_eq

theorem densitySpectralization : DensitySpectralizationStatement := by
  intro g j A
  obtain ⟨I, b, p, hp, hs, he⟩ :=
    Entropy.Vendor.QuantumTrace.exists_positive_eigenbasis
      (OAI.HardSphere.Density.basis (Scalar g j))
      (ContinuousLinearMap.nonneg_iff_isPositive.mp A.positive) A.trace_one
  exact state_of_eigenbasis b A.toCLM p hp hs he

end SFLean.Full.W.THW072
