module

public import SFLean.Full.Thermal.Sandwich.Compression
public import SFLean.W.SDX009.Enumeration

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.SDX009

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem spectral_hasSum (T : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (x : I → ℝ)
    (hspectral : Spectral b T x) (f : H) :
    HasSum (fun i => ((x i : ℂ) * inner ℂ (b i) f) • b i) (T f) := by
  simpa only [HilbertBasis.repr_apply_apply, ContinuousLinearMap.map_smul,
    hspectral.2, smul_smul, mul_comm] using T.hasSum (b.hasSum_repr f)

theorem positive_spectral_hasSum (T : H →L[ℂ] H) (b : HilbertBasis I ℂ H) (x : I → ℝ)
    (hspectral : Spectral b T x) (f : H) :
    HasSum (fun i : {i // 0 < x i} =>
      ((x i.val : ℂ) * inner ℂ (b i.val) f) • b i.val) (T f) := by
  apply (hasSum_subtype_iff_of_support_subset ?_).mpr (spectral_hasSum T b x hspectral f)
  intro i hi
  by_contra hn
  have hx : x i = 0 := le_antisymm (le_of_not_gt hn) (hspectral.1 i)
  exact hi (by simp [hx])

theorem OrderedResolutionStatement_holds (a : HilbertBasis I ℂ H) :
    SFLean.Full.Thermal.Sandwich.OrderedResolutionStatement a := by
  classical
  intro T b x hspectral hfinite
  let P := {i // 0 < x i}
  let w : P → ℝ := fun i => x i.val
  have hw (i : P) : 0 < w i := i.property
  have hf : ∀ r : ℝ, 0 < r → {i : P | r ≤ w i}.Finite := by
    intro r hr
    exact Set.Finite.preimage (f := fun i : P => i.val)
      Subtype.coe_injective.injOn (hfinite r hr)
  let sel : Set P → Option P := maxSelector w hw hf
  have hmem : ∀ s i, sel s = some i → i ∈ s :=
    fun s i hi => (maxSelector_spec w hw hf s i hi).1
  have hmax : ∀ s i, sel s = some i → ∀ j ∈ s, w j ≤ w i :=
    fun s i hi => (maxSelector_spec w hw hf s i hi).2
  have hsome : ∀ s : Set P, s.Nonempty → ∃ i, sel s = some i :=
    maxSelector_some w hw hf
  let e : ℕ → Option P := Set.enumerate sel Set.univ
  have hcover : ∀ i : P, ∃ n, e n = some i :=
    fun i => enumerate_covers sel w hmem hmax hsome hf Set.univ i (Set.mem_univ i) (hw i)
  let y : ℕ → ℝ := fun n => (e n).elim 0 w
  let v : ℕ → H := fun n => (e n).elim 0 (fun i => b i.val)
  refine ⟨v, y, ?_, ?_, ?_, ?_, ?_⟩
  · exact enumerate_weight_antitone sel w hmem hmax (fun i => (hw i).le) Set.univ
  · intro n
    cases he : e n with
    | none => simp [y, he]
    | some i => simpa [y, he] using (hw i).le
  · intro n
    cases he : e n with
    | none => simp [v, y, he]
    | some i =>
      simpa [v, y, he, ne_of_gt (hw i)] using b.orthonormal.norm_eq_one i.val
  · intro n m hnm
    cases hn : e n with
    | none => simp [v, hn]
    | some i =>
      cases hm : e m with
      | none => simp [v, hm]
      | some j =>
        have hij : i.val ≠ j.val := by
          intro h
          have hp : i = j := Subtype.ext h
          apply hnm
          exact Set.enumerate_inj sel hmem hn (by rw [hp]; exact hm)
        simpa [v, hn, hm] using b.orthonormal.inner_eq_zero hij
  · intro f
    have hs := hasSum_option_enumerate sel hmem Set.univ hcover
      (fun i : P => ((w i : ℂ) * inner ℂ (b i.val) f) • b i.val) (T f)
      (positive_spectral_hasSum T b x hspectral f)
    apply hs.congr_fun
    intro n
    cases he : e n <;> simp [v, y, e, he]

end SFLean.Full.W.SDX009
