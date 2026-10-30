module

public import SFLean.Full.Entropy.Spectra
public import SFLean.Full.Entropy.Vendor.TraceSpectral
public import SFLean.W.ENW027.Ordering

@[expose] public section

namespace SFLean.Full.W.ENW027

open SFLean.Full.Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {I : Type*}

theorem PositiveSpectralResolutionStatement_holds (a : HilbertBasis I ℂ E) :
    SFLean.Full.Entropy.PositiveSpectralResolutionStatement a := by
  classical
  intro T hT
  obtain ⟨J, c, q, hq, hsum, heig⟩ :=
    Vendor.QuantumTrace.exists_positive_eigenbasis a hT.1 hT.2
  let S := {j : J // 0 < q j}
  obtain ⟨e, hsurj, hinj, hanti⟩ := sorted_enumeration
    (hsum.summable.subtype (fun j => 0 < q j)) (fun j : S => j.property)
  let p : ℕ → ℝ := fun n => (e n).elim 0 (fun j : S => q j)
  let v : ℕ → E := fun n => (e n).elim 0 (fun j : S => c j)
  refine ⟨v, p, hanti, ?_, ?_, ?_, ?_⟩
  · intro n
    cases hn : e n with
    | none => simp [p, hn]
    | some j => simpa [p, hn] using j.property.le
  · intro n
    cases hn : e n with
    | none => simp [v, p, hn]
    | some j => simp [v, p, hn, ne_of_gt j.property, c.orthonormal.norm_eq_one]
  · intro n m hnm
    cases hn : e n with
    | none => simp [v, hn]
    | some j =>
      cases hm : e m with
      | none => simp [v, hm]
      | some k =>
        have hjk : (j : J) ≠ (k : J) := by
          intro h
          have h' : j = k := Subtype.ext h
          exact hnm (hinj n m j hn (h' ▸ hm))
        simpa [v, hn, hm] using c.orthonormal.inner_eq_zero hjk
  · intro x
    have hfull : HasSum
        (fun j => ((q j : ℂ) * inner ℂ (c j) x) • c j) (T x) := by
      simpa only [ContinuousLinearMap.map_smul, heig, smul_smul,
        HilbertBasis.repr_apply_apply, mul_comm] using T.hasSum (c.hasSum_repr x)
    have hs : HasSum
        (fun j : S => ((q j : ℂ) * inner ℂ (c j) x) • c j) (T x) := by
      apply (hasSum_subtype_iff_of_support_subset ?_).mpr hfull
      intro j hj
      by_contra hn
      have hz : q j = 0 := le_antisymm (le_of_not_gt hn) (hq j)
      exact hj (by simp [hz])
    have hh := hasSum_enumeration e hsurj hinj hs
    convert hh using 1
    funext n
    cases hn : e n <;> simp [p, v, hn]

end SFLean.Full.W.ENW027
