module

public import SFLean.Full.Operators.Representation
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

noncomputable section
set_option autoImplicit false

open Set

namespace SFLean.Full.Operators.Fix.Reuse.OPW058

open SFLean.Full.Operators

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

omit [CompleteSpace H] [Fintype ι] in
/-- Scalar form vectors distinguish vectors in their closed physical carrier. -/
theorem physical_eq_zero_of_inner (D : Set (FormJet H ι)) (f : physicalSpace D)
    (hf : ∀ v ∈ D, inner ℂ (scalar v) (f : H) = 0) : f = 0 := by
  have hspan : Submodule.span ℂ (scalar '' D) ≤ (ℂ ∙ (f : H))ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (hf v hv)
  have hclosure := (Submodule.span ℂ (scalar '' D)).topologicalClosure_minimal
    hspan (Submodule.isClosed_orthogonal _)
  have hinner : inner ℂ (f : H) (f : H) = 0 :=
    Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self _)
      (hclosure f.property)
  exact Subtype.ext (inner_self_eq_zero.mp hinner)

omit [CompleteSpace H] in
/-- Testing each weak solution against the other proves symmetry. -/
theorem weakResolvent_symmetric (D : Set (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ) (c : ℝ)
    (R : physicalSpace D →L[ℂ] physicalSpace D)
    (hb : FormPairLaws D b q) (hR : IsWeakResolvent D b c R) : R.IsSymmetric := by
  obtain ⟨C, _, hsolve⟩ := hR
  intro f g
  obtain ⟨u, hu, hsu, _, hequ⟩ := hsolve f
  obtain ⟨v, hv, hsv, _, heqv⟩ := hsolve g
  change inner ℂ (R f : H) (g : H) = inner ℂ (f : H) (R g : H)
  rw [← hsu, ← hsv]
  calc
    inner ℂ (scalar u) (g : H) =
        b u v + (c : ℂ) * inner ℂ (scalar u) (scalar v) := (heqv u hu).symm
    _ = star (b v u + (c : ℂ) * inner ℂ (scalar v) (scalar u)) := by
      rw [hb.2.1 u hu v hv, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, inner_conj_symm]
    _ = inner ℂ (f : H) (scalar v) := by
      rw [hequ v hv]
      exact inner_conj_symm _ _

omit [CompleteSpace H] in
/-- Scalar uniqueness and the weak equation determine the right hand side. -/
theorem weakResolvent_injective (D : Set (FormJet H ι))
    (b : FormJet H ι → FormJet H ι → ℂ) (c : ℝ)
    (R : physicalSpace D →L[ℂ] physicalSpace D)
    (hinj : Set.InjOn scalar D) (hR : IsWeakResolvent D b c R) :
    Function.Injective R := by
  obtain ⟨C, _, hsolve⟩ := hR
  intro f g hfg
  obtain ⟨u, hu, hsu, _, hequ⟩ := hsolve f
  obtain ⟨v, hv, hsv, _, heqv⟩ := hsolve g
  have huv : u = v := hinj hu hv (by rw [hsu, hsv, hfg])
  apply sub_eq_zero.mp
  apply physical_eq_zero_of_inner D (f - g)
  intro w hw
  change inner ℂ (scalar w) ((f : H) - (g : H)) = 0
  rw [inner_sub_right]
  apply sub_eq_zero.mpr
  rw [← hequ w hw, ← heqv w hw, huv]

/-- A bounded symmetric injection on a Hilbert space has dense range. -/
theorem symmetric_denseRange_of_injective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (R : E →L[ℂ] E)
    (hs : R.IsSymmetric) (hi : Function.Injective R) : DenseRange R := by
  have hker : R.ker = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have hcl := R.orthogonal_ker
  rw [hs.clm_adjoint_eq, hker, Submodule.bot_orthogonal_eq_top] at hcl
  exact Submodule.dense_iff_topologicalClosure_eq_top.mpr hcl.symm

theorem WeakResolventRegularityStatement_holds :
    SFLean.Full.Operators.WeakResolventRegularityStatement (H := H) (ι := ι) := by
  intro D q b c R hq hb hR
  have hs := weakResolvent_symmetric D q b c R hb hR
  have hi := weakResolvent_injective D b c R hq.2.2.1 hR
  exact ⟨hs, hi, symmetric_denseRange_of_injective R hs hi⟩

end SFLean.Full.Operators.Fix.Reuse.OPW058
