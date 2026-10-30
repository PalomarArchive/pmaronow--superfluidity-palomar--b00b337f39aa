module

public import SFLean.Full.Contrib.RESID313.Energy
public import SFLean.W.WSFK02.Uniqueness

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace SFLean.Full.W.RESID313
open SFLean.Full.Contrib.RESID313 SFLean.Full.Thermal.Sandwich

variable {H F I : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def compress (i : H →ₗᵢ[ℂ] F) (T : F →L[ℂ] F) : H →L[ℂ] H :=
  i.toContinuousLinearMap.adjoint.comp (T.comp i.toContinuousLinearMap)

theorem compress_action (i : H →ₗᵢ[ℂ] F) (T : F →L[ℂ] F)
    (hT : ∀ f, T (i f) ∈ Set.range i) (f : H) :
    i (compress i T f) = T (i f) := by
  obtain ⟨g, hg⟩ := hT f
  change i (i.toContinuousLinearMap.adjoint (T (i f))) = _
  rw [← hg]
  have hi := congrArg (fun A : H →L[ℂ] H => A g) i.adjoint_comp_self
  exact congrArg i hi

theorem energy_restrict (D : Set F) (q : F → ℝ)
    (P : ℝ → F →L[ℂ] F) (M : ℝ) (hP : EnergyFamily D q P M)
    (i : H →ₗᵢ[ℂ] F) (hinv : ∀ t, 0 ≤ t → ∀ f, P t (i f) ∈ Set.range i) :
    EnergyFamily (i ⁻¹' D) (q ∘ i) (fun t => compress i (P t)) M := by
  have ha (t : ℝ) (ht : 0 ≤ t) (f : H) := compress_action i (P t) (hinv t ht) f
  have hi (t : ℝ) (ht : 0 ≤ t) (f g : H) :
      inner ℂ g (compress i (P t) f) = inner ℂ (i g) (P t (i f)) := by
    rw [← ha t ht f, i.inner_map_map]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext f
    change i.toContinuousLinearMap.adjoint (P 0 (i f)) = f
    rw [hP.1]
    exact congrArg (fun A : H →L[ℂ] H => A f) i.adjoint_comp_self
  · intro s t hs ht
    ext f
    apply i.injective
    rw [ContinuousLinearMap.comp_apply, ha (s+t) (add_nonneg hs ht), ha s hs,
      ha t ht, hP.2.1 s t hs ht]
    rfl
  · intro f
    exact i.toContinuousLinearMap.adjoint.continuous.comp (hP.2.2.1 (i f))
  · intro t ht
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro f g
    change inner ℂ (compress i (P t) f) g = inner ℂ f (compress i (P t) g)
    rw [← i.inner_map_map (compress i (P t) f) g, ha t ht]
    exact ((hP.2.2.2.1 t ht).isSymmetric (i f) (i g)).trans (hi t ht g f).symm
  · intro t ht f
    rw [← i.norm_map (compress i (P t) f), ha t ht]
    simpa only [i.norm_map] using hP.2.2.2.2.1 t ht (i f)
  · intro f
    simp only [mem_preimage]
    rw [← hP.2.2.2.2.2.1 (i f)]
    constructor <;> rintro ⟨C, hC, hCt⟩ <;> refine ⟨C, hC, fun t ht ht1 => ?_⟩
    · simpa only [i.norm_map, ← hi t ht.le] using hCt t ht ht1
    · simpa only [i.norm_map, ← hi t ht.le] using hCt t ht ht1
  · intro f hf
    apply (hP.2.2.2.2.2.2 (i f) hf).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [i.norm_map, ← hi t (le_of_lt ht)]

theorem energy_identifies_heat (D : Set F) (q : F → ℝ)
    (P : ℝ → F →L[ℂ] F) (M : ℝ) (hM : 0 ≤ M)
    (hP : EnergyFamily D q P M) (i : H →ₗᵢ[ℂ] F)
    (hinv : ∀ t, 0 ≤ t → ∀ f, P t (i f) ∈ Set.range i)
    (L : Hamiltonian H I) (hL : HeatRegular L)
    (hdom : ∀ f, i f ∈ D ↔ f ∈ formDomain L)
    (hval : ∀ f ∈ formDomain L, q (i f) = formValue L f)
    (t : ℝ) (ht : 0 < t) :
    (heat L t).comp i.toContinuousLinearMap.adjoint =
      i.toContinuousLinearMap.adjoint.comp (P t) ∧
      ∀ f, i (heat L t f) = P t (i f) := by
  have hr := energy_restrict D q P M hP i hinv
  have hs : Contrib.WSFK.SpectralEnergyFamily L (fun u => compress i (P u)) M := by
    refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, ?_, ?_⟩
    · intro f
      exact (hr.2.2.2.2.2.1 f).trans (hdom f)
    · intro f hf
      simpa only [Function.comp_apply, hval f hf] using
        hr.2.2.2.2.2.2 f ((hdom f).mpr hf)
  have he := WSFK02.SpectralEnergyUniquenessStatement_holds H I L hL
    (fun u => compress i (P u)) M hM hs t ht
  have hact (f : H) : i (heat L t f) = P t (i f) := by
    rw [← he]
    exact compress_action i (P t) (hinv t ht.le) f
  refine ⟨?_, hact⟩
  have hself : IsSelfAdjoint (compress i (P t)) := hr.2.2.2.1 t ht.le
  have hlself : IsSelfAdjoint (heat L t) := he ▸ hself
  have hadj := congrArg ContinuousLinearMap.adjoint
    (show i.toContinuousLinearMap.comp (heat L t) = (P t).comp i.toContinuousLinearMap
      from ContinuousLinearMap.ext hact)
  simpa only [ContinuousLinearMap.adjoint_comp, hlself.isSymmetric.clm_adjoint_eq,
    (hP.2.2.2.1 t ht.le).isSymmetric.clm_adjoint_eq] using hadj

end SFLean.Full.W.RESID313
