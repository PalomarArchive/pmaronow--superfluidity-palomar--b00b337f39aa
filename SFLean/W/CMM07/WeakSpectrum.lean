module

public import SFLean.Full.Operators.Fix.Reuse.OPW062.PositiveShiftedResolvent
public import SFLean.Full.Entropy.Vendor.CompactSpectral
public import SFLean.Full.Thermal.Sandwich.Definitions

@[expose] public section

noncomputable section
open Set
open scoped Topology

namespace SFLean.Full.W.CMM07
open SFLean.Full.Operators SFLean.Full.Thermal.Sandwich
open SFLean.Full.Entropy.Vendor.QuantumTrace

theorem exists_weakEigenjets
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type} [Fintype ι] (D : Set (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ)
    (hq : IsClosedForm D q) (hb : FormPairLaws D b q)
    (hcompact : HasCompactFormEmbedding D) (hdensity : physicalSpace D = ⊤) :
    ∃ (I : Type) (K : Hamiltonian H I) (u : I → FormJet H ι),
      (∀ i, u i ∈ D) ∧ (∀ i, scalar (u i) = K.basis i) ∧
      ∀ i z, z ∈ D → b z (u i) =
        (K.energy i : ℂ) * inner ℂ (scalar z) (K.basis i) := by
  classical
  obtain ⟨c, _hc, R, hR, hRc, hRs, hRi, hRp⟩ :=
    Operators.Fix.Reuse.OPW062.PositiveShiftedResolventStatement_holds D q b hq hb hcompact
  have : CompleteSpace (physicalSpace D) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨I, e, z, he⟩ := exists_eigenbasis hRc hRs
  have hre (i : I) : ((z i).re : ℂ) = z i := by
    apply Complex.conj_eq_iff_re.mp
    exact hRs.conj_eigenvalue_eq_self
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (he i), e.orthonormal.ne_zero i⟩)
  let r : I → ℝ := fun i => (z i).re
  have he' (i : I) : R (e i) = (r i : ℂ) • e i := by
    rw [show (r i : ℂ) = z i from hre i]
    exact he i
  have hr (i : I) : 0 < r i := by
    have hn : 0 ≤ r i :=
      eigenvalue_nonneg_of_nonneg (𝕜 := ℂ) (T := R.toLinearMap)
        (Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr (he' i), e.orthonormal.ne_zero i⟩) hRp
    refine lt_of_le_of_ne hn ?_
    intro hi
    have hz : R (e i) = R 0 := by simp [he', ← hi]
    exact e.orthonormal.ne_zero i (hRi hz)
  let U : physicalSpace D ≃ₗᵢ[ℂ] H :=
    LinearIsometryEquiv.ofSurjective (physicalSpace D).subtypeₗᵢ (by
      intro f
      refine ⟨⟨f, ?_⟩, rfl⟩
      rw [hdensity]
      trivial)
  let B : HilbertBasis I ℂ H := HilbertBasis.ofRepr (U.symm.trans e.repr)
  have hB (i : I) : B i = (e i : H) := rfl
  obtain ⟨_C, _hC, hsolve⟩ := hR
  choose w hw hs _hn hweak using fun i : I => hsolve (e i)
  have hscalar (i : I) : scalar (w i) = (r i : ℂ) • (e i : H) := by
    rw [hs i, he' i]
    rfl
  let u : I → FormJet H ι := fun i => (r i : ℂ)⁻¹ • w i
  obtain ⟨Q, hQ⟩ := hq.2.1
  have hu (i : I) : u i ∈ D := by
    dsimp only [u]
    rw [← hQ]
    apply Q.smul_mem
    change w i ∈ (Q : Set (FormJet H ι))
    rw [hQ]
    exact hw i
  have hri (i : I) : (r i : ℂ) ≠ 0 := by exact_mod_cast (hr i).ne'
  have hus (i : I) : scalar (u i) = (e i : H) := by
    change (r i : ℂ)⁻¹ • scalar (w i) = _
    rw [hscalar, smul_smul, inv_mul_cancel₀ (hri i), one_smul]
  let K : Hamiltonian H I := ⟨B, fun i => (r i)⁻¹ - c⟩
  refine ⟨I, K, u, hu, fun i => (hus i).trans (hB i).symm, ?_⟩
  intro i v hv
  change b v ((r i : ℂ)⁻¹ • w i) =
    (((r i)⁻¹ - c : ℝ) : ℂ) * inner ℂ (scalar v) (B i)
  rw [hb.2.2.2 _ v hv (w i) (hw i), hB,
    Complex.ofReal_sub, Complex.ofReal_inv]
  have hi := hweak i v hv
  rw [hscalar, inner_smul_right] at hi
  rw [eq_sub_of_add_eq hi]
  calc
    (r i : ℂ)⁻¹ * (inner ℂ (scalar v) (e i : H) -
        (c : ℂ) * ((r i : ℂ) * inner ℂ (scalar v) (e i : H))) =
      (r i : ℂ)⁻¹ * inner ℂ (scalar v) (e i : H) -
        (c : ℂ) * ((r i : ℂ)⁻¹ * (r i : ℂ)) *
          inner ℂ (scalar v) (e i : H) := by ring
    _ = ((r i : ℂ)⁻¹ - (c : ℂ)) * inner ℂ (scalar v) (e i : H) := by
      rw [inv_mul_cancel₀ (hri i)]
      ring

end SFLean.Full.W.CMM07
