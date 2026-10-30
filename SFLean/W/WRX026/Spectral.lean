module

public import SFLean.Full.Response.TraceNodes
public import SFLean.Full.Operators.Fix.Reuse.OPW046.HeatSeries
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped BigOperators ComplexConjugate

namespace SFLean.Full.W.WRX026
open SFLean.Full.Operators SFLean.Full.Response SFLean.Full.Defs

section General
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem complete_family_basis (K : Submodule ℂ H) [CompleteSpace K]
    (v : I → H) (hv : Orthonormal ℂ v)
    (hspan : (Submodule.span ℂ (range v)).topologicalClosure = K) :
    ∃ e : HilbertBasis I ℂ K, ∀ i, (e i : H) = v i := by
  classical
  let w : I → K := fun i => ⟨v i, hspan ▸
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩))⟩
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite] at hv ⊢
    exact hv
  have horth : (Submodule.span ℂ (range w))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : (x : H) ∈ (Submodule.span ℂ (range v))ᗮ := by
      apply (Submodule.mem_orthogonal' _ _).mpr
      have hle : Submodule.span ℂ (range v) ≤ (innerSL ℂ (x : H)).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact (Submodule.mem_orthogonal' _ _).mp hx (w i)
          (Submodule.subset_span ⟨i, rfl⟩)
      exact fun u hu => hle hu
    rw [← Submodule.orthogonal_closure, hspan] at hx'
    have hz : (x : H) = 0 := inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp hx' x x.property)
    simpa only [Submodule.mem_bot] using (Subtype.ext hz : x = 0)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hw horth,
    fun i => by simp [HilbertBasis.coe_mkOfOrthogonalEqBot, w]⟩

variable {d : ℕ → ℕ}

def rotate (v : (Σ k, Fin (d k)) → H)
    (Q : (k : ℕ) → Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (i : Σ k, Fin (d k)) : H := ∑ j, Q i.1 j i.2 • v ⟨i.1, j⟩

theorem rotate_orthonormal (v : (Σ k, Fin (d k)) → H)
    (hv : Orthonormal ℂ v) (Q : (k : ℕ) → Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (hQ : ∀ k, (Q k).conjTranspose * Q k = 1) : Orthonormal ℂ (rotate v Q) := by
  classical
  rw [orthonormal_iff_ite] at hv ⊢
  rintro ⟨k, i⟩ ⟨l, j⟩
  by_cases hkl : k = l
  · subst l
    simp only [rotate, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hv]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using congrArg
      (fun M : Matrix (Fin (d k)) (Fin (d k)) ℂ => M i j) (hQ k)
  · simp [rotate, sum_inner, inner_sum, inner_smul_left, inner_smul_right, hv, hkl]

theorem rotate_inverse (v : (Σ k, Fin (d k)) → H)
    (Q : (k : ℕ) → Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (hQ : ∀ k, Q k * (Q k).conjTranspose = 1) (k : ℕ) (j : Fin (d k)) :
    ∑ i, conj (Q k j i) • rotate v Q ⟨k, i⟩ = v ⟨k, j⟩ := by
  classical
  simp only [rotate, Finset.smul_sum, smul_smul]
  refine (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun (i l : Fin (d k)) => (conj (Q k j i) * Q k l i) • v ⟨k, l⟩)).trans ?_
  simp only [← Finset.sum_smul]
  have hentry (l : Fin (d k)) : ∑ i, conj (Q k j i) * Q k l i = if l = j then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, mul_comm] using congrArg
      (fun M : Matrix (Fin (d k)) (Fin (d k)) ℂ => M l j) (hQ k)
  simp [hentry]

theorem rotate_span (v : (Σ k, Fin (d k)) → H)
    (Q : (k : ℕ) → Matrix (Fin (d k)) (Fin (d k)) ℂ)
    (hQ : ∀ k, Q k * (Q k).conjTranspose = 1) :
    Submodule.span ℂ (range (rotate v Q)) = Submodule.span ℂ (range v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨k, i⟩, rfl⟩
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, j⟩, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨k, j⟩, rfl⟩
    rw [← rotate_inverse v Q hQ k j]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, i⟩, rfl⟩)
end General

section Heat
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Fintype ι]

theorem heat_weak_eigenvector (D : Set (FormJet H ι)) q b
    (hu : ∃ u, IsMinmaxEigenfamily D q b u)
    (hsym : ∀ u v, b u v = conj (b v u))
    (t : ℝ) (hfinite : heatSum scalar D q t ≠ ⊤)
    (f : physicalSpace D) (ev : ℝ)
    (hf : (f, (ev : ℂ) • f) ∈ weakGraph D b) :
    heatOperator D q b t (f : H) = (Real.exp (-t * ev) : ℂ) • (f : H) := by
  obtain ⟨u, huD, huf, hue⟩ := hf
  have hs := spectralJets_spec D q b hu
  let v := fun k => scalar (spectralJets D q b k)
  have hc (k : ℕ) :
      ((minmax scalar D q k).toReal : ℂ) * inner ℂ (v k) (f : H) =
        (ev : ℂ) * inner ℂ (v k) (f : H) := by
    have he := hs.2.2.2.2.2 k u huD
    have hf' := hue (spectralJets D q b k) (hs.2.1 k)
    rw [hsym, he, map_mul, Complex.conj_ofReal, ← inner_conj_symm, huf] at hf'
    simpa only [v, Submodule.coe_smul, inner_smul_right, starRingEnd_self_apply] using hf'
  have hterm (k : ℕ) :
      (Real.exp (-t * (minmax scalar D q k).toReal) : ℂ) •
        (inner ℂ (v k) (f : H) • v k) =
      (Real.exp (-t * ev) : ℂ) • (inner ℂ (v k) (f : H) • v k) := by
    by_cases he : (minmax scalar D q k).toReal = ev
    · rw [he]
    · have hi : inner ℂ (v k) (f : H) = 0 := by
        exact (mul_eq_mul_right_iff.mp (hc k)).resolve_left
          (fun h => he (Complex.ofReal_injective h))
      simp [hi]
  obtain ⟨e, he⟩ := complete_family_basis (physicalSpace D) v hs.2.2.1 hs.2.2.2.1
  have hre : HasSum (fun k => inner ℂ (v k) (f : H) • v k) (f : H) := by
    have hr := (e.hasSum_repr f).mapL (physicalSpace D).subtypeL
    simpa only [Submodule.subtypeL_apply, Submodule.coe_smul,
      HilbertBasis.repr_apply_apply, Submodule.coe_inner, he] using hr
  apply (SFLean.Full.Operators.Fix.Reuse.OPW046.heat_hasSum_apply D q b hu t hfinite f).unique
  exact (hre.const_smul (Real.exp (-t * ev) : ℂ)).congr_fun hterm
end Heat

end SFLean.Full.W.WRX026
