module

public import SFLean.Full.Operators.Fix.Reuse.OPW064.SpectralBounds

@[expose] public section

noncomputable section
set_option autoImplicit false
open Set
open scoped Topology

namespace SFLean.Full.W.ARM12

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem graph_parseval (D : Submodule ℂ H) (hD : IsClosed (D : Set H))
    (P : H →L[ℂ] G) (hP : Set.InjOn P D)
    (v : ℕ → H) (hv : ∀ i, v i ∈ D)
    (a : ℕ → ℝ) (ha : ∀ i, 0 < a i)
    (ho : Orthonormal ℂ (fun i => P (v i)))
    (x : H) (hx : x ∈ D)
    (hc : P x ∈ (Submodule.span ℂ (range (fun i => P (v i)))).topologicalClosure)
    (he : ∀ i j, inner ℂ (v i) (v j) =
      (a i : ℂ) * inner ℂ (P (v i)) (P (v j)))
    (heX : ∀ i, inner ℂ (v i) x = (a i : ℂ) * inner ℂ (P (v i)) (P x)) :
    HasSum (fun i => a i * ‖inner ℂ (P (v i)) (P x)‖ ^ 2) (‖x‖ ^ 2) := by
  classical
  let S := (Submodule.span ℂ (range (fun i => P (v i)))).topologicalClosure
  let K := (Submodule.span ℂ (insert x (range v))).topologicalClosure
  have hK : K ≤ D := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro z (rfl | ⟨i, rfl⟩)
      · exact hx
      · exact hv i
    · exact hD
  have hscalar : K ≤ S.comap P.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro z (rfl | ⟨i, rfl⟩)
      · exact hc
      · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)
    · exact (Submodule.isClosed_topologicalClosure _).preimage P.continuous
  have hpair (i : ℕ) (z : K) :
      inner ℂ (v i) (z : H) = (a i : ℂ) * inner ℂ (P (v i)) (P (z : H)) := by
    let f := innerSL ℂ (v i) - (a i : ℂ) • (innerSL ℂ (P (v i))).comp P
    have hf : K ≤ f.ker := by
      apply Submodule.topologicalClosure_minimal
      · apply Submodule.span_le.mpr
        rintro w (hw | ⟨j, rfl⟩)
        · subst w
          change inner ℂ (v i) x - (a i : ℂ) * inner ℂ (P (v i)) (P x) = 0
          exact sub_eq_zero.mpr (heX i)
        · change inner ℂ (v i) (v j) -
            (a i : ℂ) * inner ℂ (P (v i)) (P (v j)) = 0
          exact sub_eq_zero.mpr (he i j)
      · exact f.isClosed_ker
    exact sub_eq_zero.mp (hf z.property)
  let d : ℕ → ℝ := fun i => Real.sqrt (a i)
  have hd (i : ℕ) : 0 < d i := Real.sqrt_pos.mpr (ha i)
  have hd2 (i : ℕ) : d i ^ 2 = a i := Real.sq_sqrt (ha i).le
  let w : ℕ → K := fun i =>
    (d i : ℂ)⁻¹ • ⟨v i, Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_insert_of_mem _ ⟨i, rfl⟩))⟩
  have hw : Orthonormal ℂ w := by
    rw [orthonormal_iff_ite]
    intro i j
    change inner ℂ ((d i : ℂ)⁻¹ • v i) ((d j : ℂ)⁻¹ • v j) = _
    rw [inner_smul_left, inner_smul_right, he, orthonormal_iff_ite.mp ho]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, mul_one, map_inv₀, Complex.conj_ofReal]
      have hdz : (d i : ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
      have hsq : (a i : ℂ) = (d i : ℂ) ^ 2 := by exact_mod_cast (hd2 i).symm
      rw [hsq]
      field_simp
    · simp [hij]
  let : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure _
  have hz : (Submodule.span ℂ (range w))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro z hz
    have hzero (i : ℕ) : inner ℂ (P (v i)) (P (z : H)) = 0 := by
      have h := (Submodule.mem_orthogonal _ _).mp hz (w i)
        (Submodule.subset_span ⟨i, rfl⟩)
      change inner ℂ ((d i : ℂ)⁻¹ • v i) (z : H) = 0 at h
      rw [inner_smul_left, hpair i z] at h
      have hdC : star ((d i : ℂ)⁻¹) ≠ 0 := by
        simp only [map_inv₀, Complex.star_def, Complex.conj_ofReal, ne_eq,
          inv_eq_zero, Complex.ofReal_eq_zero]
        exact (hd i).ne'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hdC)).resolve_left
        (by exact_mod_cast (ha i).ne')
    have horth : P (z : H) ∈ Sᗮ := by
      change P (z : H) ∈
        (Submodule.span ℂ (range (fun i => P (v i)))).topologicalClosureᗮ
      rw [Submodule.orthogonal_closure]
      apply (Submodule.mem_orthogonal _ _).mpr
      intro y hy
      have hle : Submodule.span ℂ (range (fun i => P (v i))) ≤
          (innerSL ℂ (P (z : H))).ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        exact inner_eq_zero_symm.mp (hzero i)
      exact inner_eq_zero_symm.mp (hle hy)
    have hpz : P (z : H) = 0 := inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp horth _ (hscalar z.property))
    have hzz : (z : H) = 0 := hP (hK z.property) D.zero_mem (by simpa using hpz)
    change z = 0
    exact Subtype.ext hzz
  let xK : K := ⟨x, Submodule.le_topologicalClosure _
    (Submodule.subset_span (mem_insert x (range v)))⟩
  have hxc : xK ∈ (Submodule.span ℂ (range w)).topologicalClosure := by
    rw [Submodule.topologicalClosure_eq_top_iff.mpr hz]
    trivial
  have hs := SFLean.Full.Operators.Fix.Reuse.OPW064.parseval_on_closure w hw xK hxc
  have hcoeff (i : ℕ) :
      ‖inner ℂ (w i) xK‖ ^ 2 = a i * ‖inner ℂ (P (v i)) (P x)‖ ^ 2 := by
    change ‖inner ℂ ((d i : ℂ)⁻¹ • v i) x‖ ^ 2 = _
    rw [inner_smul_left, heX i]
    simp only [map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd i), abs_of_pos (ha i),
      mul_pow, inv_pow]
    rw [← hd2 i]
    field_simp
  have hnorm : ‖xK‖ = ‖x‖ := rfl
  simpa only [hcoeff, hnorm] using hs

end SFLean.Full.W.ARM12
