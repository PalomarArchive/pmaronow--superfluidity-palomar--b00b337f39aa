module

public import SFLean.W.DEDUP11.Compression

@[expose] public section

noncomputable section
open Classical Set
open scoped ENNReal BigOperators ComplexConjugate

namespace SFLean.Full.W.DEDUP11
open SFLean.Full.Thermal.Energy

theorem finite_jensen {n : ℕ} (A : EuclideanSpace ℂ (Fin n) →ₗ[ℂ]
    EuclideanSpace ℂ (Fin n))
    (B : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)))
    (a : Fin n → ℝ) (he : ∀ i, A (B i) = (a i : ℂ) • B i)
    (T : ℝ) (_hT : 0 < T) (x : EuclideanSpace ℂ (Fin n)) (hx : ‖x‖ = 1) :
    Real.exp (-(inner ℂ x (A x)).re / T) ≤
      ∑ r, Real.exp (-a r / T) * ‖inner ℂ (B r) x‖ ^ 2 := by
  have hdiag : (inner ℂ x (A x)).re =
      ∑ r, a r * ‖inner ℂ (B r) x‖ ^ 2 := by
    calc
      _ = (inner ℂ (∑ r, B.repr x r • B r)
          (A (∑ r, B.repr x r • B r))).re := by rw [B.sum_repr]
      _ = _ := by
        simpa only [B.repr_apply_apply] using
          SFLean.Full.W.MGX030.quadratic_eigen_sum A B.orthonormal a he (B.repr x)
  have hw : (∑ r, ‖inner ℂ (B r) x‖ ^ 2) = 1 := by
    rw [B.sum_sq_norm_inner_right, hx, one_pow]
  have h := convexOn_exp.map_sum_le
    (t := Finset.univ) (w := fun r => ‖inner ℂ (B r) x‖ ^ 2)
    (p := fun r => -a r / T) (fun _ _ => sq_nonneg _) hw
    (fun _ _ => Set.mem_univ _)
  have heq : (∑ r, ‖inner ℂ (B r) x‖ ^ 2 * (-a r / T)) =
      -(inner ℂ x (A x)).re / T := by
    rw [hdiag, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro r _
    ring
  simp only [smul_eq_mul] at h
  rw [heq] at h
  simpa only [mul_comm] using h

set_option maxHeartbeats 800000 in
theorem finite_bessel_heat_le {g : Geometry} {j : ℕ}
    (Q : Submodule ℂ (Jet g j))
    (hinj : Set.InjOn Prod.fst (Q : Set (Jet g j)))
    (W : Point → ℝ) (hW : boundedField W)
    {I : Type*} [Fintype I] (u : I → Q)
    (hunit : ∀ i, ‖(u i : Jet g j).1‖ = 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hframe : ∀ z : Scalar g j,
      ∑ i, ‖inner ℂ z (u i : Jet g j).1‖ ^ 2 ≤ C * ‖z‖ ^ 2)
    (T : ℝ) (hT : 0 < T) :
    (∑ i, ENNReal.ofReal (Real.exp (-fieldEnergy W (u i : Jet g j) / T))) ≤
      ENNReal.ofReal C *
        ∑' k, heatWeight T (minmaxOn (Q : Set (Jet g j)) (fieldEnergy W) k) := by
  let E : Submodule ℂ (Jet g j) :=
    Submodule.span ℂ (range (fun i => (u i : Jet g j)))
  have hEQ : E ≤ Q := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (u i).property)
  have : FiniteDimensional ℂ E :=
    FiniteDimensional.span_of_finite ℂ (finite_range (fun i => (u i : Jet g j)))
  let s : E →ₗ[ℂ] Scalar g j :=
    (LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j)).comp E.subtype
  have hs : Function.Injective s := by
    intro x y hxy
    exact Subtype.ext (hinj (hEQ x.property) (hEQ y.property) hxy)
  let e : E ≃ₗ[ℂ] s.range := LinearEquiv.ofInjective s hs
  let n := Module.finrank ℂ s.range
  let b : OrthonormalBasis (Fin n) ℂ s.range := stdOrthonormalBasis ℂ s.range
  let v : Fin n → Q := fun r => ⟨(e.symm (b r)).val, hEQ (e.symm (b r)).property⟩
  have hv (r : Fin n) : (v r : Jet g j).1 = (b r).val := by
    change s (e.symm (b r)) = (b r).val
    exact LinearEquiv.ofInjective_symm_apply (f := s) (h := hs) (b r)
  have hon : Orthonormal ℂ (fun r => (v r : Jet g j).1) := by
    convert b.orthonormal.comp_linearIsometry s.range.subtypeₗᵢ using 1
    funext r
    exact hv r
  let L : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] Jet g j :=
    Q.subtype.comp (combination Q v)
  have hL : ∀ x, ‖(L x).1‖ = ‖x‖ := combination_scalar_isometry Q v hon
  let F : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] Scalar g j :=
    { toLinearMap := (LinearMap.fst ℂ (Scalar g j) (Direction j → Scalar g j)).comp L
      norm_map' := hL }
  have huE (i : I) : (u i : Jet g j) ∈ E := Submodule.subset_span (mem_range_self i)
  let y : I → s.range := fun i => e ⟨u i, huE i⟩
  let x : I → EuclideanSpace ℂ (Fin n) := fun i => b.repr (y i)
  have hcoords (i : I) : L (x i) = (u i : Jet g j) := by
    apply hinj (combination Q v (x i)).property (u i).property
    rw [combination_coe]
    rw [SFLean.Full.W.THW005.scalar_sum]
    simp_rw [hv]
    have h := congrArg Subtype.val (b.sum_repr (y i))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, x, y, e,
      LinearEquiv.ofInjective_apply, s, LinearMap.comp_apply,
      Submodule.subtype_apply, LinearMap.fst_apply] using h
  have hx (i : I) : ‖x i‖ = 1 := by rw [← hL (x i), hcoords i, hunit i]
  let A := compressedPair Q W hW v
  have hq : ∀ z, fieldEnergy W (L z) = (inner ℂ z (A z)).re :=
    compressedPair_energy Q W hW v
  have hA := compressedPair_symmetric Q W hW v
  let B := (hA.eigenvectorBasis finrank_euclideanSpace_fin).reindex Fin.revPerm
  let a : Fin n → ℝ := fun r => hA.eigenvalues finrank_euclideanSpace_fin r.rev
  have ha : Monotone a := by
    intro i k hik
    exact hA.eigenvalues_antitone finrank_euclideanSpace_fin (Fin.rev_le_rev.mpr hik)
  have he : ∀ r, A (B r) = (a r : ℂ) • B r := by
    intro r
    dsimp only [B, a]
    rw [OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    convert hA.apply_eigenvectorBasis finrank_euclideanSpace_fin r.rev using 1
  have hcoeff (r : Fin n) : (∑ i, ‖inner ℂ (B r) (x i)‖ ^ 2) ≤ C := by
    have h := hframe (F (B r))
    have hFx (i : I) : F (x i) = (u i : Jet g j).1 := congrArg Prod.fst (hcoords i)
    simp_rw [← hFx, F.inner_map_map] at h
    simpa only [F.norm_map, B.norm_eq_one, one_pow, mul_one] using h
  have hjensen (i : I) : Real.exp (-fieldEnergy W (u i : Jet g j) / T) ≤
      ∑ r, Real.exp (-a r / T) * ‖inner ℂ (B r) (x i)‖ ^ 2 := by
    rw [← hcoords i, hq]
    exact finite_jensen A B a he T hT (x i) (hx i)
  have hsum : (∑ i, Real.exp (-fieldEnergy W (u i : Jet g j) / T)) ≤
      C * ∑ r, Real.exp (-a r / T) := by
    calc
      _ ≤ ∑ i, ∑ r, Real.exp (-a r / T) * ‖inner ℂ (B r) (x i)‖ ^ 2 :=
        Finset.sum_le_sum (fun i _ => hjensen i)
      _ = ∑ r, Real.exp (-a r / T) * ∑ i, ‖inner ℂ (B r) (x i)‖ ^ 2 := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ r, Real.exp (-a r / T) * C :=
        Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (hcoeff r) (Real.exp_nonneg _))
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have htrace := compressed_heat_le Q W hW v hon B a ha he T hT
  calc
    _ = ENNReal.ofReal (∑ i, Real.exp (-fieldEnergy W (u i : Jet g j) / T)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.exp_nonneg _)).symm
    _ ≤ ENNReal.ofReal (C * ∑ r, Real.exp (-a r / T)) := ENNReal.ofReal_le_ofReal hsum
    _ = ENNReal.ofReal C * (∑ r, ENNReal.ofReal (Real.exp (-a r / T))) := by
      rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg (fun r _ => Real.exp_nonneg _)]
    _ ≤ _ := mul_le_mul_right htrace _

end SFLean.Full.W.DEDUP11
