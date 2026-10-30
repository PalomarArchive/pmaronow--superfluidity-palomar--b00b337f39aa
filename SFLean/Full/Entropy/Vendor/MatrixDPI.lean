module

public import SFLean.Full.Entropy.Vendor.MatrixModular

@[expose] public section

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0; see LICENSE in this directory.
Provenance: openai/math, commit 1581d4cbdd69a0faf34b2089614fe2a814316a6a.
Source: OAI/MathematicalPhysics/PEPSMove/LogCompression.lean, lines 269–405.
Port: namespace relocation, restricted imports, dependency pruning and file splitting.
-/

namespace SFLean.Full.Entropy.Vendor.QuantumSSA
noncomputable section
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator MatrixOrder Kronecker
open Matrix
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

def petzEmbedding (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ) (A : Matrix m m ℂ)
    (a : Matrix n n ℂ) : Matrix (m × m) (n × n) ℂ :=
  LinearMap.toMatrix' ((vecLE (m:=m)).toLinearMap.comp
    ((LinearMap.mulRight ℂ (CFC.sqrt A)).comp (φ.toAlgHom.toLinearMap.comp
      ((LinearMap.mulRight ℂ (CFC.sqrt a)⁻¹).comp (vecLE (m:=n)).symm.toLinearMap))))

lemma petzEmbedding_mulVec (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ)
    (A : Matrix m m ℂ) (a X : Matrix n n ℂ) :
    petzEmbedding φ A a *ᵥ X.vec = (φ (X*(CFC.sqrt a)⁻¹)*CFC.sqrt A).vec := by
  rw [petzEmbedding,LinearMap.toMatrix'_mulVec]
  rfl

lemma posDef_mul_inv {A : Matrix m m ℂ} (hA : A.PosDef) : A*A⁻¹=1 :=
  Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
lemma posDef_inv_mul {A : Matrix m m ℂ} (hA : A.PosDef) : A⁻¹*A=1 :=
  Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)

lemma sqrt_inv_sandwich {A : Matrix m m ℂ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹*A*(CFC.sqrt A)⁻¹=1 := by
  calc
    _ = (CFC.sqrt A)⁻¹*(CFC.sqrt A*CFC.sqrt A)*(CFC.sqrt A)⁻¹ := by rw [sqrt_square hA]
    _ = 1 := by rw [← mul_assoc,posDef_inv_mul (sqrt_posDef hA),one_mul,
      posDef_mul_inv (sqrt_posDef hA)]
lemma inv_sqrt_square {A : Matrix m m ℂ} (hA : A.PosDef) :
    (CFC.sqrt A)⁻¹*(CFC.sqrt A)⁻¹=A⁻¹ := by
  rw [← Matrix.mul_inv_rev,sqrt_square hA]
lemma sqrt_sandwich_inv {A : Matrix m m ℂ} (hA : A.PosDef) :
    CFC.sqrt A*A⁻¹*CFC.sqrt A=1 := by
  rw [← inv_sqrt_square hA,← mul_assoc,posDef_mul_inv (sqrt_posDef hA),one_mul,
    posDef_inv_mul (sqrt_posDef hA)]

lemma hs_petz_pairing (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ)
    {A : Matrix m m ℂ} {a : Matrix n n ℂ} (hA : A.PosDef) (ha : a.PosDef)
    (hdual : ∀ X, (A*φ X).trace=(a*X).trace) (X Y : Matrix n n ℂ) :
    ((φ (X*(CFC.sqrt a)⁻¹)*CFC.sqrt A).conjTranspose *
      (φ (Y*(CFC.sqrt a)⁻¹)*CFC.sqrt A)).trace = (X.conjTranspose*Y).trace := by
  let T := (CFC.sqrt a)⁻¹
  have hT : T.conjTranspose=T := (sqrt_posDef ha).inv.isHermitian
  have hQ : (CFC.sqrt A).conjTranspose=CFC.sqrt A := (sqrt_posDef hA).isHermitian
  have hstar : (φ (X*T)).conjTranspose=φ (T*X.conjTranspose) := by
    rw [← Matrix.star_eq_conjTranspose,← map_star]
    simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,hT]
  change ((φ (X*T)*CFC.sqrt A).conjTranspose*(φ (Y*T)*CFC.sqrt A)).trace=_
  rw [Matrix.conjTranspose_mul,hQ,hstar]
  have hprod : φ (T*X.conjTranspose)*φ (Y*T)=φ (T*X.conjTranspose*Y*T) := by
    rw [← map_mul]; congr 1; simp only [mul_assoc]
  calc
    (CFC.sqrt A*φ (T*X.conjTranspose)*(φ (Y*T)*CFC.sqrt A)).trace =
        (CFC.sqrt A*(φ (T*X.conjTranspose)*φ (Y*T))*CFC.sqrt A).trace := by
          simp only [mul_assoc]
    _ = (A*φ (T*X.conjTranspose*Y*T)).trace := by
      rw [hprod,Matrix.trace_mul_cycle,sqrt_square hA]
    _ = (a*(T*X.conjTranspose*Y*T)).trace := hdual _
    _ = (T*a*T*(X.conjTranspose*Y)).trace := by
      rw [show a*(T*X.conjTranspose*Y*T)=(a*T*X.conjTranspose*Y)*T by simp only [mul_assoc],
        Matrix.trace_mul_comm]
      simp only [mul_assoc]
    _ = (X.conjTranspose*Y).trace := by rw [show T*a*T=1 from sqrt_inv_sandwich ha,one_mul]

lemma petzEmbedding_isometry (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ)
    {A : Matrix m m ℂ} {a : Matrix n n ℂ} (hA : A.PosDef) (ha : a.PosDef)
    (hdual : ∀ X, (A*φ X).trace=(a*X).trace) :
    (petzEmbedding φ A a).conjTranspose*petzEmbedding φ A a=1 := by
  apply eq_of_vec_pairing
  intro X Y
  have h := pairing_compression (petzEmbedding φ A a) 1 X.vec Y.vec
  simp only [Matrix.mul_one,Matrix.one_mulVec] at h
  rw [h,petzEmbedding_mulVec,petzEmbedding_mulVec,Matrix.one_mulVec,
    Matrix.star_vec_dotProduct_vec,Matrix.star_vec_dotProduct_vec]
  exact hs_petz_pairing φ hA ha hdual X Y

lemma hs_petz_modular (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ)
    {A B : Matrix m m ℂ} {a b : Matrix n n ℂ} (hA : A.PosDef) (ha : a.PosDef)
    (hdual : ∀ X, (B*φ X).trace=(b*X).trace) (X Y : Matrix n n ℂ) :
    ((φ (X*(CFC.sqrt a)⁻¹)*CFC.sqrt A).conjTranspose *
      (B*(φ (Y*(CFC.sqrt a)⁻¹)*CFC.sqrt A)*A⁻¹)).trace =
        (X.conjTranspose*(b*Y*a⁻¹)).trace := by
  let T := (CFC.sqrt a)⁻¹
  let Q := CFC.sqrt A
  have hT : T.conjTranspose=T := (sqrt_posDef ha).inv.isHermitian
  have hQ : Q.conjTranspose=Q := (sqrt_posDef hA).isHermitian
  have hstar : (φ (X*T)).conjTranspose=φ (T*X.conjTranspose) := by
    rw [← Matrix.star_eq_conjTranspose,← map_star]
    simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,hT]
  change ((φ (X*T)*Q).conjTranspose*(B*(φ (Y*T)*Q)*A⁻¹)).trace=_
  rw [Matrix.conjTranspose_mul,hQ,hstar]
  calc
    (Q*φ (T*X.conjTranspose)*(B*(φ (Y*T)*Q)*A⁻¹)).trace =
        (Q*(φ (T*X.conjTranspose)*B*φ (Y*T))*(Q*A⁻¹)).trace := by simp only [mul_assoc]
    _ = ((Q*A⁻¹*Q)*(φ (T*X.conjTranspose)*B*φ (Y*T))).trace := by
      rw [Matrix.trace_mul_cycle]
    _ = (φ (T*X.conjTranspose)*B*φ (Y*T)).trace := by
      rw [show Q*A⁻¹*Q=1 from sqrt_sandwich_inv hA,one_mul]
    _ = (B*φ (Y*T*T*X.conjTranspose)).trace := by
      rw [Matrix.trace_mul_cycle,Matrix.trace_mul_comm,← map_mul]
      congr 2
      simp only [mul_assoc]
    _ = (b*(Y*T*T*X.conjTranspose)).trace := hdual _
    _ = (X.conjTranspose*(b*Y*a⁻¹)).trace := by
      rw [show Y*T*T*X.conjTranspose=Y*(T*T)*X.conjTranspose by simp only [mul_assoc],
        show T*T=a⁻¹ from inv_sqrt_square ha]
      rw [← mul_assoc,Matrix.trace_mul_comm]; simp only [mul_assoc]

lemma petzEmbedding_modular (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ)
    {A B : Matrix m m ℂ} {a b : Matrix n n ℂ} (hA : A.PosDef) (ha : a.PosDef)
    (hdual : ∀ X, (B*φ X).trace=(b*X).trace) :
    (petzEmbedding φ A a).conjTranspose*modular A B*petzEmbedding φ A a=modular a b := by
  apply eq_of_vec_pairing
  intro X Y
  rw [pairing_compression,petzEmbedding_mulVec,petzEmbedding_mulVec,modular_mulVec,modular_mulVec,
    Matrix.star_vec_dotProduct_vec,Matrix.star_vec_dotProduct_vec]
  exact hs_petz_modular φ hA ha hdual X Y

lemma petzEmbedding_sqrt (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ)
    (A : Matrix m m ℂ) {a : Matrix n n ℂ} (ha : a.PosDef) :
    petzEmbedding φ A a *ᵥ (CFC.sqrt a).vec = (CFC.sqrt A).vec := by
  rw [petzEmbedding_mulVec,posDef_mul_inv (sqrt_posDef ha),map_one,one_mul]

                                                                         
                                                                    
theorem relative_entropy_mono_posDef (φ : Matrix n n ℂ →⋆ₐ[ℂ] Matrix m m ℂ)
    {A B : Matrix m m ℂ} {a b : Matrix n n ℂ}
    (hA : A.PosDef) (hB : B.PosDef) (ha : a.PosDef) (hb : b.PosDef)
    (hdualA : ∀ X, (A*φ X).trace=(a*X).trace)
    (hdualB : ∀ X, (B*φ X).trace=(b*X).trace) :
    (a*(CFC.log a-CFC.log b)).trace.re ≤ (A*(CFC.log A-CFC.log B)).trace.re := by
  have h := log_compression (modular A B) (modular_posDef hA hB)
    (petzEmbedding φ A a) (petzEmbedding_isometry φ hA ha hdualA)
  rw [petzEmbedding_modular φ hA ha hdualB] at h
  have hp := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg (CFC.sqrt a).vec
  have hr := RCLike.nonneg_iff.mp hp |>.1
  rw [Matrix.sub_mulVec,dotProduct_sub,pairing_compression,petzEmbedding_sqrt φ A ha,
    modular_log_pairing hA hB,modular_log_pairing ha hb] at hr
  change 0 ≤ ((a*(CFC.log b-CFC.log a)).trace-(A*(CFC.log B-CFC.log A)).trace).re at hr
  simp only [Matrix.mul_sub,Matrix.trace_sub,Complex.sub_re] at hr ⊢
  linarith only [hr]

end
end SFLean.Full.Entropy.Vendor.QuantumSSA
