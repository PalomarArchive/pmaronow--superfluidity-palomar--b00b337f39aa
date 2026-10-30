module

public import SFLean.Full.Response.TraceNodes
public import Mathlib.Analysis.InnerProductSpace.JointEigenspace
public import Mathlib.Analysis.Matrix.Hermitian

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.W.WRX025

open Module.End

/-- A commuting family of symmetric maps has a common orthonormal eigenbasis. -/
theorem jointEigenbasis {ι : Type*} (d : ℕ)
    (T : ι → Module.End ℂ (EuclideanSpace ℂ (Fin d)))
    (hT : ∀ b, (T b).IsSymmetric) (hC : ∀ b c, Commute (T b) (T c)) :
    ∃ e : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d)),
      ∃ p : ι → Fin d → ℝ, ∀ b i, T b (e i) = (p b i : ℂ) • e i := by
  classical
  let V : (ι → ℂ) → Submodule ℂ (EuclideanSpace ℂ (Fin d)) :=
    fun χ => ⨅ b, eigenspace (T b) (χ b)
  have hd : DirectSum.IsInternal V :=
    LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT
      (fun b c _ => hC b c)
  let := hd.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hd' : DirectSum.IsInternal (fun χ : {χ // V χ ≠ ⊥} => V χ) :=
    DirectSum.isInternal_ne_bot_iff.mpr hd
  have ho := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT).comp
    (Subtype.coe_injective (p := fun χ => V χ ≠ ⊥))
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
  let e := hd'.subordinateOrthonormalBasis hn ho
  let χ : Fin d → ι → ℂ := fun i => (hd'.subordinateOrthonormalBasisIndex hn i ho).val
  have hm (b : ι) (i : Fin d) : e i ∈ eigenspace (T b) (χ i b) := by
    have hmem := hd'.subordinateOrthonormalBasis_subordinate hn i ho
    exact (Submodule.mem_iInf _).mp hmem b
  have hr (b : ι) (i : Fin d) : ((χ i b).re : ℂ) = χ i b := by
    apply RCLike.conj_eq_iff_re.mp
    exact (hT b).conj_eigenvalue_eq_self
      (hasEigenvalue_of_hasEigenvector ⟨hm b i, e.orthonormal.ne_zero i⟩)
  refine ⟨e, fun b i => (χ i b).re, ?_⟩
  intro b i
  rw [hr b i]
  exact mem_eigenspace_iff.mp (hm b i)

/-- Simultaneous unitary diagonalization of the three finite momentum matrices. -/
theorem FiniteSimultaneousDiagonalizationStatement_holds :
    SFLean.Full.Response.FiniteSimultaneousDiagonalizationStatement := by
  classical
  intro d P hP hC
  let T : Fin 3 → Module.End ℂ (EuclideanSpace ℂ (Fin d)) :=
    fun b => (P b).toEuclideanLin
  have hT (b : Fin 3) : (T b).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (hP b)
  have hTC (b c : Fin 3) : Commute (T b) (T c) :=
    (hC b c).map (Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin d) ℂ).toBasis)
  obtain ⟨e, p, he⟩ := jointEigenbasis d T hT hTC
  let Q : Matrix (Fin d) (Fin d) ℂ :=
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis.toMatrix e
  have hQ₁ : Q.conjTranspose * Q = 1 :=
    (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_conjTranspose_mul_self e
  have hQ₂ : Q * Q.conjTranspose = 1 :=
    (EuclideanSpace.basisFun (Fin d) ℂ).toMatrix_orthonormalBasis_self_mul_conjTranspose e
  refine ⟨Q, p, hQ₁, hQ₂, ?_⟩
  intro b
  have hPQ : P b * Q = Q * Matrix.diagonal (fun i => (p b i : ℂ)) := by
    ext i j
    change (Matrix.mulVec (P b) ⇑(e j)) i = _
    rw [Matrix.mul_diagonal]
    change (T b (e j)) i = (e j) i * (p b j : ℂ)
    simpa only [PiLp.smul_apply, smul_eq_mul, mul_comm] using
      congrArg (fun v : EuclideanSpace ℂ (Fin d) => v i) (he b j)
  rw [Matrix.mul_assoc, hPQ, ← Matrix.mul_assoc, hQ₁, Matrix.one_mul]

end SFLean.Full.W.WRX025
