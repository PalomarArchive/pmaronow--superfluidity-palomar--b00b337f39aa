module

public import SFLean.W.SDX021.FormDomain

@[expose] public section

/-! The spectral form under a finite change of frame. -/
noncomputable section

open scoped BigOperators Matrix

namespace SFLean.Full.W.SDX021

open SFLean.Full.Thermal.Sandwich

variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

lemma formPair_sum_right (K : Hamiltonian H I)
    (hsum : FormDomainPairSummabilityStatement K) (hK : HeatRegular K)
    {J : Type*} [Fintype J] (f : H) (hf : f ∈ formDomain K)
    (v : J → H) (hv : ∀ j, v j ∈ formDomain K) (c : J → ℂ) :
    formPair K f (∑ j, c j • v j) = ∑ j, c j * formPair K f (v j) := by
  classical
  calc
    formPair K f (∑ j, c j • v j) =
        ∑' i, ∑ j, c j * ((K.energy i : ℂ) * star (inner ℂ (K.basis i) f) *
          inner ℂ (K.basis i) (v j)) := by
      apply tsum_congr
      intro i
      simp only [inner_sum, inner_smul_right, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, ∑' i, c j * ((K.energy i : ℂ) * star (inner ℂ (K.basis i) f) *
          inner ℂ (K.basis i) (v j)) :=
      Summable.tsum_finsetSum (fun j _ => (hsum hK f hf (v j) (hv j)).mul_left _)
    _ = ∑ j, c j * formPair K f (v j) := by
      simp only [tsum_mul_left, formPair]

lemma formPair_sum_left (K : Hamiltonian H I)
    (hsum : FormDomainPairSummabilityStatement K) (hK : HeatRegular K)
    {J : Type*} [Fintype J] (v : J → H) (hv : ∀ j, v j ∈ formDomain K)
    (c : J → ℂ) (g : H) (hg : g ∈ formDomain K) :
    formPair K (∑ j, c j • v j) g = ∑ j, star (c j) * formPair K (v j) g := by
  classical
  calc
    formPair K (∑ j, c j • v j) g =
        ∑' i, ∑ j, star (c j) * ((K.energy i : ℂ) *
          star (inner ℂ (K.basis i) (v j)) * inner ℂ (K.basis i) g) := by
      apply tsum_congr
      intro i
      simp only [inner_sum, inner_smul_right, star_sum, star_mul,
        Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∑ j, ∑' i, star (c j) * ((K.energy i : ℂ) *
          star (inner ℂ (K.basis i) (v j)) * inner ℂ (K.basis i) g) :=
      Summable.tsum_finsetSum (fun j _ => (hsum hK (v j) (hv j) g hg).mul_left _)
    _ = ∑ j, star (c j) * formPair K (v j) g := by
      simp only [tsum_mul_left, formPair]

lemma formMatrix_change (K : Hamiltonian H I)
    (hsum : FormDomainPairSummabilityStatement K) (hK : HeatRegular K)
    {k : ℕ} (v : Fin k → H) (hv : ∀ i, v i ∈ formDomain K)
    (C : Matrix (Fin k) (Fin k) ℂ) :
    formMatrix K (fun j => ∑ i, C i j • v i) = Cᴴ * formMatrix K v * C := by
  ext i j
  change formPair K (∑ a, C a i • v a) (∑ b, C b j • v b) = _
  rw [formPair_sum_left K hsum hK v hv (fun a => C a i) _
    (formDomain_sum K v hv (fun b => C b j))]
  simp_rw [formPair_sum_right K hsum hK _ (hv _) v hv]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, formMatrix, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

end SFLean.Full.W.SDX021
