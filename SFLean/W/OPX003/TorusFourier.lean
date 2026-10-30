module

public import SFLean.W.OPW007.TorusInjective
public import OAI.Analysis.HardSphere.Fourier.CharacterDerivativeFactor
public import SFLean.Full.Operators.Fix.Reuse.OPW064.SpectralBounds
public import SFLean.Full.Operators.Heat

@[expose] public section

noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace SFLean.Full.W.OPX003

open SFLean.Full.Operators

theorem character_ne_zero (N : ℕ) (L : Length) (k : Direction N → ℤ) :
    OAI.HardSphere.characterL2 N L k ≠ 0 := by
  intro hz
  have he : OAI.HardSphere.configurationCharacter N L k = 0 :=
    (ContinuousMap.toLp_injective (p := 2)
      (MeasureSpace.volume : Measure (Configuration N L)) (𝕜 := ℂ))
      (hz.trans (map_zero _).symm)
  have hn := OAI.HardSphere.configurationCharacter_norm N L k 0
  rw [he] at hn
  simp at hn

theorem character_factor_injective (L : Length) :
    Function.Injective (OAI.HardSphere.characterDerivativeFactor L) := by
  intro m n h
  have hL : (L.val : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr L.property.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h' : (m : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hπ)
      Complex.I_ne_zero)
    exact (div_left_inj' hL).mp h
  exact_mod_cast h'

theorem character_factor_conj (L : Length) (n : ℤ) :
    conj (OAI.HardSphere.characterDerivativeFactor L n) =
      -OAI.HardSphere.characterDerivativeFactor L n := by
  simp [OAI.HardSphere.characterDerivativeFactor, map_ofNat, neg_div]

theorem character_inner_zero (N : ℕ) (L : Length)
    (k l : Direction N → ℤ) (hkl : k ≠ l) :
    inner ℂ (OAI.HardSphere.characterL2 N L k)
      (OAI.HardSphere.characterL2 N L l) = 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.mp hkl
  have hu : (OAI.HardSphere.characterTest N L (-1) (by norm_num) l).jet ∈
      OAI.HardSphere.dirichletDomain N L (-1) :=
    subset_closure ⟨_, rfl⟩
  have h := OAI.HardSphere.character_weak_derivative hu k p
  rw [OAI.HardSphere.characterTest_jet, inner_smul_right, character_factor_conj,
    neg_neg] at h
  exact (mul_left_inj' (sub_ne_zero.mpr
    (fun he => hp ((character_factor_injective L) he.symm)))).mp
    (by linear_combination h)

def normalizedCharacter (N : ℕ) (L : Length) (k : Direction N → ℤ) :
    OAI.HardSphere.ScalarL2 N L :=
  ((‖OAI.HardSphere.characterL2 N L k‖⁻¹ : ℝ) : ℂ) • OAI.HardSphere.characterL2 N L k

theorem normalizedCharacter_orthonormal (N : ℕ) (L : Length) :
    Orthonormal ℂ (normalizedCharacter N L) := by
  constructor
  · intro k
    simp [normalizedCharacter, norm_smul, character_ne_zero N L k]
  · intro k l hkl
    simp [normalizedCharacter, inner_smul_left, inner_smul_right,
      character_inner_zero N L k l hkl]

theorem normalizedCharacter_span_dense (N : ℕ) (L : Length) :
    (Submodule.span ℂ (range (normalizedCharacter N L))).topologicalClosure = ⊤ := by
  have heq : Submodule.span ℂ (range (normalizedCharacter N L)) =
      Submodule.span ℂ (range (OAI.HardSphere.characterL2 N L)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k))
    · apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      have h := Submodule.smul_mem
        (Submodule.span ℂ (range (normalizedCharacter N L)))
        (‖OAI.HardSphere.characterL2 N L k‖ : ℂ)
        (Submodule.subset_span (mem_range_self k))
      simpa [normalizedCharacter, smul_smul, ← Complex.ofReal_mul,
        norm_ne_zero_iff.mpr (character_ne_zero N L k)] using h
  rw [heq]
  exact OAI.HardSphere.characterL2_span_dense N L

theorem normalizedCharacter_weak_derivative {N : ℕ} {L : Length} {a : ℝ}
    {u : TorusJet N L} (hu : u ∈ torusFormDomain N L a)
    (k : Direction N → ℤ) (p : Direction N) :
    inner ℂ (normalizedCharacter N L k) (OPW007.scalarTransport N L (gradient u p)) =
      OAI.HardSphere.characterDerivativeFactor L (k p) *
        inner ℂ (normalizedCharacter N L k) (OPW007.scalarTransport N L (scalar u)) := by
  have h := OAI.HardSphere.character_weak_derivative
    (OPW007.donorJet_mem_dirichlet hu) k p
  change inner ℂ (OAI.HardSphere.characterL2 N L k)
    (OPW007.scalarTransport N L (gradient u p)) = _ at h
  rw [character_factor_conj, neg_neg] at h
  simp only [normalizedCharacter, inner_smul_left, h, OPW007.donorJet]
  ring

theorem character_factor_norm_sq (L : Length) (n : ℤ) :
    ‖OAI.HardSphere.characterDerivativeFactor L n‖ ^ 2 =
      (2 * Real.pi * n / L.val) ^ 2 := by
  simp only [OAI.HardSphere.characterDerivativeFactor, norm_div, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
    mul_one, Complex.norm_intCast, div_pow, mul_pow, sq_abs, Nat.cast_ofNat]
  norm_num

theorem freeTorusEnergy_eq (N : ℕ) (L : Length) (k : Direction N → ℤ) :
    freeTorusEnergy N L k = OAI.HardSphere.fourierEnergy N L k := by
  unfold freeTorusEnergy OAI.HardSphere.fourierEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem torus_fourier_tail {N : ℕ} {L : Length} {a : ℝ}
    (e : ℕ ≃ (Direction N → ℤ))
    (he : Monotone (fun k => freeTorusEnergy N L (e k)))
    (k : ℕ) (u : TorusJet N L) (hu : u ∈ torusFormDomain N L a)
    (hz : ∀ i < k, inner ℂ (normalizedCharacter N L (e i))
      (OPW007.scalarTransport N L (scalar u)) = 0) :
    freeTorusEnergy N L (e k) * ‖scalar u‖ ^ 2 ≤ kinetic u := by
  let v : ℕ → OAI.HardSphere.ScalarL2 N L := fun i => normalizedCharacter N L (e i)
  let f := OPW007.scalarTransport N L (scalar u)
  let g := fun p => OPW007.scalarTransport N L (gradient u p)
  have ho : Orthonormal ℂ v := (normalizedCharacter_orthonormal N L).comp e e.injective
  have hd : (Submodule.span ℂ (range v)).topologicalClosure = ⊤ := by
    rw [show range v = range (normalizedCharacter N L) from
      e.surjective.range_comp (normalizedCharacter N L)]
    exact normalizedCharacter_span_dense N L
  have hp := Operators.Fix.Reuse.OPW064.parseval_on_complete_closure
    v ho f (by rw [hd]; exact Submodule.mem_top)
  let mass : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, ‖inner ℂ (v i) f‖ ^ 2
  have hm : Filter.Tendsto mass Filter.atTop (nhds (‖scalar u‖ ^ 2)) := by
    simpa only [f, (OPW007.scalarTransport N L).norm_map] using hp.tendsto_sum_nat
  have hpoint (i : ℕ) : freeTorusEnergy N L (e i) * ‖inner ℂ (v i) f‖ ^ 2 =
      ∑ p : Direction N, ‖inner ℂ (v i) (g p)‖ ^ 2 := by
    rw [freeTorusEnergy_eq]
    unfold OAI.HardSphere.fourierEnergy
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [v, f, g]
    rw [normalizedCharacter_weak_derivative hu, norm_mul, mul_pow,
      character_factor_norm_sq]
    norm_num
  have hb (n : ℕ) : freeTorusEnergy N L (e k) * mass n ≤ kinetic u := by
    calc
      freeTorusEnergy N L (e k) * mass n =
          ∑ i ∈ Finset.range n, freeTorusEnergy N L (e k) * ‖inner ℂ (v i) f‖ ^ 2 :=
        Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range n, freeTorusEnergy N L (e i) * ‖inner ℂ (v i) f‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i < k
        · simp only [show inner ℂ (v i) f = 0 from hz i hi, norm_zero,
            zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
        · exact mul_le_mul_of_nonneg_right (he (Nat.le_of_not_gt hi)) (sq_nonneg _)
      _ = ∑ p : Direction N, ∑ i ∈ Finset.range n, ‖inner ℂ (v i) (g p)‖ ^ 2 := by
        simp_rw [hpoint]
        exact Finset.sum_comm
      _ ≤ ∑ p : Direction N, ‖g p‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro p _
        exact ho.sum_inner_products_le (g p)
      _ = kinetic u := by
        simp only [g, (OPW007.scalarTransport N L).norm_map, kinetic]
  exact le_of_tendsto (hm.const_mul _) (Filter.Eventually.of_forall hb)

end SFLean.Full.W.OPX003
