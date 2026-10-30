module

public import SFLean.W.RESID407.OneParticle
public import SFLean.W.RESID407.Domain
public import SFLean.W.RESID407.Permutation
public import SFLean.Full.Contrib.RESID407.Tensor
public import SFLean.W.RESID323.Tensor
public import SFLean.W.RESID202.Scaling
public import SFLean.W.DEDUP12.BaseCases

@[expose] public section

noncomputable section
open Set
open scoped BigOperators

namespace SFLean.Full.W.RESID407
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID202
open SFLean.Full.Contrib.RESID01 SFLean.Full.Contrib.RESID316
open SFLean.Full.Contrib.RESID323 SFLean.Full.Contrib.RESID407

 theorem complete_local_modes (g : Geometry) (hg : geometryValid g) (O : Set Point)
    (hO : IsOpen O) (hne : ∃ u ∈ formDomain g 0 1 O true, u ≠ 0) :
    ∃ e : ℕ → ℝ, ∃ v : ℕ → Jet g 1, OneParticleModes g O e v ∧ LocalComplete g O v := by
  apply complete_modes_of_infinite g hg O
  cases g with
  | torus L => exact SFLean.Full.W.RESID320.torus_local_infinite L O hne
  | container U => exact SFLean.Full.W.RESID320.container_local_infinite U O hg.1.1 hO hne

theorem scaled_level (a : ℝ) (ha : 0 < a) (g : Geometry) (O : Set Point)
    (e : ℕ → ℝ) (v : ℕ → Jet g 1) (hv : OneParticleModes g O e v) (k : ℕ) :
    oneParticleLevel g O a k = ((a * e k : ℝ) : EReal) := by
  unfold oneParticleLevel
  rw [SFLean.Full.W.RESID202.minmaxOn_positive_scale _ _ a ha, hv.2.1 k, ← EReal.coe_mul]

theorem FreeTensorModesStatement_of_tensor_nodes
    (hw : LocalTensorCoreTestingStatement) (ht : LocalTensorTotalStatement)
    (hz : ZeroLocalTensorCoreStatement) :
    SFLean.Full.Contrib.RESID4.FreeTensorModesStatement := by
  intro a ha g hg O hO hfin j hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  by_cases hne : ∃ u ∈ formDomain g 0 1 O true, u ≠ 0
  · obtain ⟨e, v, hv, hc⟩ := complete_local_modes g hg O hO hne
    have hlevel (k : ℕ) : oneParticleLevel g O a k = ((a * e k : ℝ) : EReal) :=
      scaled_level a ha g O e v hv k
    let idx : ℕ → Mode g O a := fun k => ⟨k, by rw [hlevel]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩⟩
    let V : ProductMode g O a (n+1) → Jet g (n+1) :=
      fun m => productJet v n (fun i => (m i).val)
    refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
    · have ho := SFLean.Full.W.RESID323.productScalar_orthonormal (fun k => (v k).1) hv.1 n
      have hi : Function.Injective (fun m : ProductMode g O a (n+1) => fun i => (m i).val) := by
        intro m l h
        funext i
        apply Subtype.ext
        exact congrFun h i
      simpa only [V, SFLean.Full.W.RESID323.productJet_scalar, Function.comp_def] using ho.comp _ hi
    · intro m
      exact productJet_local_mem v (fun k => (hv.2.2 k).1) n _
    · intro m u hu
      have hweak : ∀ z ∈ formDomain g (-1) (n+1) O false,
          (∑ p, inner ℂ (z.2 p) ((productJet v n (fun i => (m i).val)).2 p)) =
            ((∑ i, e ((m i).val) : ℝ) : ℂ) *
              inner ℂ z.1 (productJet v n (fun i => (m i).val)).1 := by
        apply closure_minimal (hw g hg O hO e v hv n (fun i => (m i).val))
        apply isClosed_eq
        · apply continuous_finsetSum
          intro p _
          exact (((continuous_apply p).comp continuous_snd).inner continuous_const)
        · exact continuous_const.mul (continuous_fst.inner continuous_const)
      have hweak := hweak u hu
      have henergy : productModeEnergy m = a * ∑ i, e ((m i).val) := by
        simp only [productModeEnergy, hlevel, EReal.toReal_coe, ← Finset.mul_sum]
      rw [henergy]
      push_cast
      rw [hweak]
      simp only [V, Complex.ofReal_sum]
      ring
    · intro u hu
      have htotal := ht g hg O hO e v hv hc n u hu
      apply (show (closure (Submodule.span ℂ (range (productScalar (fun k => (v k).1) n)) : Set (Scalar g (n+1)))) ⊆
          closure (Submodule.span ℂ (range (fun m => (V m).1)) : Set (Scalar g (n+1))) from ?_) htotal
      apply closure_mono
      apply Submodule.span_mono
      rintro x ⟨m, rfl⟩
      refine ⟨fun i => idx (m i), ?_⟩
      simp only [V, SFLean.Full.W.RESID323.productJet_scalar]
      rfl
    · intro π m
      simpa only [V, Function.comp_def] using TensorPermutationStatement_holds g v n π (fun i => (m i).val)
  · have hzero : ∀ u ∈ formDomain g 0 1 O true, u = 0 := by
      intro u hu
      by_contra h
      exact hne ⟨u, hu, h⟩
    have hempty : IsEmpty (Mode g O a) := ⟨fun m => m.property.1
      (SFLean.Full.W.DEDUP12.minmaxOn_eq_top_of_zero_domain _ _ hzero m.val)⟩
    letI : IsEmpty (Mode g O a) := hempty
    letI : IsEmpty (ProductMode g O a (n+1)) := ⟨fun m => isEmptyElim (m 0)⟩
    refine ⟨fun m => isEmptyElim m, ?_, ?_, ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]
      intro m
      exact isEmptyElim m
    · intro m
      exact isEmptyElim m
    · intro m
      exact isEmptyElim m
    · intro u hu
      rw [hz g hg O hO hzero n u hu]
      exact Submodule.zero_mem _
    · intro π m
      exact isEmptyElim m

end SFLean.Full.W.RESID407
