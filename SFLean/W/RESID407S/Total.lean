module

public import SFLean.W.RESID407S.TensorHilbert
public import SFLean.W.RESID407S.Pairing
public import SFLean.W.RESID14.Encoding
public import SFLean.Full.Contrib.RESID407.Tensor
public import SFLean.W.DEDUP02.Comparison

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID407S
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID323 SFLean.Full.Contrib.RESID407

theorem core_tensor_total {g : Geometry} {O : Set Point} {n k : ℕ} {I J : Type*}
    (e : I → Scalar g n) (b : J → Scalar g k)
    (he : ∀ u ∈ smoothCore g (-1) n O false,
      u.1 ∈ (Submodule.span ℂ (range e)).topologicalClosure)
    (hb : ∀ u ∈ smoothCore g (-1) k O false,
      u.1 ∈ (Submodule.span ℂ (range b)).topologicalClosure)
    (u : Jet g (n+k)) (hu : u ∈ smoothCore g (-1) (n+k) O false) :
    u.1 ∈ (Submodule.span ℂ (range (fun q : I × J =>
      THW079.tensorConfig g n k (b q.2) (e q.1)))).topologicalClosure := by
  obtain ⟨f, hf, hp, hc, hs, _, hLp, hd, rfl⟩ := hu
  have hc : compactGuard g f := by cases g <;> exact hc
  let := THW079.configLaw_sigmaFinite g n
  let := THW079.configLaw_sigmaFinite g k
  let : MeasureTheory.IsSeparable (configLaw g n) := inferInstance
  let T := RESID14.pullbackEquiv (THW079.splitConfig n k)
    (THW079.splitConfig_preserving g n k)
  let F := T.symm (testJet f hf hp hc).1
  have hTF : T F = (testJet f hf hp hc).1 := T.apply_symm_apply _
  have hF : F ∈ (Submodule.span ℂ (range (fun q : I × J =>
      RESID14.tensorVector (e q.1) (b q.2)))).topologicalClosure := by
    apply tensor_mem_closedSpan
    · intro v hv w
      rw [← T.inner_map_map, hTF]
      change inner ℂ (THW079.tensorConfig g n k w v) (testJet f hf hp hc).1 = 0
      apply inner_eq_zero_symm.mpr
      rw [(left_scalar_pair f hf hp hc v w).2]
      apply integral_eq_zero_of_ae
      apply Filter.Eventually.of_forall
      intro Y
      change inner ℂ (leftJet f hf hp hc Y).1 v * w Y = 0
      rw [(Submodule.mem_orthogonal _ _).mp hv _
        (he _ (leftJet_mem f hf hp hc hs Y)), zero_mul]
    · intro v w hw
      rw [← T.inner_map_map, hTF]
      change inner ℂ (THW079.tensorConfig g n k w v) (testJet f hf hp hc).1 = 0
      apply inner_eq_zero_symm.mpr
      rw [(right_scalar_pair f hf hp hc v w).2]
      apply integral_eq_zero_of_ae
      apply Filter.Eventually.of_forall
      intro X
      change inner ℂ (rightJet f hf hp hc X).1 w * v X = 0
      rw [(Submodule.mem_orthogonal _ _).mp hw _
        (hb _ (rightJet_mem f hf hp hc hs X)), zero_mul]
  let K := (Submodule.span ℂ (range (fun q : I × J =>
    THW079.tensorConfig g n k (b q.2) (e q.1)))).topologicalClosure
  have hmap : (Submodule.span ℂ (range (fun q : I × J =>
      RESID14.tensorVector (e q.1) (b q.2)))).topologicalClosure ≤
      K.comap T.toLinearEquiv.toLinearMap := by
    apply Submodule.topologicalClosure_minimal _ ?_
      ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
    apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self q))
  have hres := hmap hF
  change T F ∈ K at hres
  rw [hTF] at hres
  exact hres

theorem LocalTensorTotalStatement_holds : LocalTensorTotalStatement := by
  intro g hg O hO a v hv hc n
  have hbase : ∀ u ∈ smoothCore g (-1) 1 O false,
      u.1 ∈ (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure := by
    intro u hu
    apply hc
    rw [← DEDUP02.oneParticle_formDomain_eq g (-1) O false]
    exact subset_closure hu
  induction n with
  | zero =>
    intro u hu
    apply (show (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure ≤
        (Submodule.span ℂ (range (productScalar (fun k => (v k).1) 0))).topologicalClosure from ?_)
      (hbase u hu)
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨k, rfl⟩
    exact ⟨fun _ => k, rfl⟩
  | succ n ih =>
    intro u hu
    have ht := core_tensor_total (productScalar (fun k => (v k).1) n)
      (fun k => (v k).1) ih hbase u hu
    apply (show (Submodule.span ℂ (range (fun q : (Fin (n+1) → ℕ) × ℕ =>
          THW079.tensorConfig g (n+1) 1 (v q.2).1
            (productScalar (fun k => (v k).1) n q.1)))).topologicalClosure ≤
        (Submodule.span ℂ (range (productScalar (fun k => (v k).1) (n+1)))).topologicalClosure
      from ?_) ht
    apply Submodule.topologicalClosure_mono
    apply Submodule.span_mono
    rintro _ ⟨⟨m,k⟩, rfl⟩
    refine ⟨Fin.snoc m k, ?_⟩
    simp only [productScalar, Fin.init_snoc, Fin.snoc_last]

end SFLean.Full.W.RESID407S
