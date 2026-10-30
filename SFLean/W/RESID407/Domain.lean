module

public import SFLean.W.RESID207.TensorCore
public import SFLean.W.RESID01.FreeDomain
public import SFLean.W.DEDUP02.Comparison
public import SFLean.Full.Contrib.RESID323.Tensor

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.RESID407
open SFLean.Full.Thermal.Energy SFLean.Full.W.THW079
open SFLean.Full.Contrib.RESID323 SFLean.Full.W.RESID207

theorem tensorJet_core_local {g : Geometry} {r : ℝ} {n k : ℕ} {O : Set Point}
    (hsep : ∀ x ∈ O, ∀ y ∈ O, r < distance g x y)
    {u : Jet g n} {v : Jet g k} {b c : Bool}
    (hu : u ∈ smoothCore g r n O b) (hv : v ∈ smoothCore g r k O c) :
    tensorJet g n k u v ∈ smoothCore g r (n+k) O false := by
  obtain ⟨f, hfs, hfp, hfc, hft, _, hf, hfd, rfl⟩ := hu
  obtain ⟨h, hhs, hhp, hhc, hht, _, hh, hhd, rfl⟩ := hv
  have hdiff := hfs.differentiable (by simp)
  have hdiff' := hhs.differentiable (by simp)
  have hD : ∀ p, MemLp (derivative (n+k) (tensorFunction f h) p) 2
      (configLaw g (n+k)) := by
    rintro ⟨i,c⟩
    induction i using Fin.addCases with
    | left i =>
      rw [derivative_tensorFunction_old hdiff hdiff']
      exact memLp_tensorFunction (hfd (i,c)) hh
    | right i =>
      rw [derivative_tensorFunction_new hdiff hdiff']
      exact memLp_tensorFunction hf (hhd (i,c))
  refine ⟨tensorFunction f h, tensorFunction_smooth hfs hhs, ?_, ?_, ?_, by simp,
    memLp_tensorFunction hf hh, hD, ?_⟩
  · cases g with
    | container U => trivial
    | torus L =>
      intro z X
      exact congrArg₂ (· * ·) (hfp (fun i => z (Fin.castAdd k i)) (oldProjection n k X))
        (hhp (fun i => z (Fin.natAdd n i)) (newProjection n k X))
  · cases g with
    | torus L => trivial
    | container U => exact tensorFunction_compact hfc hhc
  · intro X hX
    have hs := tensorFunction_support f h hX
    have hj := RESID207.allowed_join hsep (hft hs.1) (hht hs.2)
    have hregion : ∀ i, X i ∈ physicalRegion g ∩ O := by
      intro i
      induction i using Fin.addCases with
      | left i => exact (hft hs.1).1 i
      | right i => exact (hht hs.2).1 i
    have he : (Fin.addCases (oldProjection n k X) (newProjection n k X) : Config (n+k)) = X :=
      (splitHomeomorph n k).symm_apply_apply X
    exact ⟨hregion, fun i k h => (he ▸ hj).2 i k h⟩
  · apply Prod.ext
    · exact tensorConfig_toLp hf hh
    · funext p
      rcases p with ⟨i,c⟩
      induction i using Fin.addCases with
      | left i =>
        simp only [tensorJet, Fin.addCases_left]
        rw [tensorConfig_toLp (hfd (i,c)) hh]
        apply MemLp.toLp_congr
        exact Filter.Eventually.of_forall
          (congrFun (derivative_tensorFunction_old hdiff hdiff' i c).symm)
      | right i =>
        simp only [tensorJet, Fin.addCases_right]
        rw [tensorConfig_toLp hf (hhd (i,c))]
        apply MemLp.toLp_congr
        exact Filter.Eventually.of_forall
          (congrFun (derivative_tensorFunction_new hdiff hdiff' i c).symm)

theorem tensorJet_domain_local {g : Geometry} {r : ℝ} {n k : ℕ} {O : Set Point}
    (hsep : ∀ x ∈ O, ∀ y ∈ O, r < distance g x y)
    {u : Jet g n} {v : Jet g k} {b c : Bool}
    (hu : u ∈ formDomain g r n O b) (hv : v ∈ formDomain g r k O c) :
    tensorJet g n k u v ∈ formDomain g r (n+k) O false := by
  apply closure_minimal (t := {v | tensorJet g n k u v ∈
      formDomain g r (n+k) O false}) ?_
    ((formDomain_closed g r (n+k) O false).preimage (tensorJet_continuous_right g n k u)) hv
  intro v hv
  apply map_mem_closure (tensorJet_continuous_left g n k v) hu
  intro u hu
  exact tensorJet_core_local hsep hu hv


theorem productJet_local_mem {g : Geometry} {O : Set Point} (v : ℕ → Jet g 1)
    (hv : ∀ k, v k ∈ formDomain g 0 1 O true) (n : ℕ) (m : Fin (n+1) → ℕ) :
    productJet v n m ∈ formDomain g (-1) (n+1) O false := by
  induction n with
  | zero =>
    change v (m 0) ∈ formDomain g (-1) 1 O false
    rw [SFLean.Full.W.DEDUP02.oneParticle_formDomain_eq]
    exact hv (m 0)
  | succ n ih =>
    apply tensorJet_domain_local (b := false) (c := true) (u := productJet v n (Fin.init m))
      (v := v (m (Fin.last (n+1)))) ?_ (ih (Fin.init m)) ?_
    · intro x hx y hy
      linarith [SFLean.Full.W.RESID01.distance_nonneg g x y]
    · rw [SFLean.Full.W.DEDUP02.oneParticle_formDomain_eq]
      exact hv (m (Fin.last (n+1)))

end SFLean.Full.W.RESID407
