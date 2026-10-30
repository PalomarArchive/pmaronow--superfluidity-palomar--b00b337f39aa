module

public import SFLean.W.RESID207.TensorFunctions
public import SFLean.W.THW079.Support

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace SFLean.Full.W.RESID207
open Thermal.Energy THW079

theorem tensorFunction_support {n k : ℕ} (f : Config n → ℂ) (h : Config k → ℂ) :
    tsupport (tensorFunction f h) ⊆
      (oldProjection n k) ⁻¹' tsupport f ∩ (newProjection n k) ⁻¹' tsupport h := by
  apply closure_minimal
  · intro X hX
    have hn : f (oldProjection n k X) ≠ 0 ∧ h (newProjection n k X) ≠ 0 :=
      mul_ne_zero_iff.mp hX
    exact ⟨subset_tsupport f hn.1, subset_tsupport h hn.2⟩
  · exact ((isClosed_tsupport f).preimage (oldProjection n k).continuous).inter
      ((isClosed_tsupport h).preimage (newProjection n k).continuous)

theorem tensorFunction_compact {n k : ℕ} {f : Config n → ℂ} {h : Config k → ℂ}
    (hf : HasCompactSupport f) (hh : HasCompactSupport h) :
    HasCompactSupport (tensorFunction f h) := by
  have hi : IsCompact ((splitHomeomorph n k).symm '' (tsupport f ×ˢ tsupport h)) :=
    (hf.prod hh).image (splitHomeomorph n k).symm.continuous
  apply hi.of_isClosed_subset (isClosed_tsupport _) ?_
  intro X hX
  refine ⟨splitHomeomorph n k X, tensorFunction_support f h hX, ?_⟩
  exact (splitHomeomorph n k).symm_apply_apply X

theorem allowed_join {g : Geometry} {r : ℝ} {n k : ℕ} {O P : Set Point}
    (hsep : ∀ x ∈ O, ∀ y ∈ P, r < distance g x y)
    {X : Config n} {Y : Config k} (hX : X ∈ allowed g r n O)
    (hY : Y ∈ allowed g r k P) :
    (Fin.addCases X Y : Config (n+k)) ∈ allowed g r (n+k) univ := by
  constructor
  · intro i
    induction i using Fin.addCases with
    | left i => simpa only [Fin.addCases_left] using (show X i ∈ physicalRegion g ∩ univ from ⟨(hX.1 i).1, mem_univ _⟩)
    | right i => simpa only [Fin.addCases_right] using (show Y i ∈ physicalRegion g ∩ univ from ⟨(hY.1 i).1, mem_univ _⟩)
  · intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => simpa only [Fin.addCases_left] using hX.2 i j (by intro he; subst j; exact hij rfl)
      | right j => simpa only [Fin.addCases_left, Fin.addCases_right] using hsep (X i) (hX.1 i).2 (Y j) (hY.1 j).2
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simpa only [Fin.addCases_left, Fin.addCases_right, THW079.distance_comm g (Y i) (X j)]
          using hsep (X j) (hX.1 j).2 (Y i) (hY.1 i).2
      | right j => simpa only [Fin.addCases_right] using hY.2 i j (by intro he; subst j; exact hij rfl)

theorem tensorJet_core {g : Geometry} {r : ℝ} {n k : ℕ} {O P : Set Point}
    (hsep : ∀ x ∈ O, ∀ y ∈ P, r < distance g x y)
    {u : Jet g n} {v : Jet g k} {b c : Bool}
    (hu : u ∈ smoothCore g r n O b) (hv : v ∈ smoothCore g r k P c) :
    tensorJet g n k u v ∈ smoothCore g r (n+k) univ false := by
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
    have hj := allowed_join hsep (hft hs.1) (hht hs.2)
    have he : (Fin.addCases (oldProjection n k X) (newProjection n k X) : Config (n+k)) = X :=
      (splitHomeomorph n k).symm_apply_apply X
    exact he ▸ hj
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

theorem tensorJet_domain {g : Geometry} {r : ℝ} {n k : ℕ} {O P : Set Point}
    (hsep : ∀ x ∈ O, ∀ y ∈ P, r < distance g x y)
    {u : Jet g n} {v : Jet g k} {b c : Bool}
    (hu : u ∈ formDomain g r n O b) (hv : v ∈ formDomain g r k P c) :
    tensorJet g n k u v ∈ formDomain g r (n+k) univ false := by
  apply closure_minimal (t := {v | tensorJet g n k u v ∈
      formDomain g r (n+k) univ false}) ?_
    ((formDomain_closed g r (n+k) univ false).preimage (tensorJet_continuous_right g n k u)) hv
  intro v hv
  apply map_mem_closure (tensorJet_continuous_left g n k v) hu
  intro u hu
  exact tensorJet_core hsep hu hv

end SFLean.Full.W.RESID207
