module

public import SFLean.W.NIX024.FormGradient

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace SFLean.Full.W.NIX024

open SFLean.Full.Operators SFLean.Full.Normal

def namedJetMap (n : ℕ) (L : Length) :
    OAI.HardSphere.Jet n L →L[ℂ] TorusJet n L :=
  (PiLp.continuousLinearEquiv 2 ℂ
    (fun _ : Option (Direction n) => TorusL2 n L)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun p => p.elim
      ((scalarLawEquiv n L).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.fst ℂ _ _))
      (fun p => (scalarLawEquiv n L).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((ContinuousLinearMap.proj p).comp (ContinuousLinearMap.snd ℂ _ _))))

theorem donorJetMap_namedJetMap {n : ℕ} {L : Length} (u : OAI.HardSphere.Jet n L) :
    donorJetMap n L (namedJetMap n L u) = u := by
  apply Prod.ext
  · exact (scalarLawEquiv n L).apply_symm_apply u.1
  · funext p
    exact (scalarLawEquiv n L).apply_symm_apply (u.2 p)

theorem namedJetMap_donorJetMap {n : ℕ} {L : Length} (u : TorusJet n L) :
    namedJetMap n L (donorJetMap n L u) = u := by
  apply PiLp.ext
  intro p
  cases p with
  | none => exact (scalarLawEquiv n L).symm_apply_apply (scalar u)
  | some p => exact (scalarLawEquiv n L).symm_apply_apply (gradient u p)

theorem donor_mem_free_of_mem_domain {n : ℕ} {L : Length} {a : ℝ}
    {u : OAI.HardSphere.Jet n L} (hu : u ∈ OAI.HardSphere.dirichletDomain n L a) :
    u ∈ OAI.HardSphere.dirichletDomain n L (-1) := by
  apply closure_mono (t := Set.range
    (OAI.HardSphere.SmoothTest.jet (N := n) (L := L) (a := (-1 : ℝ)))) ?_ hu
  rintro _ ⟨f, rfl⟩
  let g : OAI.HardSphere.SmoothTest n L (-1) := { f with
    support_allowed := by
      intro X _ i j _
      exact lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _) }
  exact ⟨g, rfl⟩

def donorSmoothMultiplier {n : ℕ} {L : Length}
    (Φ : Configuration n L → ℂ)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun Y => Φ (project n L Y))) :
    OAI.HardSphere.SmoothMultiplier n L where
  toFun := Φ
  smooth := hΦ
  memLp_top :=
    (OAI.HardSphere.continuous_of_continuous_lift hΦ.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace Φ)
  partial_memLp_top p :=
    (OAI.HardSphere.continuous_coordDerivative hΦ p).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem smooth_h1Multiplier (n : ℕ) (L : Length)
    (Φ : Configuration (n + 1) L → ℂ)
    (hΦ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y => Φ (project (n + 1) L Y))) :
    ∃ A : TorusJet n L →L[ℂ] TorusJet (n + 1) L,
      ∀ a u, u ∈ torusFormDomain n L a →
        A u = functionJet (n + 1) L
          (fun Z => scalar u (tailConfiguration Z) * Φ Z) := by
  let f := donorSmoothMultiplier Φ hΦ
  let A : TorusJet n L →L[ℂ] TorusJet (n + 1) L :=
    (namedJetMap (n + 1) L).comp (f.insertionJet.comp (donorJetMap n L))
  refine ⟨A, ?_⟩
  intro a u hu
  have hclear : OAI.HardSphere.InsertionClearance (-1) f := by
    intro X _ i
    exact lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg _)
  have hparent := donor_mem_free_of_mem_domain (donorJetMap_mem_domain hu)
  have hout : donorJetMap (n + 1) L (A u) ∈
      OAI.HardSphere.dirichletDomain (n + 1) L (-1) := by
    change donorJetMap (n + 1) L
      (namedJetMap (n + 1) L (f.insertionJet (donorJetMap n L u))) ∈ _
    rw [donorJetMap_namedJetMap]
    exact f.insertionJet_mem_domain hclear hparent
  have hw := hasWeakGradient_of_donorJetMap_mem hout
  have hins := Filter.Eventually.filter_mono
    (le_of_eq (congrArg MeasureTheory.ae (torusLaw_eq (n + 1) L)))
    (OAI.HardSphere.coe_insertionScalar f (scalarLawEquiv n L (scalar u)))
  have hs : (fun Z => scalar (A u) Z) =ᵐ[torusLaw (n + 1) L]
      (fun Z => scalar u (tailConfiguration Z) * Φ Z) := by
    filter_upwards [coe_scalarLawEquiv_symm
      (f.insertionScalar (scalarLawEquiv n L (scalar u))), hins,
      (tail_quasiPreserving n L).ae_eq_comp (coe_scalarLawEquiv (scalar u))]
      with Z h1 h2 h3
    change ((scalarLawEquiv (n + 1) L).symm
      (f.insertionScalar (scalarLawEquiv n L (scalar u)))) Z = _
    rw [h1, h2]
    change Φ Z * (scalarLawEquiv n L (scalar u)) (tailConfiguration Z) = _
    dsimp only [Function.comp_def] at h3
    rw [h3, mul_comm]
  exact eq_functionJet_of_weakGradient hs (hasWeakGradient_congr_ae hs hw)

theorem lipschitz_memLp_top {n : ℕ} {L : Length} {Φ : Configuration n L → ℂ}
    {K : ℝ≥0} (hΦ : LipschitzWith K Φ) : MemLp Φ ∞ (torusLaw n L) := by
  rw [torusLaw_eq]
  exact hΦ.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace Φ)

theorem lipschitz_scalar_insertion (n : ℕ) (L : Length)
    (Φ : Configuration (n + 1) L → ℂ) (K : ℝ≥0) (hΦ : LipschitzWith K Φ) :
    ∃ M : TorusL2 n L →L[ℂ] TorusL2 (n + 1) L, ∀ u,
      M u =ᵐ[torusLaw (n + 1) L] fun Z => u (tailConfiguration Z) * Φ Z := by
  exact ⟨insertionScalar Φ (lipschitz_memLp_top hΦ),
    coe_insertionScalar Φ (lipschitz_memLp_top hΦ)⟩

end SFLean.Full.W.NIX024
