module

public import SFLean.W.NIX025.WeakClosure
public import Mathlib.Analysis.Normed.Group.Bounded

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.NIX025
open SFLean.Full.Operators SFLean.Full.Normal

theorem lipschitz_mul_unit {α : Type*} [PseudoMetricSpace α] [CompactSpace α]
    {f g : α → ℂ} {K C : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith C g)
    (hu : ∀ x, ‖g x‖ = 1) : ∃ B : ℝ≥0, LipschitzWith B (fun x => f x * g x) := by
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace f).exists_bound_of_continuous
    hf.continuous
  let b : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  refine ⟨K + b * C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  calc
    dist (f x * g x) (f y * g y) =
        ‖(f x - f y) * g x + f y * (g x - g y)‖ := by
      rw [dist_eq_norm]
      congr 1
      ring
    _ ≤ ‖(f x - f y) * g x‖ + ‖f y * (g x - g y)‖ := norm_add_le _ _
    _ = ‖f x - f y‖ + ‖f y‖ * ‖g x - g y‖ := by rw [norm_mul, hu, mul_one, norm_mul]
    _ ≤ (K : ℝ) * dist x y + (b : ℝ) * ((C : ℝ) * dist x y) := by
      apply add_le_add
      · simpa only [dist_eq_norm] using hf.dist_le_mul x y
      · exact mul_le_mul ((hM y).trans (le_max_left M 0))
          (by simpa only [dist_eq_norm] using hg.dist_le_mul x y)
          (norm_nonneg _) b.property
    _ = ((K + b * C : ℝ≥0) : ℝ) * dist x y := by push_cast; ring

theorem normalized_insertion_norm {n : ℕ} {L : Length} (u : TorusL2 n L)
    {Φ : Configuration (n + 1) L → ℂ} (hΦ : Continuous Φ)
    (hn : ∀ X, (∫ y, ‖Φ (insert X y)‖ ^ 2 ∂singleLaw L) = 1) :
    MemLp (fun Z => u (tailConfiguration Z) * Φ Z) 2 (torusLaw (n + 1) L) ∧
      ‖asL2 (torusLaw (n + 1) L) (fun Z => u (tailConfiguration Z) * Φ Z)‖ = ‖u‖ := by
  have hm : MemLp (fun Z => u (tailConfiguration Z) * Φ Z) 2 (torusLaw (n + 1) L) :=
    (tail_memLp (Lp.memLp u)).mul (continuous_memLp_top hΦ)
  refine ⟨hm, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_⟩
  rw [asL2_norm_sq hm, integral_cons (hm.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)),
    OAI.IndicatorStrong.norm_sq_integral u]
  apply integral_congr_ae
  exact Eventually.of_forall fun X => by
    change (∫ y, ‖u X * Φ (SFLean.Full.Normal.insert X y)‖ ^ 2 ∂singleLaw L) = ‖u X‖ ^ 2
    simp_rw [norm_mul, mul_pow]
    rw [integral_const_mul, hn, mul_one]

theorem insertion_domain_of_nodes (hs : SmoothClearanceStatement)
    (hm : H1MultiplierStatement) (he : InsertionMultiplierExtensionStatement)
    {n : ℕ} {L : Length} {a : ℝ} (ha : 0 < a)
    {Φ : Configuration (n + 1) L → ℂ} {K : ℝ≥0} (hΦ : LipschitzWith K Φ)
    (hperm : ∀ (σ : Equiv.Perm (Fin n)) Z, Φ (oldPermute σ Z) = Φ Z)
    (hclear : ∃ δ : ℝ, 0 < δ ∧ ∀ Z, (∃ i : Fin n,
      torusDistance L (Z 0) (Z i.succ) < a + δ) → Φ Z = 0)
    {u : TorusJet n L} (hu : u ∈ torusFormDomain n L a) :
    functionJet (n + 1) L (fun Z => scalar u (tailConfiguration Z) * Φ Z) ∈
      distinguishedDomain n L a := by
  obtain ⟨A, hA⟩ := hm n L Φ K hΦ
  have hcore : ∀ v ∈ torusSmoothJets n L a, A v ∈ distinguishedDomain n L a := by
    intro v hv
    rw [hA a v (subset_closure hv)]
    rcases hv with ⟨f, hf, hc, ha', hsym, h0, hg, rfl⟩
    have hrep : (fun Z : Configuration (n + 1) L =>
        scalar (makeJet (h0.toLp f) (fun p => (hg p).toLp (torusDerivative n L f p)))
          (tailConfiguration Z) * Φ Z) =ᵐ[torusLaw (n + 1) L]
        (fun Z => f (tailConfiguration Z) * Φ Z) :=
      (tail_ae h0.coeFn_toLp).mono fun Z hZ => congrArg (fun c => c * Φ Z) hZ
    rw [functionJet_congr hrep]
    exact hs n L a ha f Φ K hf hc ha' hsym hΦ hperm hclear
  rw [← hA a u hu]
  exact he n L a A hcore u hu

theorem TrialDomainAssemblyStatement_holds :
    SFLean.Full.Normal.TrialDomainAssemblyStatement := by
  intro hspectrum hnormal hclear hweak hcharacter hsmooth hmultiplier hext
  intro n hn L a ha hex hnonempty k p
  have hspec := hspectrum n hn L a ha hnonempty
  have hu : eigenJet n L a k ∈ torusFormDomain n L a := hspec.2.1 k
  obtain ⟨_hcs, hcunit, C, hc⟩ := hcharacter L p
  obtain ⟨K, hK⟩ := (hweak n L a ha hex).2
  have hhead : LipschitzWith C
      (fun Z : Configuration (n + 1) L => character L p (Z 0)) := by
    simpa only [mul_one, Function.comp_def, Function.eval] using hc.comp
      (LipschitzWith.eval (α := fun _ : Fin (n + 1) => Torus L) (0 : Fin (n + 1)))
  let Φ : Configuration (n + 1) L → ℂ :=
    fun Z => orbitalFunction n L a Z * character L p (Z 0)
  obtain ⟨B, hB⟩ := lipschitz_mul_unit hK hhead (fun Z => hcunit (Z 0))
  have hΦ : LipschitzWith B Φ := hB
  have hΦperm : ∀ (σ : Equiv.Perm (Fin n)) Z, Φ (oldPermute σ Z) = Φ Z := by
    intro σ Z
    change (orbital n L a (fun i => (tailConfiguration Z) (σ i)) (Z 0) : ℂ) *
        character L p (Z 0) = (orbital n L a (tailConfiguration Z) (Z 0) : ℂ) *
          character L p (Z 0)
    rw [(hclear n L a ha hex).2 σ (tailConfiguration Z) (Z 0)]
  have hΦclear : ∃ δ : ℝ, 0 < δ ∧ ∀ Z, (∃ i : Fin n,
      torusDistance L (Z 0) (Z i.succ) < a + δ) → Φ Z = 0 := by
    refine ⟨a, ha, ?_⟩
    intro Z hZ
    obtain ⟨i, hi⟩ := hZ
    have hzero := (hclear n L a ha hex).1 (tailConfiguration Z) (Z 0)
      ⟨i, by change torusDistance L (Z 0) (Z i.succ) ≤ 2 * a; linarith⟩
    change (orbital n L a (tailConfiguration Z) (Z 0) : ℂ) * character L p (Z 0) = 0
    rw [hzero, Complex.ofReal_zero, zero_mul]
  have hdomain : trialJet n L a k p ∈ distinguishedDomain n L a := by
    have hd := insertion_domain_of_nodes hsmooth hmultiplier hext ha hΦ hΦperm hΦclear hu
    change functionJet (n + 1) L (fun Z => scalar (eigenJet n L a k) (tailConfiguration Z) *
      orbitalFunction n L a Z * character L p (Z 0)) ∈ distinguishedDomain n L a
    simpa only [Φ, mul_assoc] using hd
  have hΦnorm : ∀ X, (∫ y, ‖Φ (insert X y)‖ ^ 2 ∂singleLaw L) = 1 := by
    intro X
    convert (hnormal n L a ha hex X).2.1 using 1
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      change ‖(orbital n L a X y : ℂ) * character L p y‖ ^ 2 = orbital n L a X y ^ 2
      rw [norm_mul, hcunit, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm := normalized_insertion_norm (scalar (eigenJet n L a k)) hΦ.continuous hΦnorm
  have htrial : MemLp (trialFunction n L a k p) 2 (torusLaw (n + 1) L) := by
    change MemLp (fun Z => scalar (eigenJet n L a k) (tailConfiguration Z) *
      orbitalFunction n L a Z * character L p (Z 0)) 2 (torusLaw (n + 1) L)
    simpa only [Φ, mul_assoc] using hnorm.1
  refine ⟨hdomain, ?_, functionJet_weak_gradient htrial hdomain⟩
  change ‖asL2 (torusLaw (n + 1) L) (trialFunction n L a k p)‖ = 1
  calc
    _ = ‖scalar (eigenJet n L a k)‖ := by
      change ‖asL2 (torusLaw (n + 1) L) (fun Z =>
        scalar (eigenJet n L a k) (tailConfiguration Z) * orbitalFunction n L a Z *
          character L p (Z 0))‖ = ‖scalar (eigenJet n L a k)‖
      simpa only [Φ, mul_assoc] using hnorm.2
    _ = 1 := hspec.2.2.1.norm_eq_one k

end SFLean.Full.W.NIX025
