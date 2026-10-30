module

public import SFLean.W.CMM07.Core
public import SFLean.W.THW002.LocalRellich
public import SFLean.W.THW019.CompactTransfer
public import SFLean.Full.Challenge.V2.L2Correspondence

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators Topology ContDiff

namespace SFLean.Full.W.RESID307
open SFLean.Full.Operators (FormJet HasCompactFormEmbedding jetNorm)
open SFLean.Full.Thermal.Energy

theorem compactEmbedding_of_cube
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : ℕ} (S : Set (FormJet H (Direction N)))
    (Q : Submodule ℂ (FormJet H (Direction N))) (hQ : (Q : Set _) = closure S)
    (c : Point) (l : ℝ) (hl : 0 < l)
    (R : FormJet H (Direction N) →L[ℂ] CubeJet N c l)
    (hcore : ∀ u ∈ S, R u ∈ cubeH1 N c l)
    (hscalar : ∀ u, ‖(R u).1‖ = ‖u none‖)
    (hgrad : ∀ u p, ‖(R u).2 p‖ = ‖u (some p)‖) :
    HasCompactFormEmbedding (closure S) := by
  let P := PiLp.proj (𝕜 := ℂ) 2 (fun _ : Option (Direction N) => H) none
  let A := ContinuousLinearMap.fst ℂ (CubeScalar N c l)
    (Direction N → CubeScalar N c l)
  let s : Set (FormJet H (Direction N)) := {u | u ∈ Q ∧ ‖u‖ ≤ 1}
  have hclosed : ∀ u ∈ closure S, R u ∈ cubeH1 N c l :=
    closure_minimal hcore (isClosed_closure.preimage R.continuous)
  have hsub : A '' (R '' s) ⊆ Prod.fst ''
      {u : CubeJet N c l | u ∈ cubeH1 N c l ∧
        ‖u.1‖ ^ 2 + ∑ p : Direction N, ‖u.2 p‖ ^ 2 ≤ 1} := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨R u, ⟨hclosed u (hQ ▸ hu.1), ?_⟩, rfl⟩
    simp_rw [hscalar, hgrad]
    have hn := jetNorm (H := H) (ι := Direction N) u
    change ‖u none‖ ^ 2 + ∑ p, ‖u (some p)‖ ^ 2 ≤ 1
    change ‖u‖ ^ 2 = ‖u none‖ ^ 2 + ∑ p, ‖u (some p)‖ ^ 2 at hn
    nlinarith [norm_nonneg u, hu.2]
  have ht : TotallyBounded (A '' (R '' s)) :=
    ((THW002.LocalRellichStatement_holds N c l hl).totallyBounded.subset
      subset_closure).subset hsub
  have hK : IsCompact (closure (P '' s)) :=
    THW019.isCompact_closure_image_of_scalar_norm_preserving Q s
      (fun _ hu => hu.1) P A R (fun u _ => hscalar u) ht
  refine ⟨Q, hQ, ?_⟩
  apply (isCompactOperator_iff_image_closedBall_subset_compact
    (P.comp Q.subtypeL).toLinearMap (r := 1) zero_lt_one).mpr
  refine ⟨closure (P '' s), hK, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  apply subset_closure
  refine ⟨u, ⟨u.property, ?_⟩, rfl⟩
  simpa only [Metric.mem_closedBall, dist_zero_right, Submodule.norm_coe] using hu

def cubeJetMap {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {N : ℕ} {c : Point} {l : ℝ} (J : H →ₗᵢ[ℂ] CubeScalar N c l) :
    FormJet H (Direction N) →L[ℂ] CubeJet N c l :=
  (J.toContinuousLinearMap.comp (PiLp.proj 2 _ none)).prod
    (ContinuousLinearMap.pi fun p =>
      J.toContinuousLinearMap.comp (PiLp.proj 2 _ (some p)))

theorem zeroExtension_toLp {E : Type} [MeasurableSpace E]
    (ν : Measure E) (S : Set E) (hS : MeasurableSet S)
    {f F : E → ℂ} (hf : MemLp f 2 (ν.restrict S)) (hF : MemLp F 2 ν)
    (heq : f =ᵐ[ν.restrict S] F) (hzero : ∀ᵐ x ∂ν, x ∉ S → F x = 0) :
    Challenge.V2.L2Correspondence.zeroExtensionIsometry ν S hS (hf.toLp f) =
      hF.toLp F := by
  apply Lp.ext
  have he : ∀ᵐ x ∂ν, x ∈ S → (hf.toLp f) x = F x :=
    (ae_restrict_iff' hS).mp (hf.coeFn_toLp.trans heq)
  filter_upwards [Challenge.V2.L2Correspondence.zeroExtension_coe ν S hS (hf.toLp f),
    hF.coeFn_toLp, he, hzero] with x hx hFx he hx0
  change Challenge.V2.L2Correspondence.zeroExtension ν S hS (hf.toLp f) x = _
  rw [hx, hFx]
  by_cases hs : x ∈ S
  · rw [indicator_of_mem hs, he hs]
  · rw [indicator_of_notMem hs, hx0 hs]

end SFLean.Full.W.RESID307
