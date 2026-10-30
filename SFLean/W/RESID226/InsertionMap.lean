module

public import SFLean.W.DEDUP05.TensorJet
public import SFLean.W.ARM1801.NormalizedRegularity

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.RESID226
open SFLean.Full.Thermal.Energy

def supportedScalar {g : Geometry} {j : ℕ} (S : Set Point)
    (hS : MeasurableSet S) (hSf : pointLaw g S ≠ ⊤)
    (b : Config (j+1) → ℂ) (hb : MemLp b ∞ (configLaw g (j+1))) :
    Scalar g j →L[ℂ] Scalar g (j+1) :=
  (OAI.L2Multiplier.clm b hb).comp
    (DEDUP05.headTensor g j (indicatorConstLp 2 hS hSf (1 : ℂ)))

theorem supportedScalar_coe {g : Geometry} {j : ℕ} {S : Set Point}
    (hS : MeasurableSet S) (hSf : pointLaw g S ≠ ⊤)
    {b : Config (j+1) → ℂ} (hb : MemLp b ∞ (configLaw g (j+1)))
    (hz : ∀ Y, Y 0 ∉ S → b Y = 0) (u : Scalar g j) :
    supportedScalar S hS hSf b hb u =ᵐ[configLaw g (j+1)]
      fun Y => u (Fin.tail Y) * b Y := by
  filter_upwards [OAI.L2Multiplier.coe_clm b hb
    (DEDUP05.headTensor g j (indicatorConstLp 2 hS hSf (1 : ℂ)) u),
    DEDUP05.headTensor_coe g j (indicatorConstLp 2 hS hSf (1 : ℂ)) u,
    (DEDUP05.head_quasi g j).ae_eq_comp
      (indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hSf) (c := (1 : ℂ)))]
    with Y hm ht hi
  change OAI.L2Multiplier.clm b hb
    (DEDUP05.headTensor g j (indicatorConstLp 2 hS hSf (1 : ℂ)) u) Y = _
  change indicatorConstLp 2 hS hSf (1 : ℂ) (Y 0) = S.indicator (fun _ => (1 : ℂ)) (Y 0) at hi
  rw [hm, ht, hi]
  by_cases hy : Y 0 ∈ S
  · simp [indicator_of_mem hy, mul_comm]
  · simp [indicator_of_notMem hy, hz Y hy]

def insertionGradientMap {g : Geometry} {j : ℕ} (S : Set Point)
    (hS : MeasurableSet S) (hSf : pointLaw g S ≠ ⊤)
    (a : Config (j+1) → ℂ) (ha : MemLp a ∞ (configLaw g (j+1)))
    (da : Direction (j+1) → Config (j+1) → ℂ)
    (hda : ∀ p, MemLp (da p) ∞ (configLaw g (j+1))) (p : Direction (j+1)) :
    Jet g j →L[ℂ] Scalar g (j+1) :=
  Fin.cases ((supportedScalar S hS hSf (da p) (hda p)).comp (.fst ℂ _ _))
    (fun i => (supportedScalar S hS hSf a ha).comp
      ((ContinuousLinearMap.proj (i,p.2)).comp (.snd ℂ _ _)) +
        (supportedScalar S hS hSf (da p) (hda p)).comp (.fst ℂ _ _)) p.1

def insertionJetMap {g : Geometry} {j : ℕ} (S : Set Point)
    (hS : MeasurableSet S) (hSf : pointLaw g S ≠ ⊤)
    (a : Config (j+1) → ℂ) (ha : MemLp a ∞ (configLaw g (j+1)))
    (da : Direction (j+1) → Config (j+1) → ℂ)
    (hda : ∀ p, MemLp (da p) ∞ (configLaw g (j+1))) :
    Jet g j →L[ℂ] Jet g (j+1) :=
  ((supportedScalar S hS hSf a ha).comp (.fst ℂ _ _)).prod
    (.pi (insertionGradientMap S hS hSf a ha da hda))

theorem insertionJetMap_scalar {g : Geometry} {j : ℕ} {S : Set Point}
    (hS : MeasurableSet S) (hSf : pointLaw g S ≠ ⊤)
    {a : Config (j+1) → ℂ} (ha : MemLp a ∞ (configLaw g (j+1)))
    {da : Direction (j+1) → Config (j+1) → ℂ}
    (hda : ∀ p, MemLp (da p) ∞ (configLaw g (j+1)))
    (hz : ∀ Y, Y 0 ∉ S → a Y = 0) (u : Jet g j) :
    (insertionJetMap S hS hSf a ha da hda u).1 =ᵐ[configLaw g (j+1)]
      fun Y => u.1 (Fin.tail Y) * a Y := supportedScalar_coe hS hSf ha hz u.1

theorem insertionJetMap_zero {g : Geometry} {j : ℕ} {S : Set Point}
    (hS : MeasurableSet S) (hSf : pointLaw g S ≠ ⊤)
    {a : Config (j+1) → ℂ} (ha : MemLp a ∞ (configLaw g (j+1)))
    {da : Direction (j+1) → Config (j+1) → ℂ}
    (hda : ∀ p, MemLp (da p) ∞ (configLaw g (j+1)))
    (hz : ∀ p Y, Y 0 ∉ S → da p Y = 0) (u : Jet g j) (c : Fin 3) :
    (insertionJetMap S hS hSf a ha da hda u).2 (0,c) =ᵐ[configLaw g (j+1)]
      fun Y => u.1 (Fin.tail Y) * da (0,c) Y := by
  exact supportedScalar_coe hS hSf (hda (0,c)) (hz (0,c)) u.1

theorem insertionJetMap_succ {g : Geometry} {j : ℕ} {S : Set Point}
    (hS : MeasurableSet S) (hSf : pointLaw g S ≠ ⊤)
    {a : Config (j+1) → ℂ} (ha : MemLp a ∞ (configLaw g (j+1)))
    {da : Direction (j+1) → Config (j+1) → ℂ}
    (hda : ∀ p, MemLp (da p) ∞ (configLaw g (j+1)))
    (hz : ∀ Y, Y 0 ∉ S → a Y = 0)
    (hdz : ∀ p Y, Y 0 ∉ S → da p Y = 0) (u : Jet g j) (q : Direction j) :
    (insertionJetMap S hS hSf a ha da hda u).2 (q.1.succ,q.2) =ᵐ[configLaw g (j+1)]
      fun Y => u.2 q (Fin.tail Y) * a Y + u.1 (Fin.tail Y) * da (q.1.succ,q.2) Y := by
  exact (Lp.coeFn_add _ _).trans
    ((supportedScalar_coe hS hSf ha hz (u.2 q)).add
      (supportedScalar_coe hS hSf (hda _) (hdz _) u.1))

theorem derivative_bound {j : ℕ} {a : Config j → ℂ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (p : Direction j) (Y : Config j) :
    ‖derivative j a p Y‖ ≤ K := by
  exact (ContinuousLinearMap.le_opNorm _ _).trans (by
    simpa only [Pi.norm_single, norm_one, mul_one] using norm_fderiv_le_of_lipschitz ℝ ha)

theorem derivative_mem_top {g : Geometry} {j : ℕ} {a : Config j → ℂ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (p : Direction j) :
    MemLp (derivative j a p) ∞ (configLaw g j) :=
  memLp_top_of_bound (measurable_fderiv_apply_const ℝ a
    (Pi.single p.1 (Pi.single p.2 1))).aestronglyMeasurable K
      (Eventually.of_forall (derivative_bound ha p))

theorem derivative_zero_off_head {j : ℕ} {S : Set Point} (hS : IsClosed S)
    {a : Config (j+1) → ℂ} (hz : ∀ Y, Y 0 ∉ S → a Y = 0)
    (p : Direction (j+1)) (Y : Config (j+1)) (hy : Y 0 ∉ S) :
    derivative (j+1) a p Y = 0 := by
  have he : a =ᶠ[𝓝 Y] 0 := by
    have hh : Continuous (fun Z : Config (j+1) => Z 0) := continuous_apply 0
    filter_upwards [hh.continuousAt.eventually (hS.isOpen_compl.mem_nhds hy)] with Z hZ
    exact hz Z hZ
  unfold derivative
  rw [he.fderiv_eq, fderiv_zero]
  rfl

theorem supported_product_compact {j : ℕ} {S : Set Point} (hS : IsCompact S)
    {a : Config (j+1) → ℂ} (hz : ∀ Y, Y 0 ∉ S → a Y = 0)
    {f : Config j → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun Y : Config (j+1) => f (Fin.tail Y) * a Y) := by
  have hc : IsCompact ((S ×ˢ tsupport f).image
      (fun z : Point × Config j => (Fin.cons z.1 z.2 : Config (j+1)))) :=
    (hS.prod hf).image (by fun_prop)
  apply hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hc.isClosed)
  intro Y hY
  have hy : Y 0 ∈ S := by
    by_contra h
    exact hY (by simp [hz Y h])
  have ht : Fin.tail Y ∈ tsupport f := by
    by_contra h
    exact hY (by simp [image_eq_zero_of_notMem_tsupport h])
  exact ⟨(Y 0, Fin.tail Y), ⟨hy, ht⟩, Fin.cons_self_tail Y⟩

theorem supported_product_lipschitz {j : ℕ} {a : Config (j+1) → ℂ} {K : ℝ≥0}
    (ha : LipschitzWith K a) (hbound : ∃ B : ℝ≥0, ∀ Y, ‖a Y‖ ≤ B)
    {f : Config j → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hfc : HasCompactSupport f) :
    ∃ D : ℝ≥0, LipschitzWith D (fun Y : Config (j+1) => f (Fin.tail Y) * a Y) := by
  obtain ⟨C, hC⟩ := hf.lipschitzWith_of_hasCompactSupport hfc (by simp)
  obtain ⟨A, hA⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨B, hB⟩ := hbound
  have ht : LipschitzWith C (fun Y : Config (j+1) => f (Fin.tail Y)) := by
    simpa only [mul_one, Function.comp_def] using hC.comp (ARM1801.tail_lipschitz j)
  exact ⟨_, ARM1801.bounded_mul_lipschitz (A := Real.toNNReal A) (B := B) ht ha
    (fun Y => (hA (Fin.tail Y)).trans (Real.le_coe_toNNReal A)) hB⟩

end SFLean.Full.W.RESID226
