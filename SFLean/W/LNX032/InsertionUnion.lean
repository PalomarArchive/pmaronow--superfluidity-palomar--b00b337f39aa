module

public import SFLean.Full.NCRI.InsertionRefinements
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators

namespace SFLean.Full.W.LNX032
open SFLean.Full.NCRI SFLean.Full.NCRI.Local

theorem measurableSet_pass (p : Parameters) (E : Exposed p) (i k : Row p) (z : Path) :
    MeasurableSet {w : Path | pass p E i k w z} := by
  classical
  by_cases h : cellDistance (anchor p E i) (anchor p E k) ≤ 123
  · have hc : IsClosed {x : Path × Time | dist (x.1 x.2) (z x.2) ≤ r p} :=
      isClosed_le (by fun_prop) continuous_const
    have he : IsClosed {w : Path | ∃ s : Time, dist (w s) (z s) ≤ r p} := by
      convert isClosedMap_fst_of_compactSpace _ hc using 1
      ext w
      simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
      aesop
    convert he.isOpen_compl.measurableSet using 1
    ext w
    simp [pass, h]
  · simp [pass, h]

theorem rowKernel_finite (p : Parameters) (E : Exposed p) (i j : Row p) :
    IsFiniteMeasure (rowKernel p E i j) := by
  let : IsProbabilityMeasure SFLean.Full.Defs.Paths.noiseLaw := by
    unfold SFLean.Full.Defs.Paths.noiseLaw
    infer_instance
  let : IsFiniteMeasure (bridgeLaw (delta p) (E.1.1 i) (E.1.2 j)) := by
    unfold bridgeLaw SFLean.Full.Defs.Paths.singleBridge
      SFLean.Full.Defs.Paths.normalizedEuclideanBridge
      SFLean.Full.Defs.Paths.independentNoise
    infer_instance
  let : IsFiniteMeasure (bridgeMeasure (delta p) (E.1.1 i) (E.1.2 j)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold rowKernel
  infer_instance

theorem finite_insertion_bound {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (F S : Finset I) (A : I → Set X)
    (hA : ∀ k, MeasurableSet (A k)) (ε : ℝ) (hε : 0 ≤ ε)
    (B : ℕ) (hcard : S.card ≤ B)
    (hbad : ∀ k ∈ S, μ (A k)ᶜ ≤ ENNReal.ofReal ε * μ univ)
    (hcover : (⋂ k ∈ F, A k)ᶜ ⊆ ⋃ k ∈ S, (A k)ᶜ) :
    ENNReal.ofReal (1 - (B : ℝ) * ε) * μ univ ≤
      ∫⁻ w, ∏ k ∈ F, (A k).indicator 1 w ∂μ := by
  classical
  have hG : MeasurableSet (⋂ k ∈ F, A k) := by
    exact MeasurableSet.biInter F.countable_toSet (fun k _ => hA k)
  have htotal : μ (⋂ k ∈ F, A k)ᶜ ≤
      ENNReal.ofReal ((B : ℝ) * ε) * μ univ := by
    calc
      _ ≤ μ (⋃ k ∈ S, (A k)ᶜ) := measure_mono hcover
      _ ≤ ∑ k ∈ S, μ (A k)ᶜ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _k ∈ S, ENNReal.ofReal ε * μ univ :=
        Finset.sum_le_sum hbad
      _ = (S.card : ℝ≥0∞) * ENNReal.ofReal ε * μ univ := by
        simp [nsmul_eq_mul, mul_assoc]
      _ ≤ (B : ℝ≥0∞) * ENNReal.ofReal ε * μ univ := by
        gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (Nat.cast_nonneg B)]; simp
  have hprod : (fun w => ∏ k ∈ F, (A k).indicator (1 : X → ℝ≥0∞) w) =
      (⋂ k ∈ F, A k).indicator 1 := by
    ext w
    simp [prod_indicator_const_apply]
  rw [hprod, lintegral_indicator_one hG]
  calc
    _ = μ univ - ENNReal.ofReal ((B : ℝ) * ε) * μ univ := by
      rw [ENNReal.ofReal_sub 1 (mul_nonneg (Nat.cast_nonneg B) hε),
        ENNReal.ofReal_one, ENNReal.sub_mul (fun _ _ => measure_ne_top μ univ), one_mul]
    _ ≤ μ univ - μ (⋂ k ∈ F, A k)ᶜ := tsub_le_tsub_left htotal _
    _ = μ (⋂ k ∈ F, A k) := by
      symm
      simpa only [compl_compl] using
        (measure_compl hG.compl (measure_ne_top μ _))

theorem InsertionUnionStatement_holds :
    SFLean.Full.NCRI.Local.InsertionUnionStatement := by
  classical
  intro hRows p hp Ct hCt hOpp E hValid hSep τ hBij i hi hmass F hF z hz
  let S := F.filter (fun k => cellDistance (anchor p E i) (anchor p E k) ≤ 123)
  have hcard : S.card ≤ 247^3*p.groups*p.perCell := by
    refine (Finset.card_le_card ?_).trans (hRows p hp E hValid i hi)
    intro k hk
    obtain ⟨hkF, hkNear⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hF hkF)).1, hkNear⟩
  have hε : 0 ≤ Ct * D p ^ (-(1/4) : ℝ) :=
    mul_nonneg hCt (Real.rpow_nonneg (by linarith [hp.2.2.2.2.1]) _)
  let := rowKernel_finite p E i (τ i)
  have hbad : ∀ k ∈ S,
      rowKernel p E i (τ i) {w : Path | pass p E i k w (z k)}ᶜ ≤
        ENNReal.ofReal (Ct*D p ^ (-(1/4) : ℝ))*rowKernel p E i (τ i) univ := by
    intro k hk
    have hkF : k ∈ F := (Finset.mem_filter.mp hk).1
    have hkrow := (Finset.mem_sdiff.mp (hF hkF)).1
    have hkne : k ≠ i := by simpa using (Finset.mem_sdiff.mp (hF hkF)).2
    have hτne : τ k ≠ τ i := fun heq => hkne (hBij.injOn hkrow hi heq)
    exact hOpp E hValid hSep i hi (τ i) (hBij.mapsTo hi) hmass
      k hkrow hkne (τ k) (hBij.mapsTo hkrow) hτne (z k) (hz k hkF)
  have hcover : (⋂ k ∈ F, {w : Path | pass p E i k w (z k)})ᶜ ⊆
      ⋃ k ∈ S, {w : Path | pass p E i k w (z k)}ᶜ := by
    intro w hw
    have hn : ¬∀ k ∈ F, pass p E i k w (z k) := by simpa using hw
    push Not at hn
    obtain ⟨k, hkF, hkbad⟩ := hn
    have hkNear : cellDistance (anchor p E i) (anchor p E k) ≤ 123 := by
      by_contra hfar
      exact hkbad (fun hnear => (hfar hnear).elim)
    exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨hkF, hkNear⟩, hkbad⟩⟩
  have h := finite_insertion_bound (rowKernel p E i (τ i)) F S
    (fun k => {w : Path | pass p E i k w (z k)})
    (fun k => measurableSet_pass p E i k (z k))
    (Ct * D p ^ (-(1/4) : ℝ)) hε (247^3*p.groups*p.perCell) hcard hbad hcover
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc] using h

end SFLean.Full.W.LNX032
