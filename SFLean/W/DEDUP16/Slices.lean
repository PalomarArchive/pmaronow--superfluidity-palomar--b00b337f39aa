module

public import SFLean.W.AFD27.ColorJets
public import SFLean.W.THX006.JetReconstruction

@[expose] public section

noncomputable section

open Classical MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.DEDUP16

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW008 SFLean.Full.W.THX006

def coordinateSlice {g : Geometry} {J a b : ℕ}
    (F : Config a × Config b → Config J) (u : Scalar g J) (Z : Config b) :
    Scalar g a := sliceL2 (configLaw g a) (fun W => u (F W)) Z

theorem coordinateSlice_stronglyMeasurable {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J} (hF : Measurable F) (u : Scalar g J) :
    StronglyMeasurable (coordinateSlice F u) := by
  let := configLaw_sigmaFinite g a
  exact sliceL2_stronglyMeasurable _ ((Lp.stronglyMeasurable u).comp_measurable hF)

theorem coordinateSlice_integrable_norm_sq {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (u : Scalar g J) :
    Integrable (fun Z => ‖coordinateSlice F u Z‖ ^ 2) (configLaw g b) := by
  let := configLaw_sigmaFinite g a
  let := configLaw_sigmaFinite g b
  exact sliceL2_integrable_norm_sq _ _
    ((Lp.stronglyMeasurable u).comp_measurable hF.measurable)
    ((Lp.memLp u).comp_measurePreserving hF)

theorem coordinateSlice_integral_norm_sq {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (u : Scalar g J) :
    (∫ Z, ‖coordinateSlice F u Z‖ ^ 2 ∂configLaw g b) = ‖u‖ ^ 2 := by
  let := configLaw_sigmaFinite g a
  let := configLaw_sigmaFinite g b
  have hs := sliceL2_integral_norm_sq (configLaw g a) (configLaw g b)
    (f := fun W => u (F W))
    ((Lp.stronglyMeasurable u).comp_measurable hF.measurable)
    ((Lp.memLp u).comp_measurePreserving hF)
  have hm := integral_map_of_stronglyMeasurable
    (μ := (configLaw g a).prod (configLaw g b)) hF.measurable
    ((Lp.stronglyMeasurable u).norm.pow 2)
  rw [hF.map_eq] at hm
  exact hs.trans (hm.symm.trans (OAI.IndicatorStrong.norm_sq_integral u).symm)

theorem state_map_norm_sq_summable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : Geometry} {J : ℕ} {σ : State g J}
    (hσ : spectralStateValid σ) (hk : finiteKinetic σ) (A : Jet g J →L[ℂ] E) :
    Summable (fun n => σ.weight n * ‖A (σ.vector n)‖ ^ 2) := by
  let H := SFLean.Full.W.THW020.hilbertJetEquiv g J
  let B := A.comp H.toContinuousLinearMap
  have hnorm (u : Jet g J) : ‖A u‖ ^ 2 ≤
      ‖B‖ ^ 2 * (‖u.1‖ ^ 2 + kinetic u) := by
    have hH : ‖H.symm u‖ ^ 2 = ‖u.1‖ ^ 2 + kinetic u := by
      simpa only [H, ContinuousLinearEquiv.apply_symm_apply] using
        SFLean.Full.W.THW020.hilbertJet_norm_sq (H.symm u)
    have hb := pow_le_pow_left₀ (norm_nonneg _) (B.le_opNorm (H.symm u)) 2
    simpa only [B, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
      mul_pow, hH] using hb
  have hs : Summable (fun n => σ.weight n * (‖(σ.vector n).1‖ ^ 2 +
      kinetic (σ.vector n))) := by
    simpa only [mul_add, SFLean.Full.W.THW025.weight_mul_norm_sq hσ] using
      hσ.2.1.summable.add hk
  apply Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hσ.1 n) (sq_nonneg _))
    (fun n => (mul_le_mul_of_nonneg_left (hnorm (σ.vector n)) (hσ.1 n)).trans_eq
      (by ring)) (hs.mul_left (‖B‖ ^ 2))

def weightedCoordinateSlice {g : Geometry} {J a b : ℕ}
    (σ : State g J) (A : Jet g J →L[ℂ] Scalar g J)
    (F : Config a × Config b → Config J) (z : ℕ × Config b) : Scalar g a :=
  (Real.sqrt (σ.weight z.1) : ℂ) • coordinateSlice F (A (σ.vector z.1)) z.2

theorem weightedCoordinateSlice_stronglyMeasurable {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J} (hF : Measurable F)
    (σ : State g J) (A : Jet g J →L[ℂ] Scalar g J) :
    StronglyMeasurable (weightedCoordinateSlice σ A F) := by
  unfold weightedCoordinateSlice
  exact stronglyMeasurable_countable_family (fun n =>
    (coordinateSlice_stronglyMeasurable (g := g) hF (A (σ.vector n))).const_smul
      (Real.sqrt (σ.weight n) : ℂ))

theorem weightedCoordinateSlice_memLp {g : Geometry} {J a b : ℕ}
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    {σ : State g J} (hσ : spectralStateValid σ) (hk : finiteKinetic σ)
    (A : Jet g J →L[ℂ] Scalar g J) :
    MemLp (weightedCoordinateSlice σ A F) 2 (Measure.count.prod (configLaw g b)) := by
  let := configLaw_sigmaFinite g b
  have hm := weightedCoordinateSlice_stronglyMeasurable hF.measurable σ A
  have hn (n : ℕ) (Z : Config b) :
      ‖weightedCoordinateSlice σ A F (n,Z)‖ ^ 2 =
        σ.weight n * ‖coordinateSlice F (A (σ.vector n)) Z‖ ^ 2 := by
    simp only [weightedCoordinateSlice, norm_smul, mul_pow, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hσ.1 n)]
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  have heq : (fun z => ‖weightedCoordinateSlice σ A F z‖ ^ 2) =
      fun z : ℕ × Config b => σ.weight z.1 *
        ‖coordinateSlice F (A (σ.vector z.1)) z.2‖ ^ 2 := funext (fun z => hn z.1 z.2)
  rw [heq]
  apply integrable_count_prod (v := fun n Z =>
    σ.weight n * ‖coordinateSlice F (A (σ.vector n)) Z‖ ^ 2)
  · intro n
    exact ((coordinateSlice_stronglyMeasurable hF.measurable
      (A (σ.vector n))).norm.pow 2).const_mul _
  · intro n
    exact (coordinateSlice_integrable_norm_sq hF (A (σ.vector n))).const_mul _
  · simpa only [Real.norm_of_nonneg (mul_nonneg (hσ.1 _) (sq_nonneg _)),
      integral_const_mul, coordinateSlice_integral_norm_sq hF] using
      state_map_norm_sq_summable hσ hk A

def coordinateJetSlice {g : Geometry} {J a b : ℕ}
    (F : Config a × Config b → Config J) (ι : Fin a → Fin J)
    (u : Jet g J) (Z : Config b) : Jet g a :=
  (coordinateSlice F u.1 Z, fun p => coordinateSlice F (u.2 (ι p.1,p.2)) Z)

def colorSliceEnsemble {g : Geometry} {J a b : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (σ : State g J) (j : Fin (J+1)) (w : ℝ)
    (F : Config a × Config b → Config J) (ι : Fin a → Fin J)
    (z : ℕ × Config b) : Jet g a :=
  let C := SFLean.Full.W.AFD27.colorJet hm (SFLean.Full.W.THW071.firstLabels J j.val)
  let c : ℂ := Real.sqrt ((Nat.choose J j.val : ℝ) / w)
  (c • weightedCoordinateSlice σ ((ContinuousLinearMap.fst ℂ
      (Scalar g J) (Direction J → Scalar g J)).comp C) F z,
    fun p => c • weightedCoordinateSlice σ
      (((ContinuousLinearMap.proj (ι p.1,p.2)).comp
        (ContinuousLinearMap.snd ℂ (Scalar g J) (Direction J → Scalar g J))).comp C) F z)

theorem colorSliceEnsemble_memLp {g : Geometry} {J a b : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {σ : State g J} (hσ : spectralStateValid σ)
    (hk : finiteKinetic σ) (j : Fin (J+1)) (w : ℝ)
    {F : Config a × Config b → Config J}
    (hF : MeasurePreserving F ((configLaw g a).prod (configLaw g b)) (configLaw g J))
    (ι : Fin a → Fin J) :
    MemLp (colorSliceEnsemble hm σ j w F ι) 2
      (Measure.count.prod (configLaw g b)) := by
  unfold colorSliceEnsemble
  apply MemLp.of_fst_snd
  constructor
  · exact (weightedCoordinateSlice_memLp (g := g) (a := a) hF hσ hk _).const_smul
      (Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ)
  · apply MemLp.of_eval
    intro p
    exact (weightedCoordinateSlice_memLp (g := g) (a := a) hF hσ hk _).const_smul
      (Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ)

theorem colorSliceEnsemble_stronglyMeasurable {g : Geometry} {J a b : ℕ}
    {O : Set Point} {m : Masks} (hm : masksValid g O m) (σ : State g J)
    (j : Fin (J+1)) (w : ℝ) {F : Config a × Config b → Config J}
    (hF : Measurable F) (ι : Fin a → Fin J) :
    StronglyMeasurable (colorSliceEnsemble hm σ j w F ι) := by
  let := configLaw_sigmaFinite g a
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  borelize ↥(Scalar g a)
  unfold colorSliceEnsemble
  apply StronglyMeasurable.prodMk
  · exact (weightedCoordinateSlice_stronglyMeasurable (g := g) (a := a)
      hF σ _).const_smul (Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ)
  · apply Measurable.stronglyMeasurable
    apply measurable_pi_iff.mpr
    intro p
    exact ((weightedCoordinateSlice_stronglyMeasurable (g := g) (a := a)
      hF σ _).const_smul (Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ)).measurable

theorem colorSliceEnsemble_eq {g : Geometry} {J a b : ℕ} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (σ : State g J) (j : Fin (J+1)) (w : ℝ)
    (F : Config a × Config b → Config J) (ι : Fin a → Fin J) (z : ℕ × Config b) :
    colorSliceEnsemble hm σ j w F ι z =
      (Real.sqrt ((Nat.choose J j.val : ℝ) / w) : ℂ) •
        (Real.sqrt (σ.weight z.1) : ℂ) • coordinateJetSlice F ι
          (SFLean.Full.W.AFD27.colorJet hm (SFLean.Full.W.THW071.firstLabels J j.val)
            (σ.vector z.1)) z.2 := rfl

def insideCoordinates {J : ℕ} (j : Fin (J+1)) :
    Config j.val × Config (J-j.val) → Config J :=
  fun Z => joinConfig (Nat.le_of_lt_succ j.isLt) Z.1 Z.2

def outsideCoordinates {J : ℕ} (j : Fin (J+1)) :
    Config (J-j.val) × Config j.val → Config J :=
  fun Z => joinConfig (Nat.le_of_lt_succ j.isLt) Z.2 Z.1

def insideIndex {J : ℕ} (j : Fin (J+1)) : Fin j.val → Fin J :=
  Fin.castLE (Nat.le_of_lt_succ j.isLt)

def outsideIndex {J : ℕ} (j : Fin (J+1)) (i : Fin (J-j.val)) : Fin J :=
  ⟨j.val+i.val, by have hi := i.isLt; omega⟩

theorem insideCoordinates_measurePreserving (g : Geometry) {J : ℕ} (j : Fin (J+1)) :
    MeasurePreserving (insideCoordinates j)
      ((configLaw g j.val).prod (configLaw g (J-j.val))) (configLaw g J) :=
  joinConfig_measurePreserving g (Nat.le_of_lt_succ j.isLt)

theorem outsideCoordinates_measurePreserving (g : Geometry) {J : ℕ} (j : Fin (J+1)) :
    MeasurePreserving (outsideCoordinates j)
      ((configLaw g (J-j.val)).prod (configLaw g j.val)) (configLaw g J) := by
  let := configLaw_sigmaFinite g j.val
  let := configLaw_sigmaFinite g (J-j.val)
  exact (joinConfig_measurePreserving g (Nat.le_of_lt_succ j.isLt)).comp
    Measure.measurePreserving_swap

end SFLean.Full.W.DEDUP16
