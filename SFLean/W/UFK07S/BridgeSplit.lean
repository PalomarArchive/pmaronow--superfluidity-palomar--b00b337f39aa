module

public import SFLean.W.PATH018.Core
public import SFLean.W.SLW042.BinaryGeometry

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Defs.Paths

abbrev BridgeFamily (ι : Type) := ι → C(Time, ℝ)

def bridgeFamilyLaw (ι : Type) [Fintype ι] : Measure (BridgeFamily ι) :=
  Measure.pi (fun _ => bridgeLaw)

theorem bridgeFamily_probability (ι : Type) [Fintype ι] :
    IsProbabilityMeasure (bridgeFamilyLaw ι) := by
  let : IsProbabilityMeasure bridgeLaw := by
    rw [OAIBridge.bridge_correspondence.2]
    infer_instance
  unfold bridgeFamilyLaw
  infer_instance

def cutGaussian (ι : Type) [Fintype ι] (u : Time) : Measure (ι → ℝ) :=
  Measure.pi (fun _ => ProbabilityTheory.gaussianReal 0 (Real.toNNReal (u.val-u.val^2)))

def familyScale (ι : Type) (a : ℝ) (b : BridgeFamily ι) : BridgeFamily ι := fun i => a • b i

def familyTriple (ι : Type) (u : Time) (b : BridgeFamily ι) :
    ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι :=
  ((fun i => b i u, fun i => OAI.HardSphere.Wiener.bridgePrefix u (b i)),
    fun i => OAI.HardSphere.Wiener.bridgeRemainder u (b i))

theorem familyTriple_law (ι : Type) [Fintype ι] (u : Time) :
    (bridgeFamilyLaw ι).map (familyTriple ι u) =
      ((cutGaussian ι u).prod
        ((bridgeFamilyLaw ι).map (familyScale ι (Real.sqrt u.val)))).prod
          ((bridgeFamilyLaw ι).map (familyScale ι (Real.sqrt (1-u.val)))) := by
  let : IsProbabilityMeasure bridgeLaw := by
    rw [OAIBridge.bridge_correspondence.2]
    infer_instance
  let g := ProbabilityTheory.gaussianReal 0 (Real.toNNReal (u.val-u.val^2))
  let l := bridgeLaw.map (fun b : C(Time, ℝ) => Real.sqrt u.val • b)
  let r := bridgeLaw.map (fun b : C(Time, ℝ) => Real.sqrt (1-u.val) • b)
  let T (b : C(Time, ℝ)) :=
    ((b u, OAI.HardSphere.Wiener.bridgePrefix u b), OAI.HardSphere.Wiener.bridgeRemainder u b)
  have hT : Measurable T := by unfold T; fun_prop
  have hscalar : bridgeLaw.map T = (g.prod l).prod r := by
    dsimp [g, l, r, T]
    rw [OAIBridge.bridge_correspondence.2]
    exact OAI.HardSphere.Wiener.bridge_three_law u
  have hcoords : (bridgeFamilyLaw ι).map (fun b i => T (b i)) =
      Measure.pi (fun _ : ι => (g.prod l).prod r) := by
    unfold bridgeFamilyLaw
    rw [Measure.pi_map_pi (fun _ => hT.aemeasurable)]
    simp only [hscalar]
  have h₁ := measurePreserving_arrowProdEquivProdArrow ℝ C(Time, ℝ) ι
    (fun _ => g) (fun _ => l)
  have h₂ := measurePreserving_arrowProdEquivProdArrow (ℝ × C(Time, ℝ)) C(Time, ℝ)
    ι (fun _ => g.prod l) (fun _ => r)
  have ht := (h₁.prod (MeasurePreserving.id (Measure.pi (fun _ : ι => r)))).comp h₂
  have hl : (bridgeFamilyLaw ι).map (familyScale ι (Real.sqrt u.val)) =
      Measure.pi (fun _ : ι => l) := by
    unfold bridgeFamilyLaw familyScale l
    exact Measure.pi_map_pi (fun _ => (by fun_prop :
      Measurable (fun b : C(Time, ℝ) => Real.sqrt u.val • b)).aemeasurable)
  have hr : (bridgeFamilyLaw ι).map (familyScale ι (Real.sqrt (1-u.val))) =
      Measure.pi (fun _ : ι => r) := by
    unfold bridgeFamilyLaw familyScale r
    exact Measure.pi_map_pi (fun _ => (by fun_prop :
      Measurable (fun b : C(Time, ℝ) => Real.sqrt (1-u.val) • b)).aemeasurable)
  rw [hl, hr]
  change _ = ((Measure.pi (fun _ : ι => g)).prod (Measure.pi (fun _ : ι => l))).prod
    (Measure.pi (fun _ : ι => r))
  rw [← ht.map_eq, ← hcoords,
    Measure.map_map (f := fun (b : BridgeFamily ι) (i : ι) => T (b i)) ht.measurable
      (Measurable.of_eval fun i => hT.comp (measurable_pi_apply i))]
  rfl

def scaleTriple (ι : Type) (u : Time) (p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι) :
    ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι :=
  ((p.1.1, familyScale ι (Real.sqrt u.val) p.1.2), familyScale ι (Real.sqrt (1-u.val)) p.2)

theorem scaleTriple_law (ι : Type) [Fintype ι] (u : Time) :
    (((cutGaussian ι u).prod (bridgeFamilyLaw ι)).prod (bridgeFamilyLaw ι)).map
      (scaleTriple ι u) = (bridgeFamilyLaw ι).map (familyTriple ι u) := by
  let : IsProbabilityMeasure (cutGaussian ι u) := by unfold cutGaussian; infer_instance
  let : IsProbabilityMeasure (bridgeFamilyLaw ι) := bridgeFamily_probability ι
  rw [familyTriple_law]
  have hl : MeasurePreserving (familyScale ι (Real.sqrt u.val)) (bridgeFamilyLaw ι)
      ((bridgeFamilyLaw ι).map (familyScale ι (Real.sqrt u.val))) :=
    ⟨by unfold familyScale; fun_prop, rfl⟩
  have hr : MeasurePreserving (familyScale ι (Real.sqrt (1-u.val))) (bridgeFamilyLaw ι)
      ((bridgeFamilyLaw ι).map (familyScale ι (Real.sqrt (1-u.val)))) :=
    ⟨by unfold familyScale; fun_prop, rfl⟩
  exact (((MeasurePreserving.id (cutGaussian ι u)).prod hl).prod hr).map_eq

variable {ι : Type} [Fintype ι]

def rawPath (κ : ι → ℝ) (t : Duration) (x y : ι → ℝ) (b : BridgeFamily ι) :
    C(Time, ι → ℝ) :=
  ⟨fun u i => x i + u.val*(y i-x i) + Real.sqrt (2*κ i*t.val)*b i u, by fun_prop⟩

@[fun_prop] theorem continuous_rawPath (κ : ι → ℝ) (t : Duration) :
    Continuous (fun p : ((ι → ℝ) × (ι → ℝ)) × BridgeFamily ι =>
      rawPath κ t p.1.1 p.1.2 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (((ι → ℝ) × (ι → ℝ)) × BridgeFamily ι) × Time =>
    fun i => p.1.1.1 i+p.2.val*(p.1.1.2 i-p.1.1.1 i)+Real.sqrt (2*κ i*t.val)*p.1.2 i p.2)
  fun_prop

def splitPath (s t : Duration) (p : C(Time, ι → ℝ)) :
    (ι → ℝ) × (C(Time, ι → ℝ) × C(Time, ι → ℝ)) :=
  (p (PATH018.cutTime s t),
    p.comp ⟨prefixTime s t, by unfold prefixTime; fun_prop⟩,
    p.comp ⟨suffixTime s t, by unfold suffixTime; fun_prop⟩)

def cutMean (s t : Duration) (x y : ι → ℝ) (i : ι) : ℝ :=
  x i + (PATH018.cutTime s t).val*(y i-x i)

def cutPosition (κ : ι → ℝ) (s t : Duration) (x y z : ι → ℝ) (i : ι) : ℝ :=
  cutMean s t x y i + Real.sqrt (2*κ i*(s.val+t.val))*z i

def splitFromTriple (κ : ι → ℝ) (s t : Duration) (x y : ι → ℝ)
    (p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι) :
    (ι → ℝ) × (C(Time, ι → ℝ) × C(Time, ι → ℝ)) :=
  (cutPosition κ s t x y p.1.1,
    rawPath κ (addDuration s t) x (cutPosition κ s t x y p.1.1) p.1.2,
    rawPath κ (addDuration s t) (cutPosition κ s t x y p.1.1) y p.2)

def splitFromIndependent (κ : ι → ℝ) (s t : Duration) (x y : ι → ℝ)
    (p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι) :
    (ι → ℝ) × (C(Time, ι → ℝ) × C(Time, ι → ℝ)) :=
  (cutPosition κ s t x y p.1.1,
    rawPath κ s x (cutPosition κ s t x y p.1.1) p.1.2,
    rawPath κ t (cutPosition κ s t x y p.1.1) y p.2)

theorem splitFromTriple_familyTriple (κ : ι → ℝ) (s t : Duration) (x y : ι → ℝ)
    (b : BridgeFamily ι) :
    splitFromTriple κ s t x y (familyTriple ι (PATH018.cutTime s t) b) =
      splitPath s t (rawPath κ (addDuration s t) x y b) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · ext u i
      simp only [splitFromTriple, familyTriple, rawPath, splitPath, cutPosition, cutMean,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        OAI.HardSphere.Wiener.bridgePrefix_apply, PATH018.prefixTime_eq]
      change _ = x i + ((PATH018.cutTime s t).val*u.val)*(y i-x i) +
        Real.sqrt (2*κ i*(s.val+t.val))*b i (OAI.HardSphere.Wiener.prefixTime _ u)
      dsimp only [addDuration]
      ring
    · ext u i
      simp only [splitFromTriple, familyTriple, rawPath, splitPath, cutPosition, cutMean,
        ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        OAI.HardSphere.Wiener.bridgeRemainder_apply, PATH018.suffixTime_eq]
      change _ = x i + ((PATH018.cutTime s t).val+(1-(PATH018.cutTime s t).val)*u.val)*
        (y i-x i) + Real.sqrt (2*κ i*(s.val+t.val))*b i
          (OAI.HardSphere.Wiener.suffixTime _ u)
      dsimp only [addDuration]
      ring

theorem sqrt_prefix (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (s t : Duration) (i : ι) :
    Real.sqrt (2*κ i*(s.val+t.val))*Real.sqrt (PATH018.cutTime s t).val =
      Real.sqrt (2*κ i*s.val) := by
  have hi := hκ i
  have hs := s.property
  have ht := t.property
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*κ i*(s.val+t.val)), PATH018.cutTime_val]
  congr 1
  field_simp [(add_pos s.property t.property).ne']

theorem sqrt_suffix (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i) (s t : Duration) (i : ι) :
    Real.sqrt (2*κ i*(s.val+t.val))*Real.sqrt (1-(PATH018.cutTime s t).val) =
      Real.sqrt (2*κ i*t.val) := by
  have hi := hκ i
  have hs := s.property
  have ht := t.property
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 2*κ i*(s.val+t.val)), PATH018.cutTime_val]
  congr 1
  field_simp [(add_pos s.property t.property).ne']
  <;> ring

theorem splitFromTriple_scaleTriple (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (s t : Duration) (x y : ι → ℝ)
    (p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι) :
    splitFromTriple κ s t x y (scaleTriple ι (PATH018.cutTime s t) p) =
      splitFromIndependent κ s t x y p := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · ext u i
    change _ + Real.sqrt (2*κ i*(s.val+t.val))*
      (Real.sqrt (PATH018.cutTime s t).val*p.1.2 i u) = _
    rw [← mul_assoc, sqrt_prefix κ hκ]
    rfl
  · ext u i
    change _ + Real.sqrt (2*κ i*(s.val+t.val))*
      (Real.sqrt (1-(PATH018.cutTime s t).val)*p.2 i u) = _
    rw [← mul_assoc, sqrt_suffix κ hκ]
    rfl

theorem normalized_split_law (κ : ι → ℝ) (hκ : ∀ i, 0 < κ i)
    (s t : Duration) (x y : ι → ℝ) :
    ((bridgeFamilyLaw ι).map (rawPath κ (addDuration s t) x y)).map (splitPath s t) =
      (((cutGaussian ι (PATH018.cutTime s t)).prod (bridgeFamilyLaw ι)).prod
        (bridgeFamilyLaw ι)).map (splitFromIndependent κ s t x y) := by
  have hraw : Measurable (rawPath κ (addDuration s t) x y) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : BridgeFamily ι × Time => fun i =>
      x i+p.2.val*(y i-x i)+Real.sqrt (2*κ i*(s.val+t.val))*p.1 i p.2)
    fun_prop
  have hsplit : Measurable (splitPath (ι := ι) s t) := by
    unfold splitPath
    exact ((continuous_eval_const _).prodMk
      ((ContinuousMap.continuous_precomp _).prodMk
        (ContinuousMap.continuous_precomp _))).measurable
  have htriple : Measurable (splitFromTriple κ s t x y) := by
    have hcut : Continuous (fun p : ((ι → ℝ) × BridgeFamily ι) × BridgeFamily ι =>
        cutPosition κ s t x y p.1.1) := by
      unfold cutPosition cutMean
      fun_prop
    exact (hcut.prodMk
      (((continuous_rawPath κ (addDuration s t)).comp
        ((continuous_const.prodMk hcut).prodMk (continuous_snd.comp continuous_fst))).prodMk
        ((continuous_rawPath κ (addDuration s t)).comp
          ((hcut.prodMk continuous_const).prodMk continuous_snd)))).measurable
  rw [Measure.map_map hsplit hraw]
  calc
    _ = ((bridgeFamilyLaw ι).map (familyTriple ι (PATH018.cutTime s t))).map
        (splitFromTriple κ s t x y) := by
      rw [Measure.map_map htriple (by unfold familyTriple; fun_prop)]
      congr 1
      funext b
      exact (splitFromTriple_familyTriple κ s t x y b).symm
    _ = _ := by
      rw [← scaleTriple_law, Measure.map_map htriple (by unfold scaleTriple familyScale; fun_prop)]
      congr 1
      funext p
      exact splitFromTriple_scaleTriple κ hκ s t x y p

end SFLean.Full.W.UFK07S
