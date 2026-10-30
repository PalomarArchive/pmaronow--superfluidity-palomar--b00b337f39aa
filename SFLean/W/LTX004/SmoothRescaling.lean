module

public import SFLean.Full.Torus.DilationNodes
public import OAI.Analysis.HardSphere.Thermodynamics.PhysicalRescaleDomain
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.LTX004
open SFLean.Full.Operators SFLean.Full.Torus

/-- Identify the explicit circle law with the donor's Lebesgue normalization. -/
theorem circleLaw_eq_donor (L : Length) :
    circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
  let : Fact (0 < L.val) := ⟨L.property⟩
  simpa only [circleLaw, realLebesgue, (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume,
    restrict_Ico_eq_restrict_Ioc, zero_add] using
    (AddCircle.measurePreserving_mk L.val 0).map_eq

theorem torusLaw_eq_donor (N : ℕ) (L : Length) :
    torusLaw N L = (MeasureSpace.volume : Measure (Configuration N L)) := by
  simp only [torusLaw, circleLaw_eq_donor]
  rfl

theorem config_ae {N : ℕ} {L J : Length} {P : Configuration N J → Prop}
    (hP : ∀ᵐ X ∂torusLaw N J, P X) :
    ∀ᵐ X ∂torusLaw N L, P (OAI.HardSphere.Rescaling.config N L J X) := by
  rw [torusLaw_eq_donor] at hP ⊢
  have hq := (OAI.HardSphere.Rescaling.config_preserving N L J).quasiMeasurePreserving
  exact hq.tendsto_ae.eventually (Measure.ae_smul_measure hP _)

/-- The frozen representative formula is the donor's continuous rescaling map. -/
theorem scaleConfig_eq (N : ℕ) (L s : Length) :
    scaleConfig N L s = OAI.HardSphere.Rescaling.config N L (scaledSide L s) := by
  funext X
  ext i j
  change ((representative N L X i j / s.val : ℝ) : AddCircle (scaledSide L s).val) =
    OAI.HardSphere.Rescaling.circle L (scaledSide L s) (X i j)
  rw [← AddCircle.coe_equivIco (p := L.val) (a := 0) (y := X i j),
    OAI.HardSphere.Rescaling.circle_project]
  congr 1
  change _ = (L.val / s.val) / L.val * _
  dsimp only [representative]
  field_simp [L.property.ne', s.property.ne']

theorem dilationAmplitude_pos (N : ℕ) (s : Length) : 0 < dilationAmplitude N s :=
  Real.rpow_pos_of_pos s.property _

theorem amplitude_eq (N : ℕ) (L s : Length) :
    OAI.HardSphere.Rescaling.amplitude N L (scaledSide L s) = dilationAmplitude N s := by
  have hJ : OAI.HardSphere.Rescaling.jacobian N L (scaledSide L s) = (s.val ^ 3) ^ N := by
    unfold OAI.HardSphere.Rescaling.jacobian scaledSide
    congr 1
    field_simp [L.property.ne', s.property.ne']
  have hpow : (dilationAmplitude N s) ^ 2 = ((s.val ^ 3) ^ N)⁻¹ := by
    unfold dilationAmplitude
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul s.property.le]
    norm_num only [Nat.cast_ofNat]
    have he : -(3 * (N : ℝ) / 2) * (2 : ℝ) = -(3 * (N : ℝ)) := by ring
    rw [he, Real.rpow_neg s.property.le, Real.rpow_mul s.property.le, Real.rpow_natCast]
    norm_num
  have hd := OAI.HardSphere.Rescaling.amplitude_sq N L (scaledSide L s)
  rw [hJ] at hd
  nlinarith [OAI.HardSphere.Rescaling.amplitude_pos N L (scaledSide L s),
    dilationAmplitude_pos N s]

/-- Pull back symmetric smooth jets between arbitrary positive torus lengths. -/
theorem smooth_rescale {N : ℕ} {L J : Length} {a : ℝ} {u : TorusJet N J}
    (hu : u ∈ torusSmoothJets N J a) :
    ∃ v ∈ torusSmoothJets N L ((L.val / J.val) * a),
      (∀ᵐ X ∂torusLaw N L, scalar v X =
        (OAI.HardSphere.Rescaling.amplitude N L J : ℂ) *
          scalar u (OAI.HardSphere.Rescaling.config N L J X)) ∧
      ∀ p, ∀ᵐ X ∂torusLaw N L, gradient v p X =
        ((J.val / L.val) * OAI.HardSphere.Rescaling.amplitude N L J : ℂ) *
          gradient u p (OAI.HardSphere.Rescaling.config N L J X) := by
  rcases hu with ⟨f, hf, hc, hs, hsym, h0, hg, rfl⟩
  let F : OAI.HardSphere.SmoothTest N J a :=
    { toFun := f
      smooth := hf
      compact := hc
      support_allowed := fun X hX i j hij => hs hX i j (ne_of_lt hij)
      memLp := by rwa [← torusLaw_eq_donor N J]
      partial_memLp := fun p => by
        change MemLp (torusDerivative N J f p) 2 _
        rw [← torusLaw_eq_donor N J]
        exact hg p }
  let g := OAI.HardSphere.Rescaling.smoothPull (L := L) F
  have g0 : MemLp g.toFun 2 (torusLaw N L) := by
    rw [torusLaw_eq_donor]
    exact g.memLp
  have gg : ∀ p, MemLp (torusDerivative N L g.toFun p) 2 (torusLaw N L) := by
    intro p
    rw [torusLaw_eq_donor]
    exact g.partial_memLp p
  refine ⟨makeJet (g0.toLp g.toFun) (fun p => (gg p).toLp _), ?_, ?_, ?_⟩
  · refine ⟨g.toFun, g.smooth, g.compact, ?_, ?_, g0, gg, rfl⟩
    · intro X hX i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact g.support_allowed hX i j hlt
      · have ht := g.support_allowed hX j i hgt
        simpa only [torusDistance, OAI.HardSphere.torusDistance, dist_comm] using ht
    · intro σ X
      change OAI.HardSphere.Rescaling.amplitude N L J •
          f (OAI.HardSphere.Rescaling.config N L J (torusPermute σ X)) =
        OAI.HardSphere.Rescaling.amplitude N L J •
          f (OAI.HardSphere.Rescaling.config N L J X)
      rw [show OAI.HardSphere.Rescaling.config N L J (torusPermute σ X) =
        torusPermute σ (OAI.HardSphere.Rescaling.config N L J X) from rfl, hsym]
  · have hh := config_ae (L := L) (MemLp.coeFn_toLp h0)
    filter_upwards [MemLp.coeFn_toLp g0, hh] with X hx hy
    change (g0.toLp g.toFun) X = _
    change _ = (OAI.HardSphere.Rescaling.amplitude N L J : ℂ) *
      (h0.toLp f) (OAI.HardSphere.Rescaling.config N L J X)
    rw [hx, hy]
    exact RCLike.real_smul_eq_coe_mul _ _
  · intro p
    have hh := config_ae (L := L) (MemLp.coeFn_toLp (hg p))
    filter_upwards [MemLp.coeFn_toLp (gg p), hh] with X hx hy
    change ((gg p).toLp _) X = _
    change _ = ((J.val / L.val) * OAI.HardSphere.Rescaling.amplitude N L J : ℂ) *
      ((hg p).toLp _) (OAI.HardSphere.Rescaling.config N L J X)
    rw [hx, hy]
    have h := OAI.HardSphere.Rescaling.coord_pull F
      (OAI.HardSphere.Rescaling.amplitude N L J) p X
    change torusDerivative N L g.toFun p X =
      (J.val / L.val) • (OAI.HardSphere.Rescaling.amplitude N L J •
        torusDerivative N J f p (OAI.HardSphere.Rescaling.config N L J X)) at h
    rw [h]
    simp only [Complex.real_smul, Complex.ofReal_div]
    ring

theorem SmoothDilationStatement_holds : SFLean.Full.Torus.SmoothDilationStatement := by
  intro _hL2 N L s a _ha
  have hcut : (L.val / (scaledSide L s).val) * (a / s.val) = a := by
    dsimp only [scaledSide]
    field_simp [L.property.ne', s.property.ne']
  have hcut' : ((scaledSide L s).val / L.val) * a = a / s.val := by
    dsimp only [scaledSide]
    field_simp [L.property.ne', s.property.ne']
  have hfactor : (((scaledSide L s).val / L.val) *
      OAI.HardSphere.Rescaling.amplitude N L (scaledSide L s) : ℂ) =
      (dilationAmplitude N s / s.val : ℂ) := by
    have hr : ((scaledSide L s).val / L.val) *
        OAI.HardSphere.Rescaling.amplitude N L (scaledSide L s) =
        dilationAmplitude N s / s.val := by
      rw [amplitude_eq]
      dsimp only [scaledSide]
      field_simp [L.property.ne', s.property.ne']
    exact_mod_cast hr
  constructor
  · intro u hu
    obtain ⟨v, hv, hv0, hvg⟩ := smooth_rescale (L := L) hu
    refine ⟨v, hcut ▸ hv, ?_, ?_⟩
    · simpa only [amplitude_eq, scaleConfig_eq] using hv0
    · intro p
      simpa only [hfactor, scaleConfig_eq] using hvg p
  · intro v hv
    obtain ⟨u, hu, hu0, hug⟩ := smooth_rescale (L := scaledSide L s) hv
    have hAB : (dilationAmplitude N s : ℂ) *
        (OAI.HardSphere.Rescaling.amplitude N (scaledSide L s) L : ℂ) = 1 := by
      have hr := OAI.HardSphere.Rescaling.amplitude_inverse N L (scaledSide L s)
      rw [amplitude_eq] at hr
      exact_mod_cast hr
    have hratio : (L.val : ℂ) / ((scaledSide L s).val : ℂ) = (s.val : ℂ) := by
      have hr : L.val / (scaledSide L s).val = s.val := by
        dsimp only [scaledSide]
        field_simp [L.property.ne', s.property.ne']
      exact_mod_cast hr
    have hgrad : (dilationAmplitude N s / s.val : ℂ) *
        ((L.val / (scaledSide L s).val) *
          OAI.HardSphere.Rescaling.amplitude N (scaledSide L s) L : ℂ) = 1 := by
      rw [hratio]
      calc
        _ = (dilationAmplitude N s : ℂ) *
            (OAI.HardSphere.Rescaling.amplitude N (scaledSide L s) L : ℂ) := by
          field_simp [show (s.val : ℂ) ≠ 0 by exact_mod_cast s.property.ne']
        _ = 1 := hAB
    refine ⟨u, hcut' ▸ hu, ?_, ?_⟩
    · have hh := config_ae (L := L) hu0
      filter_upwards [hh] with X hx
      rw [OAI.HardSphere.Rescaling.config_inverse] at hx
      rw [scaleConfig_eq, hx, ← mul_assoc, hAB, one_mul]
    · intro p
      have hh := config_ae (L := L) (hug p)
      filter_upwards [hh] with X hx
      rw [OAI.HardSphere.Rescaling.config_inverse] at hx
      rw [scaleConfig_eq, hx, ← mul_assoc, hgrad, one_mul]

end SFLean.Full.W.LTX004
