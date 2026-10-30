module

public import SFLean.W.UFK07S.PeriodicGeometry
public import OAI.Analysis.HardSphere.Geometry.CoordinateLine

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.UFK07S
open SFLean.Full.Contrib.BHYP SFLean.Full.Operators

variable (ι : Type) [Fintype ι] [DecidableEq ι] (L : Length)

def smoothAlgebra : StarSubalgebra ℂ C(Periodic ι L, ℂ) where
  carrier := {f | ContDiff ℝ ∞ (fun x : ι → ℝ => f (periodicProject ι L x))}
  mul_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at *
    exact hf.mul hg
  add_mem' := by
    intro f g hf hg
    simp only [Set.mem_ofPred_eq] at *
    exact hf.add hg
  algebraMap_mem' := by
    intro c
    simp only [Set.mem_ofPred_eq, algebraMap_apply]
    exact contDiff_const
  star_mem' := by
    intro f hf
    simp only [Set.mem_ofPred_eq] at *
    exact Complex.conjCLE.contDiff.comp hf
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, ContinuousMap.zero_apply]
    exact contDiff_const
  one_mem' := by
    simp only [Set.mem_ofPred_eq, ContinuousMap.one_apply]
    exact contDiff_const

def coordinateCharacter (i : ι) : C(Periodic ι L, ℂ) :=
  (fourier 1).comp ⟨fun x => x i, continuous_apply i⟩

theorem character_smooth (i : ι) : coordinateCharacter ι L i ∈ smoothAlgebra ι L := by
  change ContDiff ℝ ∞ (fun x : ι → ℝ => fourier 1 (x i : AddCircle L.val))
  simp_rw [fourier_coe_apply]
  exact Complex.contDiff_exp.comp
    ((((contDiff_const.mul contDiff_const).mul contDiff_const).mul contDiff_const).mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)) |>.div_const _)

theorem smooth_separates : (smoothAlgebra ι L).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨_, ⟨coordinateCharacter ι L i, character_smooth ι L i, rfl⟩, ?_⟩
  change fourier 1 (x i) ≠ fourier 1 (y i)
  rw [fourier_one, fourier_one]
  intro he
  exact hi (AddCircle.injective_toCircle L.property.ne' (Subtype.ext he))

theorem smooth_dense : Dense (smoothAlgebra ι L : Set C(Periodic ι L, ℂ)) := by
  have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (smoothAlgebra ι L) (smooth_separates ι L)
  rw [dense_iff_closure_eq]
  exact congrArg (fun A : StarSubalgebra ℂ C(Periodic ι L, ℂ) =>
    (A : Set C(Periodic ι L, ℂ))) h

theorem periodicLaw_eq_canonical :
    periodicLaw ι L = (MeasureSpace.volume : Measure (Periodic ι L)) := by
  have hc : circleLaw L = (MeasureSpace.volume : Measure (AddCircle L.val)) := by
    change (Measure.map (fun x : ℝ => (x : AddCircle L.val))
      ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val))) = _
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using (AddCircle.measurePreserving_mk L.val 0).map_eq
  simp only [periodicLaw, hc]
  rfl

def torusToLp : C(Periodic ι L, ℂ) →L[ℂ] PeriodicL2 ι L := by
  letI := HFKA06.periodicLaw_finite ι L
  exact ContinuousMap.toLp 2 (periodicLaw ι L) ℂ

theorem smooth_L2_dense : DenseRange (fun f : smoothAlgebra ι L =>
    torusToLp ι L (f : C(Periodic ι L, ℂ))) := by
  letI := HFKA06.periodicLaw_finite ι L
  letI : (periodicLaw ι L).WeaklyRegular := by
    rw [periodicLaw_eq_canonical]
    infer_instance
  exact (ContinuousMap.toLp_denseRange ℂ (periodicLaw ι L) ℂ (by simp)).comp
    (smooth_dense ι L).denseRange_val (ContinuousMap.toLp 2 (periodicLaw ι L) ℂ).continuous

theorem exists_smooth_cutoff {K U : Set (Periodic ι L)}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ f : Periodic ι L → ℂ,
      ContDiff ℝ ∞ (fun x : ι → ℝ => f (periodicProject ι L x)) ∧
      EqOn f 1 K ∧ tsupport f ⊆ U := by
  obtain ⟨c, hc0, hc1, _⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl hK
    (Set.disjoint_left.mpr fun x hx hKx => hx (hKU hKx))
  let C : C(Periodic ι L, ℂ) :=
    ⟨fun x => (c x : ℂ), Complex.continuous_ofReal.comp c.continuous⟩
  obtain ⟨g, hg⟩ := (smooth_dense ι L).denseRange_val.exists_dist_lt C
    (show (0 : ℝ) < 1/8 by norm_num)
  have hclose (x : Periodic ι L) : |(g.val x).re-c x| < 1/8 := by
    have he := (ContinuousMap.dist_apply_le_dist (f := g.val) (g := C) x).trans_lt
      (show dist g.val C < 1/8 by rwa [dist_comm])
    have hh := (Complex.abs_re_le_norm (g.val x-C x)).trans_lt
      (show ‖g.val x-C x‖ < 1/8 by simpa only [dist_eq_norm] using he)
    simpa only [Complex.sub_re, Complex.ofReal_re, C, ContinuousMap.coe_mk] using hh
  let f : Periodic ι L → ℂ := fun x =>
    (Real.smoothTransition (2*(g.val x).re-1/2) : ℂ)
  have hgs : ContDiff ℝ ∞ (fun x : ι → ℝ => g.val (periodicProject ι L x)) := g.property
  refine ⟨f, Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (Complex.reCLM.contDiff.comp hgs)).sub contDiff_const)), ?_, ?_⟩
  · intro x hx
    have hc : c x = 1 := hc1 hx
    have hl : 1 ≤ 2*(g.val x).re-1/2 := by
      have hh := hclose x
      rw [hc] at hh
      linarith [(abs_lt.mp hh).1]
    change (Real.smoothTransition (2*(g.val x).re-1/2) : ℂ) = 1
    rw [Real.smoothTransition.one_of_one_le hl, Complex.ofReal_one]
  · have hs : tsupport f ⊆ {x | 1/4 ≤ (g.val x).re} := by
      apply closure_minimal ?_
        (isClosed_le continuous_const (Complex.continuous_re.comp g.val.continuous))
      intro x hx
      by_contra h
      change ¬1/4 ≤ (g.val x).re at h
      apply hx
      dsimp [f]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith [not_le.mp h]),
        Complex.ofReal_zero]
    intro x hx
    have hh := hs hx
    change 1/4 ≤ (g.val x).re at hh
    by_contra hn
    have hc : c x = 0 := hc0 hn
    have hh' := hclose x
    rw [hc, sub_zero] at hh'
    linarith [(abs_lt.mp hh').2]

end SFLean.Full.W.UFK07S
