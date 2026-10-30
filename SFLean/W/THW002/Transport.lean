module

public import SFLean.W.THW002.Poincare

@[expose] public section

noncomputable section
open MeasureTheory Set Filter Function
open scoped Topology BigOperators ContDiff

namespace SFLean.Full.W.THW002
open SFLean.Full.Thermal.Energy

def configEquiv (j : ℕ) : (Fin (j*3) → ℝ) ≃L[ℝ] Config j where
  toFun x i a := x (finProdFinEquiv (i,a))
  invFun X k := X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by
    funext k
    exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv X := by
    funext i a
    change X (finProdFinEquiv.symm (finProdFinEquiv (i,a))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i,a))).2 = X i a
    rw [Equiv.symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp] lemma configEquiv_apply (j : ℕ) (x : Fin (j*3) → ℝ) (i : Fin j) (a : Fin 3) :
    configEquiv j x i a = x (finProdFinEquiv (i,a)) := rfl

@[simp] lemma configEquiv_symm_apply (j : ℕ) (X : Config j) (k : Fin (j*3)) :
    (configEquiv j).symm X k =
      X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

lemma configEquiv_symm_preserving (j : ℕ) :
    MeasurePreserving (configEquiv j).symm (configLaw (.container univ) j)
      (flatLaw (j*3)) := by
  change MeasurePreserving (configEquiv j).symm
    (volume : Measure (Config j)) (volume : Measure (Fin (j*3) → ℝ))
  refine ⟨(configEquiv j).symm.continuous.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (configEquiv j).symm.continuous.measurable
    (MeasurableSet.univ_pi hs)]
  have hpre : (configEquiv j).symm ⁻¹' univ.pi s =
      univ.pi (fun i : Fin j => univ.pi (fun a : Fin 3 => s (finProdFinEquiv (i,a)))) := by
    ext X
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h i a
      simpa only [configEquiv_symm_apply, Equiv.symm_apply_apply] using
        h (finProdFinEquiv (i,a))
    · intro h k
      simpa only [configEquiv_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply] using
        h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  rw [hpre, volume_pi_pi]
  simp only [volume_pi_pi]
  exact (Fintype.prod_prod_type
    (fun p : Fin j × Fin 3 => (volume : Measure ℝ) (s (finProdFinEquiv p)))).symm.trans
      (finProdFinEquiv.prod_comp (fun k => (volume : Measure ℝ) (s k)))

lemma configEquiv_preserving (j : ℕ) :
    MeasurePreserving (configEquiv j) (flatLaw (j*3))
      (configLaw (.container univ) j) := by
  exact MeasurePreserving.symm (configEquiv j).symm.toHomeomorph.toMeasurableEquiv
    (configEquiv_symm_preserving j)

def flatCenter (j : ℕ) (c : Point) (l : ℝ) : Fin (j*3) → ℝ :=
  fun k => c (finProdFinEquiv.symm k).2 + l/2

lemma configEquiv_single (j : ℕ) (k : Fin (j*3)) :
    configEquiv j (Pi.single k 1) =
      Pi.single (finProdFinEquiv.symm k).1 (Pi.single (finProdFinEquiv.symm k).2 1) := by
  ext i a
  change (Pi.single k 1 : Fin (j*3) → ℝ) (finProdFinEquiv (i,a)) =
    (Pi.single (finProdFinEquiv.symm k).1
      (Pi.single (finProdFinEquiv.symm k).2 1) : Config j) i a
  have he : finProdFinEquiv (i,a) = k ↔
      i = (finProdFinEquiv.symm k).1 ∧ a = (finProdFinEquiv.symm k).2 := by
    rw [← finProdFinEquiv.eq_symm_apply]
    exact Prod.ext_iff
  simp only [Pi.single_apply, he, ite_apply, Pi.zero_apply]
  split_ifs <;> simp_all

def configCube (j : ℕ) (c : Point) (l : ℝ) : Set (Config j) :=
  univ.pi (fun _ => cube c l)

lemma cube_eq_pi (c : Point) (l : ℝ) :
    cube c l = univ.pi (fun a => Icc (c a) (c a+l)) := by
  ext x
  simp only [cube, mem_ofPred_eq, mem_univ_pi, mem_Icc]

lemma configCube_compact (j : ℕ) (c : Point) (l : ℝ) :
    IsCompact (configCube j c l) := by
  rw [configCube, cube_eq_pi]
  exact isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))

lemma cubeLaw_restrict (j : ℕ) (c : Point) (l : ℝ) :
    cubeLaw j c l =
      (configLaw (.container univ) j).restrict (configCube j c l) := by
  change (Measure.pi (fun _ : Fin j =>
    (volume : Measure Point).restrict (cube c l))) =
      (Measure.pi (fun _ : Fin j => (volume : Measure Point))).restrict
        (univ.pi (fun _ => cube c l))
  exact (Measure.restrict_pi_pi _ _).symm

lemma configCube_preimage (j : ℕ) (c : Point) {l : ℝ} (hl : 0 < l) :
    configEquiv j ⁻¹' configCube j c l =
      realScaledCube (j*3) (flatCenter j c l) (l/2) := by
  have hscaled : realScaledCube (j*3) (flatCenter j c l) (l/2) =
      univ.pi (fun k => Icc (c (finProdFinEquiv.symm k).2)
        (c (finProdFinEquiv.symm k).2+l)) := by
    rw [realScaledCube_eq_closedBall _ _ (by positivity), closedBall_pi _ (by positivity)]
    apply congrArg (Set.pi univ)
    funext k
    rw [Real.closedBall_eq_Icc]
    congr 1 <;> simp only [flatCenter] <;> ring
  rw [hscaled]
  ext x
  simp only [mem_preimage, configCube, mem_univ_pi, cube, mem_ofPred_eq,
    configEquiv_apply, mem_Icc]
  constructor
  · intro h k
    simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using
      h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  · intro h i a
    simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv (i,a))

lemma configCube_preserving (j : ℕ) (c : Point) {l : ℝ} (hl : 0 < l) :
    MeasurePreserving (configEquiv j)
      ((flatLaw (j*3)).restrict (realScaledCube (j*3) (flatCenter j c l) (l/2)))
      (cubeLaw j c l) := by
  have h := (configEquiv_preserving j).restrict_preimage
    (configCube_compact j c l).measurableSet
  rw [configCube_preimage j c hl, ← cubeLaw_restrict] at h
  exact h

lemma cube_integral_flat (j : ℕ) (c : Point) {l : ℝ} (hl : 0 < l)
    (f : Config j → ℝ) :
    (∫ X, f X ∂cubeLaw j c l) =
      ∫ x in realScaledCube (j*3) (flatCenter j c l) (l/2),
        f (configEquiv j x) ∂flatLaw (j*3) := by
  exact ((configCube_preserving j c hl).integral_comp
    (configEquiv j).toHomeomorph.measurableEmbedding f).symm

lemma coordPartial_flat (j : ℕ) (f : Config j → ℂ) (hf : ContDiff ℝ ∞ f)
    (P : ℂ →L[ℝ] ℝ) (x : Fin (j*3) → ℝ) (k : Fin (j*3)) :
    coordPartial (fun y => P (f (configEquiv j y))) x k =
      P (derivative j f (finProdFinEquiv.symm k) (configEquiv j x)) := by
  have hd := P.hasFDerivAt.comp x
    (((hf.differentiable (by simp) (configEquiv j x)).hasFDerivAt).comp x
      (configEquiv j).hasFDerivAt)
  have he := hd.fderiv
  simp only [Function.comp_def] at he
  unfold coordPartial derivative
  rw [he]
  change P (fderiv ℝ f (configEquiv j x) (configEquiv j (Pi.single k 1))) = _
  rw [configEquiv_single]

end SFLean.Full.W.THW002
