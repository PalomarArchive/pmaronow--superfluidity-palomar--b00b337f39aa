module

public import SFLean.W.F2TA001.Bridge
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.InnerProductSpace.Dual

@[expose] public section

noncomputable section
open Classical MeasureTheory Set
open scoped BigOperators NNReal Topology

namespace SFLean.Full.W.F2TA001
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial

def flattenConfig (j : ℕ) : Config j ≃L[ℝ] EuclideanSpace ℝ (Direction j) :=
  { toLinearEquiv :=
      { toFun := fun X => WithLp.toLp 2 (fun p => X p.1 p.2)
        invFun := fun X i c => X (i,c)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

lemma flattenConfig_apply (j : ℕ) (X : Config j) (p : Direction j) :
    flattenConfig j X p = X p.1 p.2 := rfl

lemma flattenConfig_single (j : ℕ) (p : Direction j) :
    flattenConfig j (Pi.single p.1 (Pi.single p.2 1)) =
      EuclideanSpace.basisFun (Direction j) ℝ p := by
  ext q
  by_cases h₁ : q.1 = p.1 <;> by_cases h₂ : q.2 = p.2 <;>
    simp [flattenConfig_apply, EuclideanSpace.basisFun_apply, Prod.ext_iff, h₁, h₂]

lemma flattenConfig_symm_single (j : ℕ) (p : Direction j) :
    (flattenConfig j).symm (EuclideanSpace.basisFun (Direction j) ℝ p) =
      Pi.single p.1 (Pi.single p.2 1) := by
  apply (flattenConfig j).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, flattenConfig_single]

lemma closeRoot_euclidean_motion {j : ℕ} [Nontrivial (Fin j)] (g : Geometry)
    (A : Finset Site) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (X Y : Config j) :
    |closeRoot g A s Y - closeRoot g A s X| ≤
      (32/s) * dist (flattenConfig j X) (flattenConfig j Y) := by
  have hsum : (∑ i, distance g (X i) (Y i)^2) ≤
      dist (flattenConfig j X) (flattenConfig j Y)^2 := by
    calc
      _ ≤ ∑ i, dist (WithLp.toLp 2 (X i) : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 (Y i))^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply pow_le_pow_left₀
        · cases g <;> exact Real.sqrt_nonneg _
        · exact distance_le_euclidean g _ _
      _ = _ := by
        simp only [dist_eq_norm, EuclideanSpace.real_norm_sq_eq]
        rw [Fintype.sum_prod_type]
        rfl
  exact (closeRoot_motion g A hs hs1 X Y).trans
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_iff).2 ⟨dist_nonneg, hsum⟩) (by positivity))

lemma closeRoot_euclidean_lipschitz {j : ℕ} [Nontrivial (Fin j)] (g : Geometry)
    (A : Finset Site) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    LipschitzWith ⟨32/s, by positivity⟩
      (fun Z => closeRoot g A s ((flattenConfig j).symm Z)) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  change dist (closeRoot g A s ((flattenConfig j).symm X))
    (closeRoot g A s ((flattenConfig j).symm Y)) ≤ (32/s) * dist X Y
  simpa only [Real.dist_eq, ContinuousLinearEquiv.apply_symm_apply, abs_sub_comm, dist_comm]
    using closeRoot_euclidean_motion g A hs hs1 ((flattenConfig j).symm X) ((flattenConfig j).symm Y)

lemma configLaw_full_eq_volume (j : ℕ) :
    configLaw (.container ∅) j = (MeasureTheory.volume : Measure (Config j)) := by
  have hr : realLaw = (MeasureTheory.volume : Measure ℝ) :=
    (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
  change Measure.pi (fun _ : Fin j => Measure.pi (fun _ : Fin 3 => realLaw)) = _
  rw [hr]
  rfl

lemma configLaw_le_full (g : Geometry) (j : ℕ) :
    configLaw g j ≤ configLaw (.container ∅) j := by
  cases g with
  | container U => exact le_rfl
  | torus L =>
    letI : SigmaFinite realLaw := by
      have hr : realLaw = (MeasureTheory.volume : Measure ℝ) :=
        (stdOrthonormalBasis ℝ ℝ).addHaar_eq_volume
      rw [hr]
      infer_instance
    have he : configLaw (.torus L) j = (configLaw (.container ∅) j).restrict
        (Set.univ.pi fun _ : Fin j => Set.univ.pi fun _ : Fin 3 => Ico 0 L.val) := by
      symm
      change (Measure.pi (fun _ : Fin j => Measure.pi (fun _ : Fin 3 => realLaw))).restrict _ = _
      rw [Measure.restrict_pi_pi]
      simp only [Measure.restrict_pi_pi]
      rfl
    rw [he]
    exact Measure.restrict_le_self

lemma lipschitz_ae_differentiable {j : ℕ} {R : Config j → ℝ} {K : NNReal}
    (hR : LipschitzWith K R) (g : Geometry) :
    ∀ᵐ X ∂configLaw g j, DifferentiableAt ℝ R X := by
  have h : ∀ᵐ X ∂configLaw (.container ∅) j, DifferentiableAt ℝ R X := by
    rw [configLaw_full_eq_volume]
    exact hR.ae_differentiableAt
  exact ae_mono (configLaw_le_full g j) h

lemma gradientSq_eq_dual {j : ℕ} {R : Config j → ℝ} (X : Config j)
    (hd : DifferentiableAt ℝ R X) :
    gradientSq R X =
      ‖fderiv ℝ (R ∘ (flattenConfig j).symm) (flattenConfig j X)‖^2 := by
  rw [(EuclideanSpace.basisFun (Direction j) ℝ).norm_dual]
  unfold gradientSq
  apply Finset.sum_congr rfl
  intro p _
  have hd' : DifferentiableAt ℝ R ((flattenConfig j).symm (flattenConfig j X)) := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hd
  rw [fderiv_comp _ hd' (flattenConfig j).symm.differentiableAt]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv,
    ContinuousLinearEquiv.coe_coe, flattenConfig_symm_single,
    ContinuousLinearEquiv.symm_apply_apply, Real.norm_eq_abs, sq_abs]

lemma squared_gradient_bound {j : ℕ} {R : Config j → ℝ} {K : NNReal}
    (hR : LipschitzWith K (R ∘ (flattenConfig j).symm)) (X : Config j)
    (hd : DifferentiableAt ℝ R X) :
    gradientSq (fun Y => R Y ^ 2) X ≤ 4 * (K : ℝ)^2 * R X ^ 2 := by
  have hder : fderiv ℝ (fun Y => R Y ^ 2) X = (2 * R X) • fderiv ℝ R X := by
    simpa [two_smul, two_mul] using (hd.hasFDerivAt.pow 2).fderiv
  have hg : gradientSq R X ≤ (K : ℝ)^2 := by
    rw [gradientSq_eq_dual X hd]
    exact (sq_le_sq₀ (norm_nonneg _) K.coe_nonneg).mpr (norm_fderiv_le_of_lipschitz ℝ hR)
  calc
    _ = (2 * R X)^2 * gradientSq R X := by
      unfold gradientSq
      simp only [hder, ContinuousLinearMap.smul_apply, norm_smul, mul_pow,
        Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    _ ≤ (2 * R X)^2 * (K : ℝ)^2 := mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = _ := by ring

lemma bounded_square_lipschitz {α : Type*} [PseudoMetricSpace α] {R : α → ℝ}
    {K M : NNReal} (hR : LipschitzWith K R) (hM : ∀ X, |R X| ≤ M) :
    LipschitzWith ((M + M) * K) (fun X => R X ^ 2) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  change |R X ^ 2 - R Y ^ 2| ≤ (((M : ℝ) + M) * K) * dist X Y
  have hd := hR.dist_le_mul X Y
  rw [Real.dist_eq] at hd
  have hb : |R X + R Y| ≤ (M : ℝ) + M :=
    (abs_add_le _ _).trans (add_le_add (hM X) (hM Y))
  calc
    _ = |R X - R Y| * |R X + R Y| := by rw [← abs_mul]; congr 1; ring
    _ ≤ ((K : ℝ) * dist X Y) * ((M : ℝ) + M) :=
      mul_le_mul hd hb (abs_nonneg _) (by positivity)
    _ = _ := by ring

lemma close_certificate {j : ℕ} [Nontrivial (Fin j)] (g : Geometry)
    (A : Finset Site) (hA : A.Nonempty) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    multiplierValid g j (closeEnlargement g A s) ∧
      (∀ᵐ X ∂configLaw g j, DifferentiableAt ℝ (closeEnlargement g A s) X ∧
        gradientSq (closeEnlargement g A s) X ≤ (4096/s^2) * closeEnlargement g A s X) := by
  let R : Config j → ℝ := closeRoot g A s
  let K : NNReal := ⟨32/s, by positivity⟩
  have hE : LipschitzWith K (R ∘ (flattenConfig j).symm) :=
    closeRoot_euclidean_lipschitz g A hs hs1
  have hR : LipschitzWith (K * ‖(flattenConfig j).toContinuousLinearMap‖₊) R := by
    convert hE.comp (flattenConfig j).toContinuousLinearMap.lipschitz using 1
    funext X
    simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]
  have hM : ∀ X, |R X| ≤ ((j : NNReal) + 1) := by
    intro X
    change |closeRoot g A s X| ≤ (j : ℝ) + 1
    rw [abs_of_nonneg (closeRoot_nonneg g A s X)]
    have hh := closeRoot_sq_le g A s X
    nlinarith only [hh, sq_nonneg (closeRoot g A s X - 1/2)]
  have hEq : (fun X => R X ^ 2) = closeEnlargement g A s :=
    funext (fun X => closeRoot_sq g A hA hs X)
  have hm : multiplierValid g j (fun X => R X ^ 2) := by
    refine ⟨?_, ?_, ⟨_, bounded_square_lipschitz (M := (j : NNReal) + 1) hR hM⟩, ⟨j, ?_⟩⟩
    · cases g with
      | container U => trivial
      | torus L =>
        intro z X
        have he := closeRoot_periodic (.torus L) A s z X
        have hr := Complex.ofReal_injective he
        change (((closeRoot (.torus L) A s (fun i c => X i c + L.val * (z i c : ℝ)))^2 : ℝ) : ℂ) = _
        rw [hr]
    · intro π X
      exact congrArg (fun r : ℝ => r^2) (closeRoot_symmetric g A s π X)
    · intro X
      rw [abs_of_nonneg (sq_nonneg _)]
      exact closeRoot_sq_le g A s X
  refine ⟨hEq ▸ hm, ?_⟩
  rw [← hEq]
  filter_upwards [lipschitz_ae_differentiable hR g] with X hd
  refine ⟨hd.pow 2, ?_⟩
  have hg := squared_gradient_bound hE X hd
  change gradientSq (fun Y => R Y ^ 2) X ≤ 4 * (32/s)^2 * R X ^ 2 at hg
  convert hg using 1 <;> ring

lemma zero_certificate (g : Geometry) (j : ℕ) (k : ℝ) :
    multiplierValid g j (fun _ : Config j => 0) ∧
      (∀ᵐ X ∂configLaw g j, DifferentiableAt ℝ (fun _ : Config j => (0 : ℝ)) X ∧
        gradientSq (fun _ : Config j => 0) X ≤ k * 0) := by
  constructor
  · refine ⟨?_, ?_, ⟨0, LipschitzWith.const 0⟩, ⟨0, fun _ => by simp⟩⟩
    · cases g <;> simp [periodicReal, periodic]
    · intro π X
      rfl
  · filter_upwards [] with X
    exact ⟨differentiableAt_const 0, by simp [gradientSq]⟩

lemma nearestFactor_subsingleton {j : ℕ} [Subsingleton (Fin j)]
    (g : Geometry) (s : ℝ) (X : Config j) (i : Fin j) : nearestFactor g s X i = 0 := by
  letI : IsEmpty {k : Fin j // k ≠ i} := ⟨fun k => k.property (Subsingleton.elim _ _)⟩
  simp [nearestFactor, Set.range_eq_empty]

lemma closeEnlargement_subsingleton {j : ℕ} [Subsingleton (Fin j)]
    (g : Geometry) (A : Finset Site) (s : ℝ) :
    closeEnlargement (j := j) g A s = (fun _ => 0) := by
  funext X
  simp [closeEnlargement, nearestFactor_subsingleton]

theorem CloseGradientStatementV2_holds : SFLean.Full.Fix2.THM1.CloseGradientStatementV2 := by
  refine ⟨4096, by norm_num, ?_⟩
  intro p b _hp hs hs1 A _hA
  rcases subsingleton_or_nontrivial (Fin p.N) with hN | hN
  · letI := hN
    rw [closeEnlargement_subsingleton]
    exact zero_certificate p.geometry p.N (4096 / (scale p b)^2)
  · letI := hN
    rcases A.eq_empty_or_nonempty with rfl | hA
    · have hz : closeEnlargement (j := p.N) p.geometry ∅ (scale p b) = (fun _ => 0) := by
        funext X
        simp [closeEnlargement]
      rw [hz]
      exact zero_certificate p.geometry p.N (4096 / (scale p b)^2)
    · exact close_certificate p.geometry A hA hs (by linarith only [hs1])

end SFLean.Full.W.F2TA001
