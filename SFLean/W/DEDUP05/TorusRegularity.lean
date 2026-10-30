module

public import SFLean.W.THW036.Fiber
public import SFLean.W.NIX039.Calculus
public import SFLean.W.NIX034.WeakCalculus
public import SFLean.W.NIX033.CutoffMetric
public import SFLean.W.THW003.Smooth

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.DEDUP05
open SFLean.Full.Thermal.Energy

def quotientValue (L : OAI.HardSphere.Length) (w : Orbital)
    (x : OAI.HardSphere.Torus L) : ℝ :=
  w.value (OAI.HardSphere.representative 1 L (fun _ => x) 0)

theorem quotientValue_project (L : OAI.HardSphere.Length) (w : Orbital)
    (hw : orbitalValid (.torus L) w) (x : Point) :
    quotientValue L w (fun c => (x c : AddCircle L.val)) = w.value x := by
  have hp : periodic (.torus L) 1 (fun X => (w.value (X 0) : ℂ)) := by
    intro z X
    exact congrArg Complex.ofReal (hw.2.1 (z 0) (X 0))
  exact Complex.ofReal_injective (THW003.periodic_descent hp (fun _ => x))

theorem orbital_lipschitz (L : OAI.HardSphere.Length) (w : Orbital)
    (hw : orbitalValid (.torus L) w) : ∃ K : ℝ≥0, LipschitzWith K w.value := by
  let f : OAI.HardSphere.Configuration 1 L → ℂ := fun Z => (quotientValue L w (Z 0) : ℂ)
  have he : (fun X : Config 1 => f (OAI.HardSphere.project 1 L X)) =
      (fun X => (w.value (X 0) : ℂ)) := funext fun X =>
    congrArg Complex.ofReal (quotientValue_project L w hw (X 0))
  have hs : ContDiff ℝ ∞ (fun X : Config 1 => f (OAI.HardSphere.project 1 L X)) := by
    rw [he]
    exact Complex.ofRealCLM.contDiff.comp (hw.1.comp (contDiff_apply ℝ Point 0))
  obtain ⟨K, hK⟩ := NIX039.smooth_lift_lipschitz hs
  change LipschitzWith K (fun X : Config 1 => f (OAI.HardSphere.project 1 L X)) at hK
  rw [he] at hK
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  simpa only [Complex.isometry_ofReal.dist_eq, dist_pi_const] using
    hK.dist_le_mul (fun _ => x) (fun _ => y)

theorem cutoff_lipschitz (r : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (insertionCutoff r) := by
  let T : ℝ →L[ℝ] ℝ := (9*r/10)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have ht : LipschitzWith 1 (fun d : ℝ => d - 11*r/10) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [dist_sub_right, NNReal.coe_one, one_mul, le_refl]
  have h : LipschitzWith ‖T‖₊ (fun d : ℝ => (d - 11*r/10) / (9*r/10)) := by
    simpa only [Function.comp_def, T, FunLike.coe_smul, mul_one,
      ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul] using
      T.lipschitzWith.comp ht
  exact ⟨‖T‖₊, (h.const_min 1).const_max 0⟩

theorem distance_lipschitz (L : OAI.HardSphere.Length) (n : ℕ) (i : Fin n) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (n+1) =>
      distance (.torus L) (Y 0) (Y i.succ)) := by
  have hq : LipschitzWith 1 (fun x : ℝ => (x : AddCircle L.val)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← AddCircle.coe_sub, dist_eq_norm]
    simpa only [NNReal.coe_one, one_mul] using
      (QuotientAddGroup.norm_mk_le_norm (m := x-y) (S := AddSubgroup.zmultiples L.val))
  have hp (j : Fin (n+1)) : LipschitzWith 1
      (fun Y : Config (n+1) => fun c => (Y j c : AddCircle L.val)) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    simp only [NNReal.coe_one, one_mul]
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro c
    exact (hq.dist_le_mul _ _).trans (by
      simpa only [NNReal.coe_one, one_mul] using
        (dist_le_pi_dist (X j) (Y j) c).trans (dist_le_pi_dist X Y j))
  let E : ℝ≥0 := (Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have he (j) : LipschitzWith E (fun Y : Config (n+1) =>
      WithLp.toLp 2 (fun c => (Y j c : AddCircle L.val))) := by
    simpa only [mul_one, E, Function.comp_def] using
      (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 3 => AddCircle L.val)).comp (hp j)
  refine ⟨2 * max E E, ?_⟩
  convert LipschitzWith.dist.comp ((he 0).prodMk (he i.succ)) using 1
  ext Y
  exact NIX033.torusDistance_as_dist L _ _

theorem bounded_mul_lipschitz {α : Type*} [PseudoMetricSpace α]
    {f g : α → ℝ} {K C : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith C g)
    (A B : ℝ≥0) (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |g x| ≤ B) :
    LipschitzWith (K*B+A*C) (fun x => f x*g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  calc
    dist (f x*g x) (f y*g y) = |(f x-f y)*g x+f y*(g x-g y)| := by
      rw [Real.dist_eq]
      congr 1
      ring
    _ ≤ |f x-f y| * |g x|+|f y| * |g x-g y| := by
      simpa only [abs_mul] using abs_add_le ((f x-f y)*g x) (f y*(g x-g y))
    _ ≤ ((K : ℝ)*dist x y)*B+A*((C : ℝ)*dist x y) :=
      add_le_add (mul_le_mul (hf.dist_le_mul x y) (hb x) (abs_nonneg _) (by positivity))
        (mul_le_mul (ha y) (hg.dist_le_mul x y) (abs_nonneg _) A.coe_nonneg)
    _ = ((K*B+A*C : ℝ≥0) : ℝ)*dist x y := by push_cast; ring

theorem orbital_abs_bound (g : Geometry) (w : Orbital) (hw : orbitalValid g w) (y : Point) :
    |w.value y| ≤ w.bound+1 := by
  have hb := hw.2.2.2.2.1
  have h := hw.2.2.2.2.2.1 y
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (w.value y-1), sq_nonneg (w.value y+1)]

theorem raw_lipschitz (L : OAI.HardSphere.Length) (r : ℝ) (w : Orbital)
    (hw : orbitalValid (.torus L) w) (n : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun Y : Config (n+1) => rawOrbital (.torus L) r w (Fin.tail Y) (Y 0)) := by
  obtain ⟨Kw, hKw⟩ := orbital_lipschitz L w hw
  obtain ⟨Kh, hKh⟩ := cutoff_lipschitz r
  choose Kd hKd using distance_lipschitz L n
  let f : Option (Fin n) → Config (n+1) → ℝ := fun i Y =>
    i.elim 1 (fun k => insertionCutoff r (distance (.torus L) (Y 0) (Y k.succ)))
  let K : Option (Fin n) → ℝ≥0 := fun i => i.elim 0 (fun k => Kh*Kd k)
  have hf (i) : LipschitzWith (K i) (f i) := by
    cases i with
    | none => exact LipschitzWith.const _
    | some i => exact hKh.comp (hKd i)
  have hmin := NIX034.finite_minimum_lipschitz f K hf
  have hset (Y : Config (n+1)) : Set.range (fun i => f i Y) =
      insert 1 (Set.range (fun i : Fin n =>
        insertionCutoff r (distance (.torus L) (Y 0) (Y i.succ)))) := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      cases i <;> simp [f]
    · rintro (rfl | ⟨i,rfl⟩)
      · exact ⟨none,rfl⟩
      · exact ⟨some i,rfl⟩
  simp_rw [hset] at hmin
  let A : ℝ≥0 := ⟨w.bound+1, by linarith [hw.2.2.2.2.1]⟩
  have hhead : LipschitzWith Kw (fun Y : Config (n+1) => w.value (Y 0)) := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    exact (hKw.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist X Y 0) Kw.coe_nonneg)
  refine ⟨Kw*1+A*(∑ i,K i), ?_⟩
  apply bounded_mul_lipschitz hhead hmin A 1
  · intro Y
    exact orbital_abs_bound _ _ hw _
  · intro Y
    change |THW036.minimumCutoff (.torus L) r (Fin.tail Y) (Y 0)| ≤ 1
    rw [abs_of_nonneg (THW036.minimumCutoff_nonneg (.torus L) r (Fin.tail Y) (Y 0))]
    exact THW036.minimumCutoff_le_one _ _ _ _

end SFLean.Full.W.DEDUP05
