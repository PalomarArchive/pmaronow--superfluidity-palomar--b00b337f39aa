module

public import SFLean.W.ARM1801.Cancellation
public import SFLean.W.THW003.Smooth
public import SFLean.W.NIX039.Regularity
public import SFLean.W.NIX033.CutoffMetric
public import SFLean.W.NIX034.WeakCalculus

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace SFLean.Full.W.ARM1801

open SFLean.Full.Thermal.Energy

theorem bounded_mul_lipschitz {α : Type*} [PseudoMetricSpace α]
    {f g : α → ℂ} {K C A B : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith C g)
    (hA : ∀ x, ‖f x‖ ≤ A) (hB : ∀ x, ‖g x‖ ≤ B) :
    LipschitzWith (A*C+B*K) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  rw [dist_eq_norm]
  calc
    _ = ‖f X * (g X - g Y) + (f X - f Y) * g Y‖ := by congr 1; ring
    _ ≤ ‖f X‖ * ‖g X - g Y‖ + ‖f X - f Y‖ * ‖g Y‖ := by
      simpa only [norm_mul] using norm_add_le (f X * (g X - g Y)) ((f X - f Y) * g Y)
    _ ≤ (A : ℝ) * ((C : ℝ) * dist X Y) + ((K : ℝ) * dist X Y) * (B : ℝ) := by
      gcongr
      · exact hA X
      · simpa only [dist_eq_norm] using hg.dist_le_mul X Y
      · simpa only [dist_eq_norm] using hf.dist_le_mul X Y
      · exact hB Y
    _ = _ := by push_cast; ring

theorem periodic_smooth_lipschitz {n : ℕ} {L : OAI.HardSphere.Length}
    (f : Config n → ℂ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hp : periodic (.torus L) n f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  let F : OAI.HardSphere.Configuration n L → ℂ := fun Z =>
    f (OAI.HardSphere.representative n L Z)
  have he : (fun Y => F (OAI.HardSphere.project n L Y)) = f :=
    funext (SFLean.Full.W.THW003.periodic_descent hp)
  have hF : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞)
      (fun Y => F (OAI.HardSphere.project n L Y)) := he ▸ hf
  obtain ⟨K, hK⟩ := SFLean.Full.W.NIX039.smooth_lift_lipschitz hF
  exact ⟨K, he ▸ hK⟩

theorem insertion_cutoff_lipschitz {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ≥0, LipschitzWith K (insertionCutoff r) := by
  have hden : 0 < 9*r/10 := by positivity
  let K : ℝ≥0 := ⟨(9*r/10)⁻¹, inv_nonneg.mpr hden.le⟩
  have hh : LipschitzWith K (fun d : ℝ => (d - 11*r/10)/(9*r/10)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((x-11*r/10)/(9*r/10)) ((y-11*r/10)/(9*r/10)) ≤
      (9*r/10)⁻¹ * dist x y
    rw [Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hden,
      div_eq_inv_mul, Real.dist_eq]
  exact ⟨K, (hh.const_min 1).const_max 0⟩

theorem insertion_distance_lipschitz (j : ℕ) (L : OAI.HardSphere.Length) (i : Fin j) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun Y : Config (j+1) => distance (.torus L) (Y 0) (Y i.succ)) := by
  let E : ℝ≥0 := (Fintype.card (Fin 3) : ℝ≥0) ^ (1 / (2 : ℝ≥0∞)).toReal
  have he (k : Fin (j+1)) : LipschitzWith E
      (fun Y : Config (j+1) => WithLp.toLp 2 ((OAI.HardSphere.project (j+1) L Y) k)) := by
    have hk := (LipschitzWith.eval k).comp
      (SFLean.Full.W.NIX039.project_lipschitz (j+1) L)
    convert! (PiLp.lipschitzWith_toLp 2 (fun _ : Fin 3 => AddCircle L.val)).comp hk using 1
    simp only [mul_one, E]
  have hd := LipschitzWith.dist.comp ((he 0).prodMk (he i.succ))
  refine ⟨2 * max E E, ?_⟩
  convert! hd using 1
  ext Y
  exact SFLean.Full.W.NIX033.torusDistance_as_dist L _ _

theorem minimum_cutoff_lipschitz {r : ℝ} (hr : 0 < r) (L : OAI.HardSphere.Length) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) =>
      SFLean.Full.W.THW036.minimumCutoff (.torus L) r (Fin.tail Y) (Y 0)) := by
  let f : Option (Fin j) → Config (j+1) → ℝ
    | none => fun _ => 1
    | some i => fun Y => insertionCutoff r (distance (.torus L) (Y 0) (Y i.succ))
  have hf : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i) := by
    intro i
    cases i with
    | none => exact ⟨0, LipschitzWith.const 1⟩
    | some i =>
      obtain ⟨C, hC⟩ := insertion_cutoff_lipschitz hr
      obtain ⟨D, hD⟩ := insertion_distance_lipschitz j L i
      exact ⟨C*D, hC.comp hD⟩
  choose K hK using hf
  have hh := SFLean.Full.W.NIX034.finite_minimum_lipschitz f K hK
  have he (Y : Config (j+1)) :
      range (fun i => f i Y) = insert 1
        (range (fun i : Fin j => insertionCutoff r (distance (.torus L) (Y 0) (Fin.tail Y i)))) := by
    ext z
    simp [f, Option.exists, eq_comm, Fin.tail]
  refine ⟨∑ i, K i, ?_⟩
  convert! hh using 1
  simp only [he]
  rfl

theorem orbital_head_lipschitz (L : OAI.HardSphere.Length) (w : Orbital)
    (hw : orbitalValid (.torus L) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) => (w.value (Y 0) : ℂ)) := by
  apply periodic_smooth_lipschitz
  · apply Complex.ofRealCLM.contDiff.comp
    apply hw.1.comp
    fun_prop
  · intro z X
    exact congrArg Complex.ofReal (hw.2.1 (z 0) (X 0))

theorem orbital_value_norm_bound {L : OAI.HardSphere.Length} {w : Orbital}
    (hw : orbitalValid (.torus L) w) (y : Point) :
    ‖(w.value y : ℂ)‖ ≤ Real.sqrt w.bound := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  nlinarith [Real.sq_sqrt hw.2.2.2.2.1, Real.sqrt_nonneg w.bound,
    hw.2.2.2.2.2.1 y, sq_abs (w.value y)]

theorem raw_multiplier_lipschitz {r : ℝ} (hr : 0 < r) (L : OAI.HardSphere.Length)
    (w : Orbital) (hw : orbitalValid (.torus L) w) (j : ℕ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun Y : Config (j+1) =>
      (rawOrbital (.torus L) r w (Fin.tail Y) (Y 0) : ℂ)) := by
  obtain ⟨A, hA⟩ := orbital_head_lipschitz L w hw j
  obtain ⟨B, hB⟩ := minimum_cutoff_lipschitz hr L j
  have hc := (Complex.isometry_ofReal.lipschitzWith_iff _).mpr hB
  let M : ℝ≥0 := ⟨Real.sqrt w.bound, Real.sqrt_nonneg _⟩
  have hh := bounded_mul_lipschitz (A := M) (B := 1) hA hc
    (fun Y => orbital_value_norm_bound hw (Y 0)) (fun Y => by
      simp only [Function.comp_def, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (SFLean.Full.W.THW036.minimumCutoff_nonneg _ _ _ _)]
      exact SFLean.Full.W.THW036.minimumCutoff_le_one _ _ _ _)
  refine ⟨M*B+1*A, ?_⟩
  convert! hh using 1
  simp only [rawOrbital, SFLean.Full.W.THW036.minimumCutoff, Complex.ofReal_mul,
    Function.comp_def]

end SFLean.Full.W.ARM1801
