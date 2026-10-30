module

public import SFLean.Full.Contrib.ARM.Insertion
public import SFLean.W.THW036.Fiber
public import SFLean.W.NIX022.FourierBasics
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

namespace SFLean.Full.W.ARM22
open SFLean.Full.Thermal.Energy

def phase (k y : Point) : ℂ :=
  Complex.exp (Complex.I * ((∑ c, k c * y c : ℝ) : ℂ))

theorem continuous_phase (k : Point) : Continuous (phase k) := by
  unfold phase
  fun_prop

theorem norm_phase (k y : Point) : ‖phase k y‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem pointLaw_finite (L : OAI.HardSphere.Length) :
    IsFiniteMeasure (pointLaw (.torus L)) :=
  ⟨by rw [SFLean.Full.W.THW051.torus_pointLaw_univ]; exact ENNReal.ofReal_lt_top⟩

theorem configLaw_finite (L : OAI.HardSphere.Length) (n : ℕ) :
    IsFiniteMeasure (configLaw (.torus L) n) := by
  have := pointLaw_finite L
  unfold configLaw
  infer_instance

theorem point_project_preserving (L : OAI.HardSphere.Length) :
    MeasurePreserving (fun y : Point => fun c => (y c : AddCircle L.val))
      (pointLaw (.torus L))
      (MeasureSpace.volume : Measure (OAI.HardSphere.Torus L)) := by
  exact measurePreserving_pi _ _ (fun _ => by
    change MeasurePreserving (fun x : ℝ => (x : AddCircle L.val))
      ((MeasureSpace.volume : Measure ℝ).restrict (Ico 0 L.val)) _
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using AddCircle.measurePreserving_mk L.val 0)

theorem phase_eq_fourier (L : OAI.HardSphere.Length) (m : Fin 3 → ℤ) (y : Point) :
    phase (fun c => 2*Real.pi*(m c : ℝ)/L.val) y =
      ∏ c, fourier (m c) (y c : AddCircle L.val) := by
  simp only [fourier_coe_apply]
  rw [← Complex.exp_sum]
  unfold phase
  congr 1
  simp only [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  push_cast
  ring

theorem lattice_phase_pair (L : OAI.HardSphere.Length) (m n : Fin 3 → ℤ) :
    (∫ y, phase (fun c => 2*Real.pi*(n c : ℝ)/L.val) y *
      conj (phase (fun c => 2*Real.pi*(m c : ℝ)/L.val) y) ∂pointLaw (.torus L)) =
      if m = n then (L.val^3 : ℂ) else 0 := by
  classical
  let F : OAI.HardSphere.Torus L → ℂ := fun y =>
    (∏ c, fourier (n c) (y c)) * conj (∏ c, fourier (m c) (y c))
  have hF : Continuous F := by
    unfold F
    fun_prop
  have hp := point_project_preserving L
  have he := integral_map (μ := pointLaw (.torus L))
    hp.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hp.map_eq] at he
  simp only [phase_eq_fourier]
  rw [← he]
  change (∫ y : OAI.HardSphere.Torus L,
    (∏ c, fourier (n c) (y c)) * conj (∏ c, fourier (m c) (y c))
      ∂(MeasureSpace.volume : Measure (OAI.HardSphere.Torus L))) = _
  simp only [map_prod, ← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_volume_eq_prod (fun c (z : AddCircle L.val) =>
    fourier (n c) z * conj (fourier (m c) z))]
  simp_rw [SFLean.Full.W.NIX022.circle_fourier_inner]
  by_cases h : m = n
  · subst n
    simp
  · rw [ite_eq_right h]
    obtain ⟨c, hc⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])

theorem phase_pair (L : OAI.HardSphere.Length) (k l : Point)
    (hk : ∃ m : Fin 3 → ℤ, ∀ c, k c = 2*Real.pi*(m c : ℝ)/L.val)
    (hl : ∃ m : Fin 3 → ℤ, ∀ c, l c = 2*Real.pi*(m c : ℝ)/L.val) :
    (∫ y, phase l y * conj (phase k y) ∂pointLaw (.torus L)) =
      if k = l then (L.val^3 : ℂ) else 0 := by
  obtain ⟨m, hm⟩ := hk
  obtain ⟨n, hn⟩ := hl
  have hinj : (fun m : Fin 3 → ℤ => fun c => 2*Real.pi*(m c : ℝ)/L.val).Injective := by
    intro a b hab
    funext c
    have hc := congrFun hab c
    change 2*Real.pi*(a c : ℝ)/L.val = 2*Real.pi*(b c : ℝ)/L.val at hc
    have hc' := (div_left_inj' L.property.ne').mp hc
    exact_mod_cast mul_left_cancel₀ (mul_ne_zero (by norm_num) Real.pi_pos.ne') hc'
  have hk' : k = fun c => 2*Real.pi*(m c : ℝ)/L.val := funext hm
  have hl' : l = fun c => 2*Real.pi*(n c : ℝ)/L.val := funext hn
  rw [hk', hl', lattice_phase_pair]
  simp only [hinj.eq_iff]

theorem phase_memLp (L : OAI.HardSphere.Length) (k : Point) :
    MemLp (phase k) 2 (pointLaw (.torus L)) := by
  have := pointLaw_finite L
  exact MemLp.of_bound (continuous_phase k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun y => (norm_phase k y).le)

def phaseL2 (L : OAI.HardSphere.Length) (k : Point) :
    Lp ℂ 2 (pointLaw (.torus L)) := (phase_memLp L k).toLp (phase k)

theorem phaseL2_pair (L : OAI.HardSphere.Length) (k l : Point)
    (hk : ∃ m : Fin 3 → ℤ, ∀ c, k c = 2*Real.pi*(m c : ℝ)/L.val)
    (hl : ∃ m : Fin 3 → ℤ, ∀ c, l c = 2*Real.pi*(m c : ℝ)/L.val) :
    inner ℂ (phaseL2 L k) (phaseL2 L l) = if k = l then (L.val^3 : ℂ) else 0 := by
  rw [L2.inner_def]
  calc
    _ = ∫ y, phase l y * conj (phase k y) ∂pointLaw (.torus L) := by
      apply integral_congr_ae
      filter_upwards [(phase_memLp L k).coeFn_toLp, (phase_memLp L l).coeFn_toLp]
        with y hk hl
      simp [phaseL2, hk, hl, inner]
    _ = _ := phase_pair L k l hk hl

theorem integral_norm_sq {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (u : Lp ℂ 2 μ) : (∫ x, ‖u x‖^2 ∂μ) = ‖u‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

theorem phase_synthesis_norm_sq (L : OAI.HardSphere.Length) (s : Finset Point)
    (hs : ∀ k ∈ s, ∃ m : Fin 3 → ℤ, ∀ c, k c = 2*Real.pi*(m c : ℝ)/L.val)
    (z : Point → ℂ) :
    ‖∑ k ∈ s, z k • phaseL2 L k‖^2 = L.val^3 * ∑ k ∈ s, ‖z k‖^2 := by
  classical
  calc
    _ = (∑ k ∈ s, ∑ l ∈ s,
        conj (z k) * z l * inner ℂ (phaseL2 L k) (phaseL2 L l)).re := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      apply congrArg Complex.re
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro k hk
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro l hl
      rw [inner_smul_left, inner_smul_right]
      ring
    _ = (∑ k ∈ s, conj (z k) * z k * (L.val^3 : ℂ)).re := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_eq_single k]
      · rw [phaseL2_pair L k k (hs k hk) (hs k hk), ite_eq_left rfl]
      · intro l hl hlk
        rw [phaseL2_pair L k l (hs k hk) (hs l hl), ite_eq_right (Ne.symm hlk)]
        simp
      · exact fun h => (h hk).elim
    _ = _ := by
      simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        ← Complex.ofReal_sum, Complex.ofReal_re]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring

theorem phase_synthesis_integral (L : OAI.HardSphere.Length) (s : Finset Point)
    (hs : ∀ k ∈ s, ∃ m : Fin 3 → ℤ, ∀ c, k c = 2*Real.pi*(m c : ℝ)/L.val)
    (z : Point → ℂ) :
    (∫ y, ‖∑ k ∈ s, z k * phase k y‖^2 ∂pointLaw (.torus L)) =
      L.val^3 * ∑ k ∈ s, ‖z k‖^2 := by
  classical
  rw [← phase_synthesis_norm_sq L s hs z, ← integral_norm_sq]
  apply integral_congr_ae
  have hsum := Lp.coeFn_finsetSum s (fun k => z k • phaseL2 L k)
  have hterms : ∀ᵐ y ∂pointLaw (.torus L), ∀ k ∈ s,
      (z k • phaseL2 L k) y = z k * phase k y := by
    apply (Filter.eventually_all_finset s).mpr
    intro k hk
    filter_upwards [Lp.coeFn_smul (z k) (phaseL2 L k), (phase_memLp L k).coeFn_toLp]
      with y h1 h2
    simp only [Pi.smul_apply, smul_eq_mul, phaseL2, h2] at h1 ⊢
    exact h1
  filter_upwards [hsum, hterms] with y h1 h2
  rw [h1]
  simp only [Finset.sum_apply]
  congr 2
  exact Finset.sum_congr rfl fun k hk => (h2 k hk).symm

end SFLean.Full.W.ARM22
