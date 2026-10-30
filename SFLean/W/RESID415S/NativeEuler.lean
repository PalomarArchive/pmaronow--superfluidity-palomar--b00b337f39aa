module

public import SFLean.W.RESID415S.Resolvent
public import SFLean.W.RESID415S.Euler

@[expose] public section

noncomputable section
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID415S
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID415S
open SFLean.Full.Contrib.RESID220

lemma euler_base_identity {E t m : ℝ} (hE : 0 ≤ E) (ht : 0 < t) (hm : 0 < m) :
    (m / t) / (E + m / t) = (1 + t * E / m)⁻¹ := by
  have hd : 0 < E + m / t := add_pos_of_nonneg_of_pos hE (div_pos hm ht)
  have hb : 0 < 1 + t * E / m := by positivity
  field_simp
  ring

/-- A single Euler step, including its coefficient and positive-cone action. -/
theorem native_euler_step (hmax : NativeWeakMaximumStatement)
    {g : Geometry} (hg : geometryValid g) {r : ℝ} {j : ℕ} (hr : 0 < r) (hj : 0 < j)
    {W : Point → ℝ} (hW : boundedField W) {M : ℝ}
    (hM : 0 ≤ M) (hWM : ∀ x, W x ≤ M)
    {a : ℕ → ℝ} {v : ℕ → Jet g j} (hf : LabelledEigenfamily g r j W a v)
    {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ∃ T : Scalar g j →L[ℂ] Scalar g j,
      (∀ f, (∀ᵐ X ∂configLaw g j, Nonnegative (f X)) →
        ∀ᵐ X ∂configLaw g j, Nonnegative (T f X)) ∧
      (∀ f, T f ∈ closure (Submodule.span ℂ (range (fun k => (v k).1)) :
        Set (Scalar g j))) ∧
      ∀ k f, inner ℂ (v k).1 (T f) =
        (((1 + t * (a k + (1 + (j : ℝ) * M)) / (n + 1 : ℝ))⁻¹ : ℝ) : ℂ) *
          inner ℂ (v k).1 f := by
  let b : ℝ := 1 + (j : ℝ) * M
  let s : ℝ := (n + 1 : ℝ) / t
  have hs : 0 < s := div_pos (by positivity) ht
  have hE (k : ℕ) : 0 ≤ a k + b := by
    dsimp [b]
    linarith [labelled_eigenvalue_lower hW hWM hf k]
  obtain ⟨R, hR⟩ := native_weak_resolvent (r := r) hW hM hWM
    (c := b + s) (le_add_of_nonneg_right hs.le)
  let T : Scalar g j →L[ℂ] Scalar g j := (s : ℂ) • R
  refine ⟨T, ?_, ?_, ?_⟩
  · intro f hpos
    obtain ⟨u, hu, hval, heq⟩ := hR f
    have huPos := hmax g hg r j W hr hj hW M hM hWM (b + s)
      (le_add_of_nonneg_right hs.le) f u hpos hu heq
    have hRf : ∀ᵐ X ∂configLaw g j, Nonnegative (R f X) := hval ▸ huPos
    filter_upwards [hRf, Lp.coeFn_smul (s : ℂ) (R f)] with X hX hsmul
    change Nonnegative (((s : ℂ) • R f) X)
    rw [hsmul]
    exact nonnegative_mul (nonnegative_ofReal hs.le) hX
  · intro f
    obtain ⟨u, hu, hval, _⟩ := hR f
    let K := (Submodule.span ℂ (range (fun k => (v k).1))).topologicalClosure
    have huK : u.1 ∈ K := by
      change u.1 ∈ closure (Submodule.span ℂ (range (fun k => (v k).1)) :
        Set (Scalar g j))
      rw [hf.2.2.2.1]
      exact subset_closure ⟨u, hu, rfl⟩
    exact K.smul_mem (s : ℂ) (hval ▸ huK)
  · intro k f
    obtain ⟨u, hu, hval, heq⟩ := hR f
    have hd : 0 < a k + (b + s) := by linarith [hE k]
    have hdC : ((a k + (b + s) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    have hc := weak_resolvent_coefficient hf hu heq k
    rw [hval] at hc
    have hc' := congrArg (fun z : ℂ => ((a k + (b + s) : ℝ) : ℂ)⁻¹ * z) hc
    simp only [← mul_assoc, inv_mul_cancel₀ hdC, one_mul] at hc'
    change inner ℂ (v k).1 ((s : ℂ) • R f) = _
    rw [inner_smul_right, hc']
    have he : s / (a k + (b + s)) =
        (1 + t * (a k + b) / (n + 1 : ℝ))⁻¹ := by
      convert euler_base_identity (hE k) ht (show 0 < (n + 1 : ℝ) by positivity) using 1
      ring
    rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      ← div_eq_mul_inv, he]

/-- A weak elliptic maximum principle implies all positive heat pairings. -/
theorem heat_pairing_nonnegative_of_maximum (hmax : NativeWeakMaximumStatement)
    {g : Geometry} (hg : geometryValid g) {r : ℝ} {j : ℕ} (hr : 0 < r) (hj : 0 < j)
    {W : Point → ℝ} (hW : boundedField W)
    {a : ℕ → ℝ} {v : ℕ → Jet g j} (hf : LabelledEigenfamily g r j W a v)
    {t : ℝ} (ht : 0 < t) (u w : Scalar g j)
    (hu : ∀ᵐ X ∂configLaw g j, Nonnegative (u X))
    (hw : ∀ᵐ X ∂configLaw g j, Nonnegative (w X)) :
    Nonnegative (∑' k, (Real.exp (-t * a k) : ℂ) *
      inner ℂ u (v k).1 * inner ℂ (v k).1 w) := by
  obtain ⟨M, hM, hWM⟩ := hW.2
  let b : ℝ := 1 + (j : ℝ) * M
  have hE (k : ℕ) : 0 ≤ a k + b := by
    dsimp only [b]
    linarith [labelled_eigenvalue_lower hW (fun x => (hWM x).2) hf k]
  have hEuler (n : ℕ) : Nonnegative (∑' k,
      (eulerFactor (a k + b) t n : ℂ) * inner ℂ u (v k).1 * inner ℂ (v k).1 w) := by
    obtain ⟨T, hTpos, hTmem, hTcoeff⟩ :=
      native_euler_step hmax hg hr hj hW hM (fun x => (hWM x).2) hf ht n
    have hiter : ∀ m, ∀ᵐ X ∂configLaw g j,
        Nonnegative (((T : Scalar g j → Scalar g j)^[m] w) X) := by
      intro m
      induction m with
      | zero => exact hw
      | succ m ih => simpa only [Function.iterate_succ_apply'] using hTpos _ ih
    have hmem : ((T : Scalar g j → Scalar g j)^[n + 1] w) ∈
        closure (Submodule.span ℂ (range (fun k => (v k).1)) : Set (Scalar g j)) := by
      rw [Function.iterate_succ_apply']
      exact hTmem _
    have hsum := inner_hasSum_of_mem_closure (fun k => (v k).1) hf.2.2.1 u _ hmem
    have hcoeff := iterate_coefficient T (fun k => (v k).1) _ hTcoeff (n + 1)
    have heq : (∑' k, (eulerFactor (a k + b) t n : ℂ) *
        inner ℂ u (v k).1 * inner ℂ (v k).1 w) =
        inner ℂ u ((T : Scalar g j → Scalar g j)^[n + 1] w) := by
      rw [← hsum.tsum_eq]
      apply tsum_congr
      intro k
      rw [hcoeff k w]
      simp only [eulerFactor, Complex.ofReal_pow, b]
      ring
    rw [heq]
    exact nonnegative_inner hu (hiter (n + 1))
  have hlim := euler_pairing_tendsto (fun k => (v k).1) hf.2.2.1 a b t hE ht.le u w
  have hshift := nonnegative_closed.mem_of_tendsto hlim (Eventually.of_forall hEuler)
  have hscale := nonnegative_mul (nonnegative_ofReal (Real.exp_nonneg (t * b))) hshift
  convert hscale using 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  have he : Real.exp (t * b) * Real.exp (-t * (a k + b)) = Real.exp (-t * a k) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, he]

end SFLean.Full.W.RESID415S
