module

public import SFLean.W.RESID415S.Cone
public import SFLean.W.RESID220.Spectral
public import SFLean.Full.Operators.Fix.Reuse.OPW062.Solve

@[expose] public section

noncomputable section
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace SFLean.Full.W.RESID415S
open SFLean.Full.Thermal.Energy SFLean.Full.Contrib.RESID415S
open SFLean.Full.Contrib.RESID220
open SFLean.Full.W.THW007

/-- The ambient weak resolvent exists at every sufficiently large shift. -/
theorem native_weak_resolvent {g : Geometry} {r : ℝ} {j : ℕ}
    {W : Point → ℝ} (hW : boundedField W) {M c : ℝ}
    (hM : 0 ≤ M) (hWM : ∀ x, W x ≤ M) (hc : 1 + (j : ℝ) * M ≤ c) :
    ∃ R : Scalar g j →L[ℂ] Scalar g j, ∀ f : Scalar g j,
      ∃ u ∈ formDomain g r j univ false, u.1 = R f ∧
        ∀ z ∈ formDomain g r j univ false,
          formPair W z u + (c : ℂ) * inner ℂ z.1 u.1 = inner ℂ z.1 f := by
  let Q := RESID220.labelledHilbertForm g r j
  let q := fun u => fieldEnergy W (jetEquiv g j u)
  let b := fun u v => formPair W (jetEquiv g j u) (jetEquiv g j v)
  have hq := RESID220.labelled_closed_field (g := g) (r := r) (j := j) hW
  have hb := DEDUP12.fieldPairLaws (RESID220.labelledForm g r j) hW
  let : CompleteSpace Q := hq.1.completeSpace_coe
  let B := SFLean.Full.Operators.Fix.Reuse.OPW062.shiftedPair Q q b hb c
  have hc1 : 1 ≤ c := by nlinarith [mul_nonneg (Nat.cast_nonneg j) hM]
  have hbds (u : Q) : ‖u‖ ^ 2 ≤ (B u u).re ∧
      (B u u).re ≤ c * ‖u‖ ^ 2 := by
    dsimp only [B]
    rw [SFLean.Full.Operators.Fix.Reuse.OPW062.shiftedPair_diagonal]
    change ‖(u : HilbertJet g j)‖ ^ 2 ≤
      fieldEnergy W (jetEquiv g j u) + c * ‖(jetEquiv g j u).1‖ ^ 2 ∧
      fieldEnergy W (jetEquiv g j u) + c * ‖(jetEquiv g j u).1‖ ^ 2 ≤
        c * ‖(u : HilbertJet g j)‖ ^ 2
    have hp := THX001.potential_le hW hWM (jetEquiv g j u)
    have hp0 : 0 ≤ potential W (jetEquiv g j u) := by
      obtain ⟨_, _, hbound⟩ := hW.2
      exact integral_nonneg fun X => mul_nonneg
        (Finset.sum_nonneg fun i _ => (hbound (X i)).1) (sq_nonneg _)
    have hk := kinetic_nonneg (jetEquiv g j u)
    rw [ARM03.hilbert_norm_sq]
    dsimp only [fieldEnergy]
    constructor <;> nlinarith [sq_nonneg ‖(jetEquiv g j u).1‖,
      mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg ‖(jetEquiv g j u).1‖),
      mul_nonneg (sub_nonneg.mpr hc1) hk]
  let P := SFLean.Full.Operators.Fix.Reuse.OPW062.scalarMap Q
  have hP (w : Q) : P w = (jetEquiv g j w).1 := rfl
  obtain ⟨S, hS⟩ := SFLean.Full.Operators.Fix.Reuse.OPW062.solve_positive_pair B
    (SFLean.Full.Operators.Fix.Reuse.OPW062.shiftedPair_symm Q q b hb c)
    (δ := 1) (M := c) zero_lt_one (by linarith)
    (fun u => by simpa using (hbds u).1) (fun u => (hbds u).2) P
  refine ⟨P.comp S, fun f => ⟨jetEquiv g j (S f), (S f).property, rfl, ?_⟩⟩
  intro z hz
  have he := hS f (RESID220.labelledLift z hz)
  change formPair W (jetEquiv g j (RESID220.labelledLift z hz)) _ +
    (c : ℂ) * inner ℂ (P (RESID220.labelledLift z hz)) (P (S f)) =
      inner ℂ (P (RESID220.labelledLift z hz)) f at he
  simpa only [hP, RESID220.jetEquiv_labelledLift] using he

lemma labelled_eigenvalue_lower {g : Geometry} {r : ℝ} {j : ℕ}
    {W : Point → ℝ} (hW : boundedField W) {M : ℝ} (hWM : ∀ x, W x ≤ M)
    {a : ℕ → ℝ} {v : ℕ → Jet g j} (hf : LabelledEigenfamily g r j W a v) (k : ℕ) :
    -((j : ℝ) * M) ≤ a k := by
  have he := (hf.2.2.2.2 k).2 (v k) (hf.2.2.2.2 k).1
  simp only [THW005.formPair_self, inner_self_eq_norm_sq_to_K, hf.2.2.1.norm_eq_one] at he
  norm_num at he
  have he' : fieldEnergy W (v k) = a k := he
  have hp := THX001.potential_le hW hWM (v k)
  rw [hf.2.2.1.norm_eq_one, one_pow, mul_one] at hp
  dsimp only [fieldEnergy] at he'
  linarith [kinetic_nonneg (v k)]

lemma weak_resolvent_coefficient {g : Geometry} {r : ℝ} {j : ℕ}
    {W : Point → ℝ} {a : ℕ → ℝ} {v : ℕ → Jet g j}
    (hf : LabelledEigenfamily g r j W a v) {c : ℝ} {f : Scalar g j} {u : Jet g j}
    (hu : u ∈ formDomain g r j univ false)
    (heq : ∀ z ∈ formDomain g r j univ false,
      formPair W z u + (c : ℂ) * inner ℂ z.1 u.1 = inner ℂ z.1 f)
    (k : ℕ) :
    ((a k + c : ℝ) : ℂ) * inner ℂ (v k).1 u.1 = inner ℂ (v k).1 f := by
  have he : formPair W (v k) u = (a k : ℂ) * inner ℂ (v k).1 u.1 := by
    rw [THX001.formPair_star, (hf.2.2.2.2 k).2 u hu]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, inner_conj_symm]
    ring
  have h := heq (v k) (hf.2.2.2.2 k).1
  rw [he] at h
  simpa only [Complex.ofReal_add, add_mul] using h

end SFLean.Full.W.RESID415S
