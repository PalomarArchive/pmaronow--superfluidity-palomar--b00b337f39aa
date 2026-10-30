module

public import SFLean.W.F2OP001.Parseval
public import SFLean.Full.Operators.Easy

@[expose] public section

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.CC01.OldLabel
open SFLean.Full.Operators

theorem parseval_ennreal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis ℕ ℂ H) (x : H) :
    (∑' j, ENNReal.ofReal (‖inner ℂ x (e j)‖ ^ 2)) = ENNReal.ofReal (‖x‖ ^ 2) := by
  simpa only [norm_inner_symm] using F2OP001.hilbertBasis_square_sum e x

theorem spectral_basis {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Fintype ι] (D : Set (FormJet H ι))
    (q : FormJet H ι → ℝ) (b : FormJet H ι → FormJet H ι → ℂ)
    (hs : ∃ u, IsMinmaxEigenfamily D q b u) :
    ∃ e : HilbertBasis ℕ ℂ (physicalSpace D),
      ∀ k, (e k : H) = scalar (spectralJets D q b k) := by
  have h := (spectralJets_spec D q b hs).2
  let K := physicalSpace D
  have hm (k : ℕ) : scalar (spectralJets D q b k) ∈ K :=
    (Submodule.le_topologicalClosure _) (Submodule.subset_span ⟨_, h.1 k, rfl⟩)
  let v : ℕ → K := fun k => ⟨scalar (spectralJets D q b k), hm k⟩
  have hv : Orthonormal ℂ v := h.2.1.codRestrict K hm
  have hb : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    intro x hx
    apply Subtype.ext
    change (x : H) = 0
    have ho : (x : H) ∈
        (Submodule.span ℂ (range (fun k => scalar (spectralJets D q b k))))ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      apply Submodule.span_induction (p := fun y _ => inner ℂ y (x : H) = 0)
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨k, rfl⟩
        exact (Submodule.mem_orthogonal _ _).mp hx (v k) (Submodule.subset_span ⟨k, rfl⟩)
      · simp
      · intro y z hy hz ihy ihz
        simp [inner_add_left, ihy, ihz]
      · intro c y hy ih
        simp [inner_smul_left, ih]
    have hc : (x : H) ∈
        (Submodule.span ℂ (range (fun k => scalar (spectralJets D q b k)))).topologicalClosure := by
      rw [h.2.2.1]
      exact x.property
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
      (show (x : H) ∈
        ((Submodule.span ℂ (range (fun k => scalar (spectralJets D q b k)))).topologicalClosure)ᗮ by
          simpa using ho) _ hc)
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot hv hb, fun k => by
    change ((HilbertBasis.mkOfOrthogonalEqBot hv hb) k : H) = _
    rw [HilbertBasis.coe_mkOfOrthogonalEqBot]⟩

theorem row_norm_trace {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (K : Submodule ℂ (Lp ℂ 2 μ)) (e : HilbertBasis ℕ ℂ K)
    (r : X → Lp ℂ 2 μ) (w : ℕ → ℝ)
    (hmem : ∀ᵐ x ∂μ, r x ∈ K)
    (hcoeff : ∀ j, ∀ᵐ x ∂μ,
      ‖inner ℂ (r x) (e j : Lp ℂ 2 μ)‖ ^ 2 =
        w j ^ 2 * ‖(e j : Lp ℂ 2 μ) x‖ ^ 2) :
    (∫⁻ x, ENNReal.ofReal (‖r x‖ ^ 2) ∂μ) =
      ∑' j, ENNReal.ofReal (w j ^ 2) := by
  have hc : ∀ᵐ x ∂μ, ∀ j,
      ‖inner ℂ (r x) (e j : Lp ℂ 2 μ)‖ ^ 2 =
        w j ^ 2 * ‖(e j : Lp ℂ 2 μ) x‖ ^ 2 :=
    ae_all_iff.mpr hcoeff
  have hm (j : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (w j ^ 2) *
      ENNReal.ofReal (‖(e j : Lp ℂ 2 μ) x‖ ^ 2)) μ :=
    aemeasurable_const.mul
      ((Lp.aestronglyMeasurable (e j : Lp ℂ 2 μ)).norm.aemeasurable.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ x, ∑' j, ENNReal.ofReal (w j ^ 2) *
        ENNReal.ofReal (‖(e j : Lp ℂ 2 μ) x‖ ^ 2) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hmem, hc] with x hx hc
      have hp := parseval_ennreal e (⟨r x, hx⟩ : K)
      change (∑' j, ENNReal.ofReal (‖inner ℂ (r x) (e j : Lp ℂ 2 μ)‖ ^ 2)) =
        ENNReal.ofReal (‖r x‖ ^ 2) at hp
      rw [← hp]
      apply tsum_congr
      intro j
      change ENNReal.ofReal (‖inner ℂ (r x) (e j : Lp ℂ 2 μ)‖ ^ 2) = _
      rw [hc j, ENNReal.ofReal_mul (sq_nonneg _)]
    _ = ∑' j, ENNReal.ofReal (w j ^ 2) *
        ∫⁻ x, ENNReal.ofReal (‖(e j : Lp ℂ 2 μ) x‖ ^ 2) ∂μ := by
      rw [lintegral_tsum hm]
      apply tsum_congr
      intro j
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      apply tsum_congr
      intro j
      rw [F2OP001.l2_norm_square_integral, Submodule.norm_coe,
        e.orthonormal.norm_eq_one j]
      simp

end SFLean.Full.W.CC01.OldLabel
