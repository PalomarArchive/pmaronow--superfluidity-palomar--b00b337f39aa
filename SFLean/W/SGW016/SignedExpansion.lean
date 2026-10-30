module

public import SFLean.W.SGW016.FiberMixture

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW016
open SFLean.Surgery

variable {I J Cell P Skel : Type}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [DecidableEq Cell] [MeasurableSpace P]

theorem ofReal_integral_le {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  apply ENNReal.ofReal_le_of_le_toReal
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf]
  exact sub_le_self _ ENNReal.toReal_nonneg

theorem centered_likelihood (G : CellGeom Cell) (D : RowData I J Cell ℕ)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData)
    (hg : GoodFiber G D F RM p) (hp : ComparisonParameters p)
    (hb : BallBound G p.Rint p.Cint) (a : ℕ) (Γ : Skel) :
    ∀ᵐ x ∂F.μE,
      (likelihoodENN G D F RM a Γ x.matching x.paths).toReal - 1 =
        ∑ u : LabeledRoute G D a,
          ((incoming D F RM u Γ x.matching x.paths).toReal - (u.R RM x.matching Γ).toReal) := by
  have hall := ae_all_iff.mpr (fun u : LabeledRoute G D a =>
    (density_l2_final G D F RM p hg hp hb a u Γ).1)
  filter_upwards [hall] with x hx
  have hs := B7.sum_rate_le_one G D F RM p (outgoing_mass_final G D RM)
    hg a x.matching Γ
  have hsf : (∑ u : LabeledRoute G D a, u.R RM x.matching Γ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top hs
  have hcf : (∑ u : LabeledRoute G D a, incoming D F RM u Γ x.matching x.paths) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun u _ => hx u)
  have hsub : (1 - ∑ u : LabeledRoute G D a, u.R RM x.matching Γ) ≠ (⊤ : ℝ≥0∞) :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [likelihoodENN, ENNReal.toReal_add hsub hcf,
    ENNReal.toReal_sub_of_le hs ENNReal.one_ne_top,
    ENNReal.toReal_sum (fun u _ => hx u),
    ENNReal.toReal_sum (fun u _ => B14.rate_ne_top RM u x.matching Γ),
    Finset.sum_sub_distrib]
  simp only [ENNReal.toReal_one]
  ring

theorem signed_likelihood_expansion (G : CellGeom Cell) (D : RowData I J Cell ℕ)
    (F : Fiber I J P) (RM : RouteMap G Skel) (p : ComparisonData)
    (hg : GoodFiber G D F RM p) (hp : ComparisonParameters p)
    (hb : BallBound G p.Rint p.Cint) (a : ℕ) (Γ Γ' : Skel) :
    (∫ x : State I J P,
      ((likelihoodENN G D F RM a Γ x.matching x.paths).toReal - 1) *
      ((likelihoodENN G D F RM a Γ' x.matching x.paths).toReal - 1) ∂F.μE) =
        ∑ u : LabeledRoute G D a, ∑ v : LabeledRoute G D a,
          signedPair D F RM u v Γ Γ' := by
  let f := fun (u v : LabeledRoute G D a) (x : State I J P) =>
    ((incoming D F RM u Γ x.matching x.paths).toReal - (u.R RM x.matching Γ).toReal) *
    ((incoming D F RM v Γ' x.matching x.paths).toReal - (v.R RM x.matching Γ').toReal)
  have hf (u v : LabeledRoute G D a) :=
    (signed_bochner_final G D F RM p hg hp hb a a u v Γ Γ').2
  calc
    _ = ∫ x, ∑ u, ∑ v, f u v x ∂F.μE := by
      apply integral_congr_ae
      filter_upwards [centered_likelihood G D F RM p hg hp hb a Γ,
        centered_likelihood G D F RM p hg hp hb a Γ'] with x hx hx'
      rw [hx, hx', Finset.sum_mul_sum]
    _ = ∑ u, ∑ v, ∫ x, f u v x ∂F.μE := by
      rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => (hf u v).1))]
      apply Finset.sum_congr rfl
      intro u _
      exact integral_finsetSum _ (fun v _ => (hf u v).1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      exact (hf u v).2

theorem ofReal_matchingMean (F : Fiber I J P) (hF : FiberBase F)
    (f : (I ≃ J) → ℝ) (hf : ∀ σ, 0 ≤ f σ) :
    ENNReal.ofReal (F.matchingMean f) ≤ F.mean (fun σ _ => ENNReal.ofReal (f σ)) := by
  have h := b13_mean_matching_toReal F hF (fun σ => ENNReal.ofReal (f σ))
    (fun _ => ENNReal.ofReal_ne_top)
  simp only [ENNReal.toReal_ofReal (hf _)] at h
  rw [← h]
  exact ENNReal.ofReal_toReal_le

end SFLean.Full.W.SGW016
