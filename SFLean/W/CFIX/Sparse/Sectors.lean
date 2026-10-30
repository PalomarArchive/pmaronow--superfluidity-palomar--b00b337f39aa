module

public import SFLean.W.CFIX.Sparse.Slices

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology ContDiff

namespace SFLean.Full.W.CFIX
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.CCAL
open SFLean.Full.W.THW045

theorem sector_lintegral_slice {n : ℕ} (l : ℝ) (σ : Fin (n+1) → Site)
    (i : Fin (n+1)) (F : Config (n+1) → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ X, F X ∂sectorLaw (gridBase l ∘ σ) l) =
      ∫⁻ Y, ∫⁻ x, F (i.insertNth x Y)
        ∂euclideanLaw.restrict (cube (gridBase l (σ i)) l)
        ∂sectorLaw (fun k => gridBase l (σ (i.succAbove k))) l := by
  let μ := fun k : Fin (n+1) => euclideanLaw.restrict (cube (gridBase l (σ k)) l)
  let : ∀ k, IsFiniteMeasure (μ k) := fun k =>
    SFLean.Full.W.THW044.cube_finite (gridBase l (σ k)) l
  have hp := (measurePreserving_piFinSuccAbove μ i).symm
  have he := hp.lintegral_comp hF
  change (∫⁻ z : Point × Config n, F (i.insertNth z.1 z.2)
    ∂(μ i).prod (Measure.pi fun k => μ (i.succAbove k))) = _ at he
  exact he.symm.trans (lintegral_prod_symm' _ (hF.comp hp.measurable))

theorem smooth_sector_coordinate {n : ℕ} (hP : SparseCubePoincareStatement)
    (U : Set Point) (hU : MeasurableSet U) (l : ℝ) (hl : 0 < l)
    (σ : Fin (n+1) → Site) (i : Fin (n+1)) (hi : σ i ∉ denseCells U l)
    {f : Config (n+1) → ℂ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ X, X i ∉ U → f X = 0) :
    (∫⁻ X, ENNReal.ofReal (‖f X‖^2) ∂sectorLaw (gridBase l ∘ σ) l) ≤
      ENNReal.ofReal (3*l^2/Real.pi^2) *
        ∫⁻ X, ENNReal.ofReal (∑ c : Fin 3, ‖derivative (n+1) f (i,c) X‖^2)
          ∂sectorLaw (gridBase l ∘ σ) l := by
  have hn : Measurable (fun X => ENNReal.ofReal (‖f X‖^2)) :=
    (hf.continuous.norm.pow 2).measurable.ennreal_ofReal
  have hg : Measurable (fun X => ENNReal.ofReal
      (∑ c : Fin 3, ‖derivative (n+1) f (i,c) X‖^2)) := by
    apply Measurable.ennreal_ofReal
    exact Finset.measurable_sum _ (fun c _ =>
      ((continuous_derivative (hf.of_le (by simp)) (i,c)).norm.pow 2).measurable)
  rw [sector_lintegral_slice l σ i _ hn, sector_lintegral_slice l σ i _ hg]
  calc
    _ ≤ ∫⁻ Y, ENNReal.ofReal (3*l^2/Real.pi^2) *
        ∫⁻ x, ENNReal.ofReal (∑ c : Fin 3,
          ‖derivative (n+1) f (i,c) (i.insertNth x Y)‖^2)
          ∂euclideanLaw.restrict (cube (gridBase l (σ i)) l)
          ∂sectorLaw (fun k => gridBase l (σ (i.succAbove k))) l :=
      lintegral_mono (fun Y => sparse_coordinate_slice hP U hU l hl (σ i) hi i Y hf hz)
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

def sparseLabels {j : ℕ} (U : Set Point) (l : ℝ) (σ : Fin j → Site) : Finset (Fin j) :=
  Finset.univ.filter (fun i => σ i ∉ denseCells U l)

theorem sparseLabels_card {j : ℕ} (U : Set Point) (l : ℝ) (σ : Fin j → Site)
    {X : Config j} (hX : X ∈ gridSector l σ) :
    (j : ℝ) - (denseCount U l X : ℝ) = ((sparseLabels U l σ).card : ℝ) := by
  have hc : denseCount U l X =
      (Finset.univ.filter fun i => σ i ∈ denseCells U l).card := by
    unfold denseCount
    congr 1
    exact Finset.filter_congr (fun i _ => by rw [hX i])
  have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin j)))
    (fun i => σ i ∈ denseCells U l)
  simp only [Finset.card_univ, Fintype.card_fin] at ht
  have he : ((Finset.univ.filter fun i => σ i ∈ denseCells U l).card : ℝ) +
      ((sparseLabels U l σ).card : ℝ) = (j : ℝ) := by
    exact_mod_cast ht
  rw [hc]
  linarith

theorem smooth_sector_sparse {j : ℕ} (hP : SparseCubePoincareStatement)
    (U : Set Point) (hU : MeasurableSet U) (l : ℝ) (hl : 0 < l)
    (σ : Fin j → Site) {f : Config j → ℂ} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ X i, X i ∉ U → f X = 0) :
    (∫⁻ X, ENNReal.ofReal ((j : ℝ)-(denseCount U l X : ℝ)) *
        ENNReal.ofReal (‖f X‖^2) ∂sectorLaw (gridBase l ∘ σ) l) ≤
      ENNReal.ofReal (3*l^2/Real.pi^2) *
        ∫⁻ X, ∑ i, ENNReal.ofReal (∑ c : Fin 3, ‖derivative j f (i,c) X‖^2)
          ∂sectorLaw (gridBase l ∘ σ) l := by
  cases j with
  | zero => simp [denseCount]
  | succ n =>
    let I := sparseLabels U l σ
    have hg (i : Fin (n+1)) : Measurable (fun X => ENNReal.ofReal
        (∑ c : Fin 3, ‖derivative (n+1) f (i,c) X‖^2)) := by
      apply Measurable.ennreal_ofReal
      exact Finset.measurable_sum _ (fun c _ =>
        ((continuous_derivative (hf.of_le (by simp)) (i,c)).norm.pow 2).measurable)
    calc
      _ = (I.card : ℝ≥0∞) *
          ∫⁻ X, ENNReal.ofReal (‖f X‖^2) ∂sectorLaw (gridBase l ∘ σ) l := by
        rw [← lintegral_const_mul' _ _ (by finiteness : (I.card : ℝ≥0∞) ≠ ⊤)]
        apply lintegral_congr_ae
        filter_upwards [ae_gridSector l hl σ] with X hX
        rw [sparseLabels_card U l σ hX, ENNReal.ofReal_natCast]
      _ = ∑ i ∈ I,
          ∫⁻ X, ENNReal.ofReal (‖f X‖^2) ∂sectorLaw (gridBase l ∘ σ) l := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ I, ENNReal.ofReal (3*l^2/Real.pi^2) *
          ∫⁻ X, ENNReal.ofReal (∑ c : Fin 3, ‖derivative (n+1) f (i,c) X‖^2)
            ∂sectorLaw (gridBase l ∘ σ) l := by
        apply Finset.sum_le_sum
        intro i hi
        exact smooth_sector_coordinate hP U hU l hl σ i
          (Finset.mem_filter.mp hi).2 hf (fun X => hz X i)
      _ ≤ ∑ i, ENNReal.ofReal (3*l^2/Real.pi^2) *
          ∫⁻ X, ENNReal.ofReal (∑ c : Fin 3, ‖derivative (n+1) f (i,c) X‖^2)
            ∂sectorLaw (gridBase l ∘ σ) l :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ I)
      _ = _ := by
        rw [← Finset.mul_sum, lintegral_finsetSum _ (fun i _ => hg i)]

end SFLean.Full.W.CFIX
