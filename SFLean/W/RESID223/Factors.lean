module

public import SFLean.Full.Contrib.DEDUP16.SliceStatements
public import SFLean.W.THW008.PureSlice
public import SFLean.W.THW019.FormLinearity

@[expose] public section

noncomputable section

open Classical MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace SFLean.Full.W.RESID223

open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW008 SFLean.Full.W.THW071 SFLean.Full.W.AFD27

theorem colorFactor_append (m : Masks) {i k : ℕ} (X : Config i) (Z : Config k) :
    colorFactor m (firstLabels (i+k) i) (Fin.append X Z) =
      colorFactor m Finset.univ X * ∏ b, m.outside (Z b) := by
  simp only [colorFactor, firstLabels, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Fin.prod_univ_add]
  congr 1
  · apply Finset.prod_congr rfl
    intro a _
    simp
  · apply Finset.prod_congr rfl
    intro b _
    simp [Nat.not_lt_of_ge (Nat.le_add_right i b.val)]

theorem prod_erase_as_prod {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℝ) (a : α) :
    (∏ q ∈ Finset.univ.erase a, f q) = ∏ q, if q = a then 1 else f q := by
  rw [Finset.prod_ite]
  simp only [Finset.prod_const_one, one_mul]
  apply Finset.prod_congr
  · ext q
    simp
  · intro q _
    rfl

theorem colorDerivative_append (m : Masks) {i k : ℕ} (p : Direction i)
    (X : Config i) (Z : Config k) :
    colorDerivative m (firstLabels (i+k) i) (Fin.castAdd k p.1,p.2) (Fin.append X Z) =
      colorDerivative m Finset.univ p X * ∏ b, m.outside (Z b) := by
  simp only [colorDerivative, prod_erase_as_prod]
  rw [Fin.prod_univ_add]
  have hleft :
      (∏ a : Fin i, if Fin.castAdd k a = Fin.castAdd k p.1 then 1 else
        choice m (decide (Fin.castAdd k a ∈ firstLabels (i+k) i))
          (Fin.append X Z (Fin.castAdd k a))) =
      ∏ a : Fin i, if a = p.1 then 1 else choice m (decide (a ∈ Finset.univ)) (X a) := by
    apply Finset.prod_congr rfl
    intro a _
    simp [firstLabels]
  have hright :
      (∏ b : Fin k, if Fin.natAdd i b = Fin.castAdd k p.1 then 1 else
        choice m (decide (Fin.natAdd i b ∈ firstLabels (i+k) i))
          (Fin.append X Z (Fin.natAdd i b))) = ∏ b, m.outside (Z b) := by
    apply Finset.prod_congr rfl
    intro b _
    have hne : Fin.natAdd i b ≠ Fin.castAdd k p.1 := by
      intro he
      have hv := congrArg Fin.val he
      have hp := p.1.isLt
      dsimp at hv
      omega
    simp [hne, firstLabels, SFLean.Full.W.AFD27.choice, Nat.not_lt_of_ge (Nat.le_add_right i b.val)]
  rw [hleft, hright]
  simp only [firstLabels, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.val_castAdd, p.1.isLt, decide_true, Fin.append_left]
  ring

theorem ae_append {g : Geometry} {i k : ℕ} {P : Config (i+k) → Prop}
    (h : ∀ᵐ W ∂configLaw g (i+k), P W) :
    ∀ᵐ Z ∂configLaw g k, ∀ᵐ X ∂configLaw g i, P (Fin.append X Z) := by
  let := configLaw_sigmaFinite g i
  let := configLaw_sigmaFinite g k
  exact Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae
      ((append_measurePreserving g i k).quasiMeasurePreserving.ae h))

theorem colored_slice_factorization {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) (i k : ℕ) (u : Jet g (i+k)) :
    ∀ᵐ Z ∂configLaw g k,
      jetSlice g i k (colorJet hm (firstLabels (i+k) i) u) Z =
        ((∏ b, m.outside (Z b) : ℝ) : ℂ) •
          colorJet hm Finset.univ (jetSlice g i k u Z) := by
  have hscalar := ae_append (i := i) (k := k)
    (colorMultiplier_coe hm (firstLabels (i+k) i) u.1)
  have hder := ae_all_iff.mpr fun p : Direction i => ae_append (i := i) (k := k)
    (colorJet_snd_coe hm (firstLabels (i+k) i) u (Fin.castAdd k p.1,p.2))
  have hslice := ae_all_iff.mpr fun p : Direction i =>
    scalarSlice_coe g i k (u.2 (Fin.castAdd k p.1,p.2))
  have hcslice := ae_all_iff.mpr fun p : Direction i =>
    scalarSlice_coe g i k ((colorJet hm (firstLabels (i+k) i) u).2
      (Fin.castAdd k p.1,p.2))
  filter_upwards [hscalar, hder, hslice, hcslice, scalarSlice_coe g i k u.1,
    scalarSlice_coe g i k (colorJet hm (firstLabels (i+k) i) u).1]
    with Z hscalar hder hslice hcslice hs hc
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [hc, hscalar, hs,
      colorMultiplier_coe hm Finset.univ (jetSlice g i k u Z).1,
      Lp.coeFn_smul (((∏ b, m.outside (Z b) : ℝ) : ℂ))
        (colorJet hm Finset.univ (jetSlice g i k u Z)).1]
      with X hc hmX hs hM hsmul
    change scalarSlice g i k (colorJet hm (firstLabels (i+k) i) u).1 Z X =
      (((∏ b, m.outside (Z b) : ℝ) : ℂ) •
        (colorJet hm Finset.univ (jetSlice g i k u Z)).1) X
    change _ = ((∏ b, m.outside (Z b) : ℝ) : ℂ) *
      (colorJet hm Finset.univ (jetSlice g i k u Z)).1 X at hsmul
    change (colorJet hm Finset.univ (jetSlice g i k u Z)).1 X = _ at hM
    change (colorJet hm (firstLabels (i+k) i) u).1 (Fin.append X Z) = _ at hmX
    rw [hc, hmX, colorFactor_append, Complex.ofReal_mul, hsmul, hM]
    change _ = _ * ((colorFactor m Finset.univ X : ℂ) * scalarSlice g i k u.1 Z X)
    rw [hs]
    ring
  · funext p
    apply Lp.ext
    filter_upwards [hcslice p, hder p, hslice p, hs,
      colorJet_snd_coe hm Finset.univ (jetSlice g i k u Z) p,
      Lp.coeFn_smul (((∏ b, m.outside (Z b) : ℝ) : ℂ))
        ((colorJet hm Finset.univ (jetSlice g i k u Z)).2 p)]
      with X hc hd hs' hs hM hsmul
    change scalarSlice g i k ((colorJet hm (firstLabels (i+k) i) u).2
      (Fin.castAdd k p.1,p.2)) Z X =
      (((∏ b, m.outside (Z b) : ℝ) : ℂ) •
        ((colorJet hm Finset.univ (jetSlice g i k u Z)).2 p)) X
    simp only [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hc, hd, colorFactor_append, colorDerivative_append, Complex.ofReal_mul,
      Complex.ofReal_mul, hsmul, hM]
    change _ = _ * ((colorFactor m Finset.univ X : ℂ) *
      scalarSlice g i k (u.2 (Fin.castAdd k p.1,p.2)) Z X +
      (colorDerivative m Finset.univ p X : ℂ) * scalarSlice g i k u.1 Z X)
    rw [hs', hs]
    ring

end SFLean.Full.W.RESID223
