module

public import SFLean.W.AFD27.ColorJets
public import SFLean.W.THW025.KineticSymmetry

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.AFD27
open SFLean.Full.Thermal.Energy SFLean.Full.Thermal.Spatial
open SFLean.Full.W.THW071

def permuteScalar (g : Geometry) {J : ℕ} (π : Equiv.Perm (Fin J)) :
    Scalar g J →ₗᵢ[ℂ] Scalar g J :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (configPermutation_measurePreserving g J π)

def permuteJet (g : Geometry) {J : ℕ} (π : Equiv.Perm (Fin J)) :
    Jet g J →L[ℂ] Jet g J :=
  ((permuteScalar g π).toContinuousLinearMap.comp (.fst ℂ _ _)).prod (.pi fun p =>
    (permuteScalar g π).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (π.symm p.1, p.2)).comp (.snd ℂ _ _)))

theorem permuteScalar_coe (g : Geometry) {J : ℕ} (π : Equiv.Perm (Fin J))
    (u : Scalar g J) :
    permuteScalar g π u =ᵐ[configLaw g J] fun X => u (fun i => X (π i)) :=
  Lp.coeFn_compMeasurePreserving u (configPermutation_measurePreserving g J π)

theorem permuteJet_kinetic (g : Geometry) {J : ℕ} (π : Equiv.Perm (Fin J))
    (u : Jet g J) : kinetic (permuteJet g π u) = kinetic u := by
  change (∑ p : Direction J, ‖permuteScalar g π (u.2 (π.symm p.1, p.2))‖^2) = _
  simp only [(permuteScalar g π).norm_map, kinetic, Fintype.sum_prod_type]
  exact Equiv.sum_comp π.symm (fun i => ∑ c : Fin 3, ‖u.2 (i,c)‖^2)

theorem smoothCore_permuteJet {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {u : Jet g J} (hu : u ∈ smoothCore g r J O true) (π : Equiv.Perm (Fin J)) :
    permuteJet g π u = u := by
  rcases hu with ⟨f, hsm, _, _, _, hsym, hf, hd, rfl⟩
  have hp := configPermutation_measurePreserving g J π
  have hsymf : (fun X => f (fun i => X (π i))) = f := funext (hsym rfl π)
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [permuteScalar_coe g π (hf.toLp f),
      hp.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp, hf.coeFn_toLp] with X hP hR hF
    exact hP.trans (hR.trans ((hsym rfl π X).trans hF.symm))
  · funext p
    apply Lp.ext
    have hder := THW025.derivative_permute (hsm.differentiable (by simp)) π p
    rw [hsymf] at hder
    filter_upwards [permuteScalar_coe g π ((hd (π.symm p.1,p.2)).toLp _),
      hp.quasiMeasurePreserving.ae_eq_comp (hd (π.symm p.1,p.2)).coeFn_toLp,
      (hd p).coeFn_toLp] with X hP hR hF
    exact hP.trans (hR.trans ((congrFun hder X).symm.trans hF.symm))

theorem formDomain_permuteJet {g : Geometry} {J : ℕ} {r : ℝ} {O : Set Point}
    {u : Jet g J} (hu : u ∈ formDomain g r J O true) (π : Equiv.Perm (Fin J)) :
    permuteJet g π u = u := by
  exact (isClosed_eq (permuteJet g π).continuous continuous_id).closure_subset_iff.mpr
    (fun _ hv => smoothCore_permuteJet hv π) hu

theorem colorDerivative_permute {J : ℕ} (m : Masks) (s : Finset (Fin J))
    (π : Equiv.Perm (Fin J)) (p : Direction J) (X : Config J) :
    colorDerivative m s (π.symm p.1,p.2) (fun i => X (π i)) =
      colorDerivative m (s.map π.toEmbedding) p X := by
  have he :
      (∏ i ∈ Finset.univ.erase (π.symm p.1), choice m (decide (i ∈ s)) (X (π i))) =
        ∏ i ∈ Finset.univ.erase p.1,
          choice m (decide (i ∈ s.map π.toEmbedding)) (X i) := by
    apply Finset.prod_equiv π
    · intro i
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact not_congr (Equiv.eq_symm_apply π)
    · intro i _
      simp
  unfold colorDerivative
  rw [he]
  simp

theorem colorJet_permute {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} (s : Finset (Fin J))
    (π : Equiv.Perm (Fin J)) (u : Jet g J) :
    colorJet hm (s.map π.toEmbedding) (permuteJet g π u) =
      permuteJet g π (colorJet hm s u) := by
  have hp := configPermutation_measurePreserving g J π
  apply Prod.ext
  · apply Lp.ext
    filter_upwards [colorMultiplier_coe hm (s.map π.toEmbedding) (permuteScalar g π u.1),
      permuteScalar_coe g π u.1, permuteScalar_coe g π (colorMultiplier hm s u.1),
      hp.quasiMeasurePreserving.ae_eq_comp (colorMultiplier_coe hm s u.1)]
        with X h1 h2 h3 h4
    change colorMultiplier hm (s.map π.toEmbedding) (permuteScalar g π u.1) X =
      permuteScalar g π (colorMultiplier hm s u.1) X
    simp only [Function.comp_apply] at h4
    rw [h1, h2, h3, h4, colorFactor_permute]
  · funext p
    apply Lp.ext
    filter_upwards [colorJet_snd_coe hm (s.map π.toEmbedding) (permuteJet g π u) p,
      permuteScalar_coe g π (u.2 (π.symm p.1,p.2)), permuteScalar_coe g π u.1,
      permuteScalar_coe g π ((colorJet hm s u).2 (π.symm p.1,p.2)),
      hp.quasiMeasurePreserving.ae_eq_comp (colorJet_snd_coe hm s u (π.symm p.1,p.2))]
        with X h1 h2 h3 h4 h5
    change (colorJet hm (s.map π.toEmbedding) (permuteJet g π u)).2 p X =
      permuteScalar g π ((colorJet hm s u).2 (π.symm p.1,p.2)) X
    simp only [Function.comp_apply] at h5
    rw [h1, h4, h5, colorFactor_permute, colorDerivative_permute]
    change _ * permuteScalar g π (u.2 (π.symm p.1,p.2)) X +
      _ * permuteScalar g π u.1 X = _
    rw [h2, h3]

theorem colorJet_kinetic_map {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} {r : ℝ} {u : Jet g J}
    (hu : u ∈ formDomain g r J univ true) (s : Finset (Fin J))
    (π : Equiv.Perm (Fin J)) :
    kinetic (colorJet hm (s.map π.toEmbedding) u) = kinetic (colorJet hm s u) := by
  rw [← formDomain_permuteJet hu π, colorJet_permute, permuteJet_kinetic,
    formDomain_permuteJet hu π]

theorem colorJet_kinetic_card {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} {r : ℝ} {u : Jet g J}
    (hu : u ∈ formDomain g r J univ true) (s t : Finset (Fin J)) (hst : s.card = t.card) :
    kinetic (colorJet hm s u) = kinetic (colorJet hm t u) := by
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_map_finset_eq s t hst
  rw [← hπ]
  exact (colorJet_kinetic_map hm hu s π).symm

theorem colorJet_numberSectors {g : Geometry} {O : Set Point} {m : Masks}
    (hm : masksValid g O m) {J : ℕ} {r : ℝ} {u : Jet g J}
    (hu : u ∈ formDomain g r J univ true) :
    (∑ s : Finset (Fin J), kinetic (colorJet hm s u)) =
      ∑ j : Fin (J+1), (Nat.choose J j.val : ℝ) *
        kinetic (colorJet hm (firstLabels J j.val) u) := by
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    (Nat.choose J j : ℝ) * kinetic (colorJet hm (firstLabels J j) u)) (J+1)]
  calc
    _ = ∑ s ∈ (Finset.univ : Finset (Fin J)).powerset, kinetic (colorJet hm s u) := by simp
    _ = ∑ j ∈ Finset.range (J+1), ∑ s ∈ (Finset.univ : Finset (Fin J)).powersetCard j,
        kinetic (colorJet hm s u) := by
      simpa using Finset.sum_powerset (Finset.univ : Finset (Fin J))
        (fun s => kinetic (colorJet hm s u))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjJ : j ≤ J := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hs (s : Finset (Fin J))
          (hs : s ∈ (Finset.univ : Finset (Fin J)).powersetCard j) :
          kinetic (colorJet hm s u) = kinetic (colorJet hm (firstLabels J j) u) := by
        apply colorJet_kinetic_card hm hu
        rw [(Finset.mem_powersetCard.mp hs).2, firstLabels_card hjJ]
      rw [Finset.sum_congr rfl hs]
      simp [Finset.card_powersetCard]

end SFLean.Full.W.AFD27
