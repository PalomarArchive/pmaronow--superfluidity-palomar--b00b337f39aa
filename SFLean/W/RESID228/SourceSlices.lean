module

public import SFLean.W.RESID12.Coordinates
public import SFLean.W.AFD27.Permutation

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.RESID228
open SFLean.Full.Thermal.Energy
open SFLean.Full.W.RESID12

theorem reindex_preserving (g : Geometry) {n m : ℕ} (e : Fin n ≃ Fin m) :
    MeasurePreserving (fun X : Config m => fun i => X (e i))
      (configLaw g m) (configLaw g n) := by
  let := THW008.pointLaw_sigmaFinite g
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin n => Point) e.symm :
      Config m → Config n) = fun X i => X (e i) := by
    funext X i
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  rw [← he]
  exact measurePreserving_piCongrLeft (fun _ : Fin n => pointLaw g) e.symm

def reindexScalar (g : Geometry) {n m : ℕ} (e : Fin n ≃ Fin m) :
    Scalar g n →ₗᵢ[ℂ] Scalar g m :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (reindex_preserving g e)

def reindexJet (g : Geometry) {n m : ℕ} (e : Fin n ≃ Fin m) : Jet g n →L[ℂ] Jet g m :=
  ((reindexScalar g e).toContinuousLinearMap.comp (.fst ℂ _ _)).prod (.pi fun p =>
    (reindexScalar g e).toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj (e.symm p.1,p.2)).comp (.snd ℂ _ _)))

theorem reindexScalar_coe (g : Geometry) {n m : ℕ} (e : Fin n ≃ Fin m)
    (u : Scalar g n) :
    reindexScalar g e u =ᵐ[configLaw g m] fun X => u (fun i => X (e i)) := by
  exact Lp.coeFn_compMeasurePreserving u (reindex_preserving g e)

theorem reindexJet_mem_formDomain {g : Geometry} {n m : ℕ} {r : ℝ}
    (e : Fin n ≃ Fin m) {u : Jet g n} (hu : u ∈ formDomain g r n univ true) :
    reindexJet g e u ∈ formDomain g r m univ true := by
  have he : n = m := by simpa using Fintype.card_congr e
  subst m
  change AFD27.permuteJet g e u ∈ formDomain g r n univ true
  rw [AFD27.formDomain_permuteJet hu e]
  exact hu

theorem left_source_slice {g : Geometry} {a b : ℕ} {r : ℝ} {u : Jet g (a+b)}
    (hu : u ∈ formDomain g r (a+b) univ true) :
    ∀ᵐ Y ∂configLaw g b,
      coordinateJet (fun Z : Config a × Config b => Fin.append Z.1 Z.2)
        (fun p : Direction a => (Fin.castAdd b p.1,p.2)) u Y ∈
          formDomain g r a univ true :=
  THW008.jetSlice_mem_formDomain_ae hu

theorem right_source_slice {g : Geometry} {a b : ℕ} {r : ℝ} {u : Jet g (a+b)}
    (hu : u ∈ formDomain g r (a+b) univ true) :
    ∀ᵐ X ∂configLaw g a,
      coordinateJet (fun Z : Config b × Config a => Fin.append Z.2 Z.1)
        (fun p : Direction b => (Fin.natAdd a p.1,p.2)) u X ∈
          formDomain g r b univ true := by
  let := THW008.configLaw_sigmaFinite g a
  let := THW008.configLaw_sigmaFinite g b
  let v := reindexJet g (@finAddFlip a b) u
  have hv := THW008.jetSlice_mem_formDomain_ae (reindexJet_mem_formDomain (@finAddFlip a b) hu)
  have hs (f : Scalar g (a+b)) : ∀ᵐ X ∂configLaw g a,
      coordinateScalar (fun Z : Config b × Config a => Fin.append Z.2 Z.1) f X =
        THW008.scalarSlice g b a (reindexScalar g (@finAddFlip a b) f) X := by
    let F := fun Z : Config b × Config a => Fin.append Z.2 Z.1
    have hF : MeasurePreserving F ((configLaw g b).prod (configLaw g a))
        (configLaw g (a+b)) := by
      let := THW008.configLaw_sigmaFinite g a
      let := THW008.configLaw_sigmaFinite g b
      exact (THW008.append_measurePreserving g a b).comp Measure.measurePreserving_swap
    have he := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := configLaw g a) (ν := configLaw g b)).quasiMeasurePreserving.ae
        ((THW008.append_measurePreserving g b a).quasiMeasurePreserving.ae
          (reindexScalar_coe g (@finAddFlip a b) f)))
    filter_upwards [coordinateScalar_coe hF f,
      THW008.scalarSlice_coe g b a (reindexScalar g (@finAddFlip a b) f), he] with X h1 h2 h3
    apply Lp.ext
    filter_upwards [h1, h2, h3] with Y h1 h2 h3
    have hflip : (fun i => Fin.append Y X (finAddFlip i)) = Fin.append X Y := by
      funext i
      induction i using Fin.addCases <;> simp
    exact h1.trans ((congrArg f hflip).symm.trans (h3.symm.trans h2.symm))
  have hall := ae_all_iff.mpr fun p : Direction b => hs (u.2 (Fin.natAdd a p.1,p.2))
  filter_upwards [hv, hs u.1, hall] with X hX hscalar hgrad
  have heq : coordinateJet (fun Z : Config b × Config a => Fin.append Z.2 Z.1)
      (fun p : Direction b => (Fin.natAdd a p.1,p.2)) u X = THW008.jetSlice g b a v X := by
    apply Prod.ext hscalar
    funext p
    dsimp only [coordinateJet, THW008.jetSlice, THW008.hilbertSlice, THW008.sourceComponent, v, reindexJet]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply]
    change coordinateScalar _ (u.2 (Fin.natAdd a p.1,p.2)) X =
      THW008.scalarSlice g b a (reindexScalar g (@finAddFlip a b)
        (u.2 ((@finAddFlip a b).symm (Fin.castAdd a p.1),p.2))) X
    have hflip : (@finAddFlip a b).symm (Fin.castAdd a p.1) = Fin.natAdd a p.1 := by
      apply (Equiv.symm_apply_eq _).mpr
      simp
    rw [hflip]
    exact hgrad p
  exact heq.symm ▸ hX

end SFLean.Full.W.RESID228
