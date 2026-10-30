module

public import SFLean.W.SLW050.Chain
public import SFLean.W.SLW050.MeasureFamilies
public import SFLean.W.PATH024.Geometry

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

set_option backward.isDefEq.respectTransparency false

namespace SFLean.Full.W.SLW050

open SFLean.Full.Defs.Paths SFLean.Full.Slabs

variable {A : Type} [MeasurableSpace A]

theorem markedWeight_eq (K : Duration → A × A → ℝ≥0∞) {J : ℕ}
    (t : Fin J → Duration) (H : A × A → ℝ≥0∞) (j : Fin J) (c : Fin J → A) :
    markedWeight K t H j c =
      (∏ i ∈ Finset.univ.erase j, K (t i) (c i, c (nextIndex i))) * H (c j, c (nextIndex j)) := by
  unfold markedWeight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
  simp only [ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp only [Finset.ne_of_mem_erase hi, ite_false]

variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]

theorem rawProduct_pair_apply (G : Gas N X)
    (hfin : ∀ (s : Duration) c, kernelMass G s c ≠ ⊤)
    (β δ : Duration) (j : Fin (slabCount β δ)) (c : Cuts N X β δ)
    (E : Set ((Config N X × Config N X) × Slab N X)) (hE : MeasurableSet E) :
    (rawProduct G β δ c).map (fun p => (adjacentCuts β δ j c, p j)) E =
      markedWeight (kernelMass G) (slabDuration β δ)
        (fun z => (rawSlab G (slabDuration β δ j) z).map (Prod.mk z) E) j c := by
  haveI : ∀ (s : Duration) z, IsFiniteMeasure (rawSlab G s z) := raw_finite G hfin
  rw [Measure.map_apply (by fun_prop) hE, markedWeight_eq]
  have he : (fun p : Pieces N X β δ => (adjacentCuts β δ j c, p j)) ⁻¹' E =
      Function.eval j ⁻¹' (Prod.mk (adjacentCuts β δ j c) ⁻¹' E) := rfl
  rw [he, ← Measure.map_apply (measurable_pi_apply j) (measurable_prodMk_left hE)]
  change ((Measure.pi (fun k => rawSlab G (slabDuration β δ k) (adjacentCuts β δ k c))).map
    (Function.eval j)) (Prod.mk (adjacentCuts β δ j c) ⁻¹' E) = _
  rw [Measure.pi_map_eval, Measure.smul_apply, smul_eq_mul]
  rw [Measure.map_apply measurable_prodMk_left hE]
  rfl

theorem slabCount_two (hsch : ScheduleStatement) (β δ : Duration) (hle : δ.val ≤ β.val)
    (j : Fin (slabCount β δ)) (hlt : (slabDuration β δ j).val < β.val) :
    2 ≤ slabCount β δ := by
  have hs := (hsch β δ hle).2.2.2.1
  by_contra hn
  have hjlt := j.isLt
  have hj : slabCount β δ = 1 := by omega
  have he : (∑ i : Fin (slabCount β δ), (slabDuration β δ i).val) =
      (slabDuration β δ j).val := by
    apply Finset.sum_eq_single j
    · intro i _ hij
      exfalso
      apply hij
      apply Fin.ext
      omega
    · simp
  rw [he] at hs
  linarith

theorem slab_marginal_at (G : Gas N X) [SigmaFinite (cutMeasure G)]
    (hsch : ScheduleStatement) (hcfg : MeasurableSet G.configurations)
    (hm : ∀ s : Duration, Measurable (rawSlab G s))
    (hkm : ∀ s : Duration, Measurable (kernelMass G s))
    (hfin : ∀ (s : Duration) c, kernelMass G s c ≠ ⊤)
    (hcomp : ∀ (s t : Duration) Y Z, Y ∈ G.configurations → Z ∈ G.configurations →
      (∫⁻ U, kernelMass G s (Y, U) * kernelMass G t (U, Z) ∂cutMeasure G) =
        kernelMass G (addDuration s t) (Y, Z))
    (β δ : Duration) (hle : δ.val ≤ β.val) (j : Fin (slabCount β δ))
    (hlt : (slabDuration β δ j).val < β.val) :
    (decomposedLaw G β δ).map (fun w => (adjacentCuts β δ j w.1, w.2 j)) =
      oneSlabLaw G β (slabDuration β δ j) := by
  let q : Decomposed N X β δ → ((Config N X × Config N X) × Slab N X) :=
    fun w => (adjacentCuts β δ j w.1, w.2 j)
  have hq : Measurable q :=
    (((measurable_pi_apply j).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_fst)).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
  have hjoint := measurable_joint_rawProduct G hm hfin β δ
  have hraw := measurable_joint_rawSlab G hm hfin (slabDuration β δ j)
  have hreturn : Measurable (fun c : Config N X × Config N X =>
      kernelMass G (complementDuration β (slabDuration β δ j)) (c.2, c.1) •
        (rawSlab G (slabDuration β δ j) c).map (Prod.mk c)) := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [Measure.smul_apply, smul_eq_mul]
    exact ((hkm _).comp (measurable_snd.prodMk measurable_fst)).mul
      ((Measure.measurable_coe hE).comp hraw)
  ext E hE
  rw [Measure.map_apply hq hE, decomposedLaw, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply (hq hE) hjoint.aemeasurable]
  rw [oneSlabLaw, Measure.smul_apply, smul_eq_mul, Measure.bind_apply hE hreturn.aemeasurable]
  congr 1
  calc
    _ = ∫⁻ c, markedWeight (kernelMass G) (slabDuration β δ)
        (fun z => (rawSlab G (slabDuration β δ j) z).map (Prod.mk z) E) j c ∂cutBase G β δ := by
      apply lintegral_congr
      intro c
      rw [Measure.map_apply measurable_prodMk_left (hq hE),
        ← rawProduct_pair_apply G hfin β δ j c E hE,
        Measure.map_apply (by fun_prop) hE]
      rfl
    _ = _ := by
      rw [cutBase, marked_integral (cutMeasure G) G.configurations
        (ae_restrict_mem hcfg) (kernelMass G) hkm hcomp
        (slabCount_two hsch β δ hle j hlt) (slabDuration β δ) β
        (hsch β δ hle).2.2.2.1 j hlt
        (fun z => (rawSlab G (slabDuration β δ j) z).map (Prod.mk z) E)
        ((Measure.measurable_coe hE).comp hraw)]
      apply lintegral_congr
      intro c
      simp only [Measure.smul_apply, smul_eq_mul]
      exact mul_comm _ _

theorem torus_cut_sigmaFinite (N : ℕ) (L : Length) (a : ℝ) :
    SigmaFinite (cutMeasure (torusGas N L a)) := by
  haveI : IsFiniteMeasure (startLaw N L) :=
    ⟨SFLean.Full.W.PATH024.startLaw_finite N L⟩
  haveI : IsFiniteMeasure (torusLebesgue N L) := by
    unfold torusLebesgue
    infer_instance
  change SigmaFinite ((torusLebesgue N L).restrict (allowed N L a))
  infer_instance

theorem container_cut_sigmaFinite (N : ℕ) (L : Length) (a : ℝ) (Ω : Set R3) (x₀ : R3) :
    SigmaFinite (cutMeasure (containerGas N L a Ω x₀)) := by
  haveI : SigmaFinite euclideanLebesgue := by unfold euclideanLebesgue; infer_instance
  haveI : SigmaFinite (configurationLebesgue N) := by unfold configurationLebesgue; infer_instance
  change SigmaFinite ((configurationLebesgue N).restrict (containerAllowed N L a Ω))
  infer_instance

theorem MarginalIntegrationNodeStatement_holds :
    SFLean.Full.Slabs.MarginalIntegrationNodeStatement := by
  intro hsch hraw hfin hcomp _
  constructor
  · intro N L a hs β δ hle j hlt
    haveI := torus_cut_sigmaFinite N L a
    have hr := hraw.1 N L a hs
    exact slab_marginal_at (torusGas N L a) hsch hr.1
      (fun s => (hr.2.2 s).1) (fun s => (hr.2.2 s).2)
      (hfin.1 N L a hs) (hcomp.1 N L a hs) β δ hle j hlt
  · intro N L a Ω x₀ hs β δ hle j hlt
    haveI := container_cut_sigmaFinite N L a Ω x₀
    have hr := hraw.2 N L a Ω x₀ hs
    exact slab_marginal_at (containerGas N L a Ω x₀) hsch hr.1
      (fun s => (hr.2.2 s).1) (fun s => (hr.2.2 s).2)
      (hfin.2 N L a Ω x₀ hs) (hcomp.2 N L a Ω x₀ hs) β δ hle j hlt

end SFLean.Full.W.SLW050
