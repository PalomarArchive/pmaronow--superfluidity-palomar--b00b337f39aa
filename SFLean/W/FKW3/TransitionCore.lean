module

public import SFLean.W.FKW3.PathLimit
public import SFLean.W.CC01.CFK.CoreLaplace

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open SFLean.Full.Defs SFLean.Full.Operators
open scoped ENNReal Topology

namespace SFLean.Full.W.FKW3

open SFLean.Full.Contrib.FKP SFLean.Full.W.CC01 SFLean.Full.W.CC01.CFK

/-- The inner transition embedded in the fixed ambient Hilbert space. -/
def innerTransition (N : ℕ) (V : Set R3) (b : ℝ)
    (hV : IsOpen V) (hb : Bornology.IsBounded V) (t : ℝ) :
    ContainerL2 N →L[ℂ] ContainerL2 N :=
  (containerSpace N V b).subtypeL.comp
    ((transition N V b hV hb t).comp (projectInput N V b))

theorem innerTransition_contraction (N : ℕ) (V : Set R3) (b : ℝ)
    (hV : IsOpen V) (hb : Bornology.IsBounded V) (t : ℝ) (f : ContainerL2 N) :
    ‖innerTransition N V b hV hb t f‖ ≤ ‖f‖ :=
  (transition_all_contraction N V b hV hb t _).trans
    ((containerSpace N V b).norm_orthogonalProjectionOnto_apply_le f)

theorem motionAverage_inner_L2_tendsto {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {V : ℕ → Set R3} {b : ℕ → ℝ} (hE : InteriorExhaustion N U a V b)
    (g : Ambient N → ℂ) (hg : Measurable g) (C : ℝ) (hC : 0 ≤ C)
    (hgC : ∀ X, ‖g X‖ ≤ C) (t : ℝ) :
    ∃ (hF : ∀ n, MemLp (motionAverage N (V n) (b n) t g) 2 (ambientLaw N))
      (hf : MemLp (motionAverage N U a t g) 2 (ambientLaw N)),
      Tendsto (fun n => (hF n).toLp _) atTop (𝓝 (hf.toLp _)) := by
  have hF (n : ℕ) : MemLp (motionAverage N (V n) (b n) t g) 2 (ambientLaw N) := by
    apply CDT.supported_memLp N U a hU hb _
      (motionAverage_measurable N (V n) (b n) (hE.1 n).1 t g hg).aestronglyMeasurable C
      (motionAverage_bound N (V n) (b n) t g C hC hgC)
    exact motionAverage_inner_zero_outside hE g t n
  have hf : MemLp (motionAverage N U a t g) 2 (ambientLaw N) := by
    exact CDT.supported_memLp N U a hU hb _
      (motionAverage_measurable N U a hU t g hg).aestronglyMeasurable C
      (motionAverage_bound N U a t g C hC hgC)
      (motionAverage_zero_outside N U a t g)
  refine ⟨hF, hf, ?_⟩
  exact supported_toLp_tendsto (F2OP008.containerAllowed_isOpen N U a hU).measurableSet
    (F2OP008.containerAllowed_measure_lt_top N U a hb).ne hF hf C
    (fun n => motionAverage_bound N (V n) (b n) t g C hC hgC)
    (motionAverage_bound N U a t g C hC hgC)
    (motionAverage_inner_zero_outside hE g t)
    (motionAverage_zero_outside N U a t g)
    (Eventually.of_forall (motionAverage_inner_tendsto hE g hg C hC hgC t))

theorem smoothJet_inner_eventually {N : ℕ} {U : Set R3} {a : ℝ}
    {V : ℕ → Set R3} {b : ℕ → ℝ} (hE : InteriorExhaustion N U a V b)
    (u : ContainerJet N) (hu : u ∈ containerSmoothJets N U a) :
    ∀ᶠ n in atTop, u ∈ containerSmoothJets N (V n) (b n) := by
  obtain ⟨g, hg, hc, hs, hsym, hglp, hgrad, he⟩ := hu
  filter_upwards [hE.2.2 (tsupport g) hc hs] with n hn
  exact ⟨g, hg, hc, hn, hsym, hglp, hgrad, he⟩

theorem smoothJet_scalar_mem {N : ℕ} {U : Set R3} {a : ℝ}
    (u : ContainerJet N) (hu : u ∈ containerSmoothJets N U a) :
    scalar u ∈ containerSpace N U a :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, subset_closure hu, rfl⟩)

theorem smoothJet_innerTransition_tendsto {N : ℕ} {U : Set R3} {a : ℝ}
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    {V : ℕ → Set R3} {b : ℕ → ℝ} (hE : InteriorExhaustion N U a V b)
    (u : ContainerJet N) (hu : u ∈ containerSmoothJets N U a) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun n => innerTransition N (V n) (b n) (hE.1 n).1 (hE.1 n).2.1 t (scalar u))
      atTop (𝓝 (transition N U a hU hb t ⟨scalar u, smoothJet_scalar_mem u hu⟩ : ContainerL2 N)) := by
  have huE := smoothJet_inner_eventually hE u hu
  obtain ⟨g, hg, hc, hs, hsym, hglp, hgrad, rfl⟩ := hu
  obtain ⟨C, hC, hgC⟩ := (hc.isCompact_range hg.continuous).isBounded.exists_pos_norm_le
  have hbound (X : Ambient N) : ‖g X‖ ≤ C := hgC _ ⟨X, rfl⟩
  let : IsFiniteMeasureOnCompacts (ambientLaw N) := by unfold ambientLaw; infer_instance
  have hgi : Integrable g (ambientLaw N) := hg.continuous.integrable_of_hasCompactSupport hc
  obtain ⟨hF, hf, hlim⟩ := motionAverage_inner_L2_tendsto hU hb hE g
    hg.continuous.measurable C hC.le hbound t
  have he : hf.toLp _ = (transition N U a hU hb t
      ⟨scalar (makeJet (hglp.toLp g) (fun p => (hgrad p).toLp _)),
        smoothJet_scalar_mem _ ⟨g, hg, hc, hs, hsym, hglp, hgrad, rfl⟩⟩ : ContainerL2 N) := by
    apply Lp.ext
    exact hf.coeFn_toLp.trans (transition_ae_motionAverage N U a hU hb t ht g hgi
      hg.continuous.measurable C hC.le hbound hsym _ hglp.coeFn_toLp).symm
  rw [he] at hlim
  apply hlim.congr'
  filter_upwards [huE] with n hn
  let f : containerSpace N (V n) (b n) := ⟨_, smoothJet_scalar_mem _ hn⟩
  have hp : projectInput N (V n) (b n) (scalar
      (makeJet (hglp.toLp g) (fun p => (hgrad p).toLp _))) = f :=
    (containerSpace N (V n) (b n)).orthogonalProjectionOnto_mem_subspace_eq_self f
  change (hF n).toLp _ = (transition N (V n) (b n) (hE.1 n).1 (hE.1 n).2.1 t
    (projectInput N (V n) (b n) _) : ContainerL2 N)
  rw [hp]
  apply Lp.ext
  exact (hF n).coeFn_toLp.trans (transition_ae_motionAverage N (V n) (b n)
    (hE.1 n).1 (hE.1 n).2.1 t ht g hgi hg.continuous.measurable C hC.le hbound hsym
    f hglp.coeFn_toLp).symm

end SFLean.Full.W.FKW3
