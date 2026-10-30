module

public import SFLean.Full.Thermal.Energy.AnalyticLeaves
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

noncomputable section
open Classical MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.THW009

open SFLean.Full.Thermal.Energy

variable {j : ℕ}

abbrev LawJet (μ : Measure (Config j)) := Lp ℂ 2 μ × (Direction j → Lp ℂ 2 μ)

def restrictJet (μ : Measure (Config j)) (s : Set (Config j)) :
    LawJet μ →L[ℂ] LawJet (μ.restrict s) :=
  let R := LpToLpRestrictCLM (Config j) ℂ ℂ μ 2 s
  (R.comp (ContinuousLinearMap.fst ℂ _ _)).prod
    (ContinuousLinearMap.pi (fun p : Direction j =>
      R.comp ((ContinuousLinearMap.proj p).comp (ContinuousLinearMap.snd ℂ _ _))))

lemma restrictScalar_toLp (μ : Measure (Config j)) (s : Set (Config j))
    (f : Config j → ℂ) (hf : MemLp f 2 μ) :
    LpToLpRestrictCLM (Config j) ℂ ℂ μ 2 s (hf.toLp f) = (hf.restrict s).toLp f := by
  apply Lp.ext
  exact (LpToLpRestrictCLM_coeFn ℂ s (hf.toLp f)).trans
    ((hf.coeFn_toLp.filter_mono ae_restrict_le).trans (hf.restrict s).coeFn_toLp.symm)

lemma restrictScalar_norm (μ : Measure (Config j)) (s : Set (Config j))
    (f : Config j → ℂ) (hf : MemLp f 2 μ) (hs : Function.support f ⊆ s) :
    ‖LpToLpRestrictCLM (Config j) ℂ ℂ μ 2 s (hf.toLp f)‖ = ‖hf.toLp f‖ := by
  rw [restrictScalar_toLp, Lp.norm_toLp, Lp.norm_toLp,
    eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable hs]

lemma restrictJet_toLp (μ : Measure (Config j)) (s : Set (Config j))
    (f : Config j → ℂ) (hf : MemLp f 2 μ)
    (hd : ∀ p, MemLp (derivative j f p) 2 μ) :
    restrictJet μ s (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) =
      ((hf.restrict s).toLp f, fun p => ((hd p).restrict s).toLp (derivative j f p)) := by
  apply Prod.ext
  · exact restrictScalar_toLp μ s f hf
  · funext p
    exact restrictScalar_toLp μ s (derivative j f p) (hd p)

lemma bounded_subset_cube (U : Set Point) (hU : Bornology.IsBounded U) :
    ∃ c : Point, ∃ l : ℝ, 0 < l ∧ U ⊆ cube c l := by
  obtain ⟨a, ha, hsub⟩ := hU.subset_ball_lt 0 (0 : Point)
  refine ⟨fun _ => -a, 2*a, by linarith, ?_⟩
  intro x hx b
  have hn : ‖x‖ < a := by simpa [Metric.mem_ball, dist_zero_right] using hsub hx
  have hb : |x b| < a := (norm_le_pi_norm x b).trans_lt hn
  constructor <;> dsimp <;> linarith [abs_le.mp hb.le]

def lawH1 (μ : Measure (Config j)) : Set (LawJet μ) :=
  closure {u | ∃ f : Config j → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f ∧
    ∃ hf : MemLp f 2 μ, ∃ hd : ∀ p, MemLp (derivative j f p) 2 μ,
      u = (hf.toLp f, fun p => (hd p).toLp (derivative j f p))}

lemma container_restrict_properties (U : Set Point) (r : ℝ) (j : ℕ)
    (c : Point) (l : ℝ) (hU : U ⊆ cube c l) :
    let μ := configLaw (.container U) j
    let s := Set.univ.pi (fun _ : Fin j => cube c l)
    ∀ u ∈ formDomain (.container U) r j univ false,
      restrictJet μ s u ∈ lawH1 (μ.restrict s) ∧
      ‖(restrictJet μ s u).1‖ = ‖u.1‖ ∧
      (∑ p : Direction j, ‖(restrictJet μ s u).2 p‖^2) = kinetic u := by
  let μ := configLaw (.container U) j
  let s := Set.univ.pi (fun _ : Fin j => cube c l)
  let R := restrictJet μ s
  have hclosed : IsClosed {u : Jet (.container U) j |
      R u ∈ lawH1 (μ.restrict s) ∧ ‖(R u).1‖ = ‖u.1‖ ∧
      (∑ p : Direction j, ‖(R u).2 p‖^2) = kinetic u} := by
    apply IsClosed.inter ((isClosed_closure).preimage R.continuous)
    apply IsClosed.inter
    · exact isClosed_eq R.continuous.fst.norm continuous_fst.norm
    · apply isClosed_eq
      · exact continuous_finsetSum _ (fun p _ =>
          ((continuous_apply p).comp R.continuous.snd).norm.pow 2)
      · exact continuous_finsetSum _ (fun p _ =>
          ((continuous_apply p).comp continuous_snd).norm.pow 2)
  apply closure_minimal _ hclosed
  rintro u ⟨f, hsmooth, _, _, hsupp, _, hf, hd, hu⟩
  subst u
  have hsf : tsupport f ⊆ s := by
    intro X hX i _
    exact hU ((hsupp hX).1 i).1
  have hfd (p : Direction j) : Function.support (derivative j f p) ⊆ s :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ _).trans hsf)
  change R (hf.toLp f, fun p => (hd p).toLp (derivative j f p)) ∈ lawH1 (μ.restrict s) ∧ _
  rw [show R = restrictJet μ s from rfl, restrictJet_toLp]
  refine ⟨subset_closure ⟨f, hsmooth, hf.restrict s, fun p => (hd p).restrict s, rfl⟩, ?_, ?_⟩
  · change ‖(hf.restrict s).toLp f‖ = ‖hf.toLp f‖
    rw [Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_restrict_eq_of_support_subset hf.aestronglyMeasurable ((subset_tsupport _).trans hsf)]
  · apply Finset.sum_congr rfl
    intro p _
    congr 1
    rw [Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_restrict_eq_of_support_subset (hd p).aestronglyMeasurable (hfd p)]

theorem ContainerRestrictionStatement_holds : SFLean.Full.Thermal.Energy.ContainerRestrictionStatement := by
  intro U _ hU r j
  obtain ⟨c, l, hl, hsub⟩ := bounded_subset_cube U hU
  refine ⟨c, l, hl, hsub, ?_⟩
  have hm : cubeLaw j c l = (configLaw (.container U) j).restrict
      (Set.univ.pi (fun _ : Fin j => cube c l)) := by
    let : SigmaFinite realLaw := by unfold realLaw; infer_instance
    let : SigmaFinite euclideanLaw := by unfold euclideanLaw; infer_instance
    exact (Measure.restrict_pi_pi _ _).symm
  have ht (ν : Measure (Config j))
      (hν : ν = (configLaw (.container U) j).restrict
        (Set.univ.pi (fun _ : Fin j => cube c l))) :
      ∃ R : Jet (.container U) j →L[ℂ] LawJet ν,
        ∀ u ∈ formDomain (.container U) r j univ false,
          R u ∈ lawH1 ν ∧ ‖(R u).1‖ = ‖u.1‖ ∧
          (∑ p : Direction j, ‖(R u).2 p‖^2) = kinetic u := by
    subst ν
    exact ⟨restrictJet _ _, container_restrict_properties U r j c l hsub⟩
  exact ht (cubeLaw j c l) hm

end SFLean.Full.W.THW009
