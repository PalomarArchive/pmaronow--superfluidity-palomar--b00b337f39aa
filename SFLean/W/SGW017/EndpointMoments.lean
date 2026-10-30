module

public import SFLean.Full.Surgery.IntegrationNodes
public import SFLean.Proofs.Surgery.A9
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW017

open SFLean.SkeletonB SFLean.Full.Surgery

lemma measurable_countable_code {A B C : Type*} [MeasurableSpace A]
    [Countable B] [MeasurableSpace C] (code : A → B)
    (hcode : ∀ b, MeasurableSet {a | code a = b}) (f : B → C) :
    Measurable (fun a => f (code a)) := by
  have hc : @Measurable A B _ ⊤ code := @measurable_to_countable' B A ⊤ _ _ code hcode
  exact (@measurable_from_top B C _ f).comp hc

lemma measurable_moment_integrand (S : SurgeryModel) [Countable S.Cell]
    (henv : S.envMeas = ⊤)
    (hlist : ∀ l, MeasurableSet {Γ | S.router.skelCells Γ = l}) (ε c : ℝ) :
    Measurable (fun z : Finset S.Cell × (S.Skel × S.Skel) =>
      ENNReal.ofReal (Real.exp
        (ε * SFLean.Surgery.encounter S.geom S.cmp.R
          (S.router.skelCells z.2.1) (S.router.skelCells z.2.2) +
         c * SFLean.Surgery.Astar S.router S.cmp.Rc z.1 z.2.1 z.2.2))) := by
  let code := fun z : Finset S.Cell × (S.Skel × S.Skel) =>
    (z.1, (S.router.skelCells z.2.1, S.router.skelCells z.2.2))
  let router : SFLean.Surgery.RouteMap S.geom (List S.Cell) := ⟨fun _ _ => none, id⟩
  let f := fun z : Finset S.Cell × (List S.Cell × List S.Cell) =>
    ENNReal.ofReal (Real.exp
      (ε * SFLean.Surgery.encounter S.geom S.cmp.R z.2.1 z.2.2 +
       c * SFLean.Surgery.Astar router S.cmp.Rc z.1 z.2.1 z.2.2))
  change Measurable (fun z => f (code z))
  apply measurable_countable_code code _ f
  intro z
  have he : MeasurableSet ({z.1} : Set (Finset S.Cell)) := by
    rw [henv]
    trivial
  have h₁ := he.preimage (measurable_fst : Measurable
    (Prod.fst : Finset S.Cell × (S.Skel × S.Skel) → Finset S.Cell))
  have h₂ := (hlist z.2.1).preimage (measurable_fst.comp measurable_snd :
    Measurable (fun z : Finset S.Cell × (S.Skel × S.Skel) => z.2.1))
  have h₃ := (hlist z.2.2).preimage (measurable_snd.comp measurable_snd :
    Measurable (fun z : Finset S.Cell × (S.Skel × S.Skel) => z.2.2))
  convert h₁.inter (h₂.inter h₃) using 1
  ext z'
  simp [code, Prod.ext_iff]

lemma cfin_nonneg (S : SurgeryModel) [Countable S.Cell] (r : RouteConstants) (K : ℕ)
    (henv : S.envMeas = ⊤)
    (hlist : ∀ l, MeasurableSet {Γ | S.router.skelCells Γ = l})
    (hprob : IsProbabilityMeasure S.skelLaw)
    (hκ : 0 < r.κ) (hpenv : ∀ c ≥ 0, 0 < r.penv c)
    (hK : 0 < K) (h5d : H5d S r K) (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ r.Cfin c := by
  let := hprob
  have hp : Prescribed S (Measure.dirac (∅ : Finset S.Cell)) 0 := by
    constructor
    · have he : MeasurableSet {V : Finset S.Cell | V ⊆ S.active} := by
        rw [henv]
        trivial
      rw [ae_dirac_iff he]
      exact Finset.empty_subset _
    · intro F
      have he : MeasurableSet {V : Finset S.Cell | F ⊆ V} := by
        rw [henv]
        trivial
      rw [Measure.dirac_apply' _ he]
      by_cases hF : F = ∅
      · simp [hF]
      · simp [Finset.subset_empty, hF, Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hF)]
  have hb := h5d c hc 0 (by constructor <;> norm_num) (hpenv c hc).le
    0 ⟨le_rfl, by positivity⟩ (Measure.dirac (∅ : Finset S.Cell))
    (by infer_instance) hp
  have hmoment : (∫⁻ z : Finset S.Cell × (S.Skel × S.Skel),
      ENNReal.ofReal (Real.exp
        (0 * SFLean.Surgery.encounter S.geom S.cmp.R
          (S.router.skelCells z.2.1) (S.router.skelCells z.2.2) +
         c * SFLean.Surgery.Astar S.router S.cmp.Rc z.1 z.2.1 z.2.2))
      ∂((Measure.dirac (∅ : Finset S.Cell)).prod (S.skelLaw.prod S.skelLaw))) = 1 := by
    rw [Measure.dirac_prod, lintegral_map
      (measurable_moment_integrand S henv hlist 0 c) measurable_prodMk_left]
    simp [SFLean.Surgery.Astar]
  rw [hmoment] at hb
  have hreal : (1 : ℝ) ≤ 1 + r.Cfin c / K := by
    exact ENNReal.one_le_ofReal.mp hb
  have hdiv : 0 ≤ r.Cfin c / (K : ℝ) := by linarith
  exact (div_nonneg_iff.mp hdiv).elim And.left
    (fun h => False.elim ((by exact_mod_cast hK : (0 : ℝ) < K).not_ge h.2))

theorem EndpointMomentsStatement_holds (S : SurgeryModel) :
    SFLean.Full.Surgery.EndpointMomentsStatement S := by
  intro htransfer hcorrect r K p px lam εmax crec hch hinput
  have hpos := hcorrect r K p px lam εmax crec hch hinput
  rcases hinput with ⟨hm, han, h4, h4p, h5, hgood, hcon, hn⟩
  rcases h5 with ⟨hG, hC, henv, hprob, hκ, hp0, hpenv, hR, hRc, hRoute, hList,
    hbad, hvuln, h5a, h5c, h5d⟩
  rcases hn with ⟨hK, hK0, hp, hpx, hlam, hM, hε, hεκ, hrec, hpmin, hpxenv, heps, hη⟩
  let := hC
  have hd := (h5d hK0 hK).2
  have hc2 : 0 ≤ 2 * crec := by linarith [hpos.1]
  have hcCross := hpos.2.2.2.2
  have hbound : ∀ (V : S.X → Finset S.Cell), Measurable V →
      (∀ x, V x ⊆ S.active) → ∀ (p ε c : ℝ), p ∈ Set.Icc (0 : ℝ) 1 →
      p ≤ r.penv c → 0 ≤ c → ε ∈ Set.Icc (0 : ℝ) (r.κ / 2) →
      (∀ F : Finset S.Cell, S.μ {x | F ⊆ V x} ≤ ENNReal.ofReal (p ^ F.card)) →
      environmentMoment S V ε c ≤ ENNReal.ofReal (1 + r.Cfin c / K) := by
    intro V hV hactive p ε c hp hpc hc hε hrare
    obtain ⟨hprescribed, hprobV, hprod⟩ := htransfer hm V hV hactive p hrare
    unfold environmentMoment
    rw [hprod _ (measurable_moment_integrand S henv hList ε c)]
    exact hd c hc p hp hpc ε hε (S.μ.map V) hprobV hprescribed
  have hrows : ∀ E, (S.rows E).Λact = S.active := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hr, _⟩ := hm
    exact fun E => (hr E).1
  have hvactive : ∀ a x, S.vulnerable a x ⊆ S.active := by
    intro a x v hv
    rw [← hrows (S.exposed x)]
    exact (Finset.mem_filter.mp hv).1
  have hbactive : ∀ a x, S.bad a x ⊆ S.active := by
    intro a x v hv
    rw [← hrows (S.exposed x)]
    exact (Finset.mem_filter.mp hv).1
  refine ⟨cfin_nonneg S r K henv hList hprob hκ hpenv hK hd _ hc2,
    cfin_nonneg S r K henv hList hprob hκ hpenv hK hd _ hcCross, ?_, ?_⟩
  · intro a ha
    exact hbound (S.vulnerable a) (hvuln a) (hvactive a) p (2 * εmax) (2 * crec)
      hp (hpmin.trans (min_le_right _ _)) hc2 ⟨by positivity, by linarith⟩ (h4 a ha)
  · intro a ha b hb hab
    have hUnion : Measurable (fun x => S.bad a x ∪ S.bad b x) := by
      apply measurable_countable_code (fun x => (S.bad a x, S.bad b x)) _
        (fun z : Finset S.Cell × Finset S.Cell => z.1 ∪ z.2)
      intro z
      have he₁ : MeasurableSet ({z.1} : Set (Finset S.Cell)) := by
        rw [henv]
        trivial
      have he₂ : MeasurableSet ({z.2} : Set (Finset S.Cell)) := by
        rw [henv]
        trivial
      convert ((hbad a) he₁).inter ((hbad b) he₂) using 1
      ext x
      simp [Prod.ext_iff]
    apply hbound (fun x => S.bad a x ∪ S.bad b x) hUnion
      (fun x => Finset.union_subset (hbactive a x) (hbactive b x))
      px (SFLean.Surgery.thetaCross r.κ r.Cch) (SFLean.Surgery.cCross r.κ r.Cch)
      hpx hpxenv hcCross
    · exact ⟨hpos.2.2.2.1.1.le, min_le_left _ _⟩
    · intro F
      apply le_trans (measure_mono ?_) (h4p a ha b hb hab F)
      intro x hx
      exact hx.trans (Finset.union_subset_union
        (SFLean.Surgery.a9_bad_subset_vuln _ _ _) (SFLean.Surgery.a9_bad_subset_vuln _ _ _))

end SFLean.Full.W.SGW017
