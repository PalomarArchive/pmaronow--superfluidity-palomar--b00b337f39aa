module

public import SFLean.W.SGW015.AcceptanceSign

@[expose] public section

/-! Theorem 7.14(2): transfer H4 to bad sets, apply H5(b), and average acceptance. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW015
open SFLean.SkeletonB

/-- The frozen acceptance implication, with its original three input nodes. -/
theorem AcceptanceBoundStatement_holds (S : SurgeryModel) :
    SFLean.Full.Surgery.AcceptanceBoundStatement S := by
  intro hmass htransfer hfixed r K p px lam εmax crec hinput
  rcases hinput with ⟨hmatching, hanalytic, h4, h4plus, h5, hgood, hcon, hn⟩
  rcases hmatching with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  have hmatching : S.MatchingLaws :=
    ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  rcases h5 with ⟨hG,hCount,henv,hprob,hk,hp0,hpenv,hR,hRc,hRoute,hList,
    hbad,hvuln,h5a,h5c,h5d⟩
  rcases hn with ⟨hK,hK0,hp,hpx,hlam,hMc,hε,hεk,hrec,hpmin,hpxenv,heps,hη⟩
  have := hν
  have := hμ
  have := hprob
  have := hCount
  have : DiscreteMeasurableSpace (Finset S.Cell) := ⟨fun s => by rw [henv]; trivial⟩
  obtain ⟨e⟩ := nonempty_of_isProbabilityMeasure S.ν
  have hacc : 0 ≤ r.Cacc := acceptance_constant_nonneg S r henv hp0
    (h5d hK0 hK).1 (fun e => (hrows e).1) h5a e
  have hrejection : MeasurableSet
      {z : Finset S.Cell × S.Skel | S.router.route z.1 z.2 = none} := by
    convert MeasurableSet.iUnion (fun B : Finset S.Cell =>
      (measurableSet_singleton B).prod (hRoute B none)) using 1
    ext z
    simp
  have hgroup : ∀ a ∈ Finset.Icc 1 S.m,
      (∫⁻ x, S.qGroup a x Set.univ ∂S.μ) =
        (S.μ.prod S.skelLaw) {z | S.router.route (S.bad a z.1) z.2 ≠ none} ∧
      ENNReal.ofReal (1-r.Cacc*p) ≤ ∫⁻ x, S.qGroup a x Set.univ ∂S.μ := by
    intro a ha
    have hmass_a := hmass hfixed hmatching hgood hcon hprob hRoute a ha
    refine ⟨hmass_a, ?_⟩
    have hprescribed : ∀ F : Finset S.Cell,
        S.μ {x | F ⊆ S.bad a x} ≤ ENNReal.ofReal (p ^ F.card) := by
      intro F
      apply le_trans (measure_mono ?_) (h4 a ha F)
      intro x hx
      exact Finset.Subset.trans hx (SFLean.Surgery.a9_bad_subset_vuln _ _ _)
    have hactive : ∀ x, S.bad a x ⊆ S.active := by
      intro x v hv
      have hv' := (Finset.mem_filter.mp hv).1
      exact (hrows (S.exposed x)).1 ▸ hv'
    obtain ⟨hpres, hprobβ, _⟩ :=
      htransfer hmatching (S.bad a) (hbad a) hactive p hprescribed
    have hreject := (h5d hK0 hK).1 (S.μ.map (S.bad a)) hprobβ p hp
      (hpmin.trans (min_le_left _ _)) hpres
    have hmapprod : (S.μ.map (S.bad a)).prod S.skelLaw =
        (S.μ.prod S.skelLaw).map (fun z => (S.bad a z.1, z.2)) := by
      simpa only [Measure.map_id, Prod.map_def, id_eq] using
        Measure.map_prod_map S.μ S.skelLaw (hbad a) measurable_id
    have hpair : Measurable (fun z : S.X × S.Skel => (S.bad a z.1, z.2)) :=
      ((hbad a).comp measurable_fst).prodMk measurable_snd
    rw [hmapprod, Measure.map_apply hpair hrejection] at hreject
    have hrejX : MeasurableSet
        {z : S.X × S.Skel | S.router.route (S.bad a z.1) z.2 = none} :=
      hrejection.preimage hpair
    rw [hmass_a]
    have hcompl : (S.μ.prod S.skelLaw)
        {z | S.router.route (S.bad a z.1) z.2 ≠ none} =
          1 - (S.μ.prod S.skelLaw) {z | S.router.route (S.bad a z.1) z.2 = none} := by
      exact prob_compl_eq_one_sub hrejX
    rw [hcompl, ENNReal.ofReal_sub _ (mul_nonneg hacc hp.1), ENNReal.ofReal_one]
    exact tsub_le_tsub_left hreject 1
  refine ⟨hgroup, ?_⟩
  have hmpos : (S.m : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hm))
  have havg : (∫⁻ x, S.averageAccepted x Set.univ ∂S.μ) =
      (S.m : ℝ≥0∞)⁻¹ * ∑ a ∈ Finset.Icc 1 S.m,
        ∫⁻ x, S.qGroup a x Set.univ ∂S.μ := by
    simp_rw [hcon.2.1]
    rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hmpos),
      lintegral_finsetSum _ (fun a _ => (S.qGroup a).measurable_coe MeasurableSet.univ)]
  rw [havg]
  calc
    ENNReal.ofReal (1-r.Cacc*p) = (S.m : ℝ≥0∞)⁻¹ *
        ∑ _a ∈ Finset.Icc 1 S.m, ENNReal.ofReal (1-r.Cacc*p) := by
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      rw [← mul_assoc, ENNReal.inv_mul_cancel hmpos (by simp), one_mul]
    _ ≤ _ := mul_le_mul_right (Finset.sum_le_sum (fun a ha => (hgroup a ha).2)) _

end SFLean.Full.W.SGW015
