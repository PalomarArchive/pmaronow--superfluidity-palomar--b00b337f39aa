module

-- Reused proof work from RTW053.
public import SFLean.Full.Routes.NominalNodes
public import SFLean.Full.Routes.DonorProofs
public import SFLean.Full.Routes.GeneralDyadic
public import Mathlib.Probability.Independence.Basic

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.Routes.Fix.Reuse.RTW053

open SFLean.Full.Routes

theorem uniformFinite_probability {A : Type} [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A] :
    IsProbabilityMeasure (uniformFinite (A := A)) := by
  exact ⟨by simpa [uniformFinite] using
    (ENNReal.inv_mul_cancel
      (show (Fintype.card A : ℝ≥0∞) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _))⟩

theorem windingLaw_probability (K : ℕ) (hK : 0 < K) :
    IsProbabilityMeasure (windingLaw K) := by
  let : NeZero K := ⟨ne_of_gt hK⟩
  let : IsProbabilityMeasure (uniformFinite (A := Fin K × Fin K)) :=
    uniformFinite_probability
  let : IsProbabilityMeasure noiseLaw := noiseLaw_proved.1
  exact inferInstanceAs (IsProbabilityMeasure (uniformFinite.prod noiseLaw))

theorem revealed_le (u : ℕ) : revealed u ≤ (inferInstance : MeasurableSpace Noise) := by
  refine iSup_le fun q => iSup_le fun _ => ?_
  exact measurable_pi_apply q |>.comap_le

theorem windingPast_le (K R Rc u : ℕ) :
    (windingTests K R Rc).past u ≤
      (inferInstance : MeasurableSpace (WindingSeed K × WindingSeed K)) := by
  apply sup_le
  · exact (measurable_fst.fst.prodMk measurable_snd).comap_le
  · exact (MeasurableSpace.comap_mono (revealed_le u)).trans measurable_fst.snd.comap_le

theorem windingPast_mono (K R Rc : ℕ) : Monotone (windingTests K R Rc).past := by
  intro u v huv
  apply sup_le_sup_left
  apply MeasurableSpace.comap_mono
  refine iSup_le fun q => iSup_le fun hq => ?_
  exact le_iSup_of_le q (le_iSup_of_le (lt_of_lt_of_le hq huv) le_rfl)

theorem folded_time (K v : ℕ) (hv : v ≤ K / 2) :
    min v (K-v) = v ∧ min (K-v) (K-(K-v)) = v := by
  omega

theorem measurable_windingBase (K s : ℕ) :
    Measurable (fun ω : WindingSeed K => windingBase K ω s) := by
  have hp (j : Fin 2) : Measurable (fun ω : WindingSeed K =>
      ⌊position ω.2 j (min s (K-s))⌋) :=
    ((OAI.HardSphere.DyadicSkeleton.measurable_position j _).comp measurable_snd).floor
  exact (measurable_of_countable (fun p : (Fin K × Fin K) × (ℤ × ℤ) =>
    ofInt ![(s : ℤ), (p.1.1.val : ℤ)+p.2.1, (p.1.2.val : ℤ)+p.2.2])).comp
      (measurable_fst.prodMk ((hp 0).prodMk (hp 1)))

theorem measurable_winding (K : ℕ) :
    @Measurable (WindingSeed K) (List (Cell K)) inferInstance ⊤ (winding K) := by
  have href (s : ℕ) : @Measurable (WindingSeed K) (List Vertex) inferInstance ⊤
      (fun ω : WindingSeed K =>
      (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast) :=
    (@measurable_of_countable (Vertex × Vertex) (List Vertex) inferInstance ⊤ _ _
      (fun p : Vertex × Vertex => (refine p.1 p.2).dropLast)).comp
      ((measurable_windingBase K s).prodMk (measurable_windingBase K (s+1)))
  have hflat (l : List ℕ) : @Measurable (WindingSeed K) (List Vertex) inferInstance ⊤
      (fun ω : WindingSeed K =>
      l.flatMap (fun s => (refine (windingBase K ω s) (windingBase K ω (s+1))).dropLast)) := by
    induction l with
    | nil => exact measurable_const
    | cons s l ih =>
      exact (@measurable_of_countable (List Vertex × List Vertex) (List Vertex)
        (MeasurableSpace.prod ⊤ ⊤) ⊤ _ _ (fun p => p.1 ++ p.2)).comp
        ((href s).prodMk ih)
  have hlift : @Measurable (WindingSeed K) (List Vertex) inferInstance ⊤ (windingLift K) := by
    exact (@measurable_of_countable (List Vertex × Vertex) (List Vertex)
      (MeasurableSpace.prod ⊤ inferInstance) ⊤ _ _ (fun p => p.1 ++ [p.2])).comp
      ((hflat (List.range K)).prodMk (measurable_windingBase K K))
  exact (@measurable_of_countable (List Vertex) (List (Cell K)) ⊤ ⊤ _ _
    (fun P => P.dropLast.map (project K))).comp hlift

theorem measurable_hard_seed (K R : ℕ) (x : Cell K) :
    Measurable (fun ω : WindingSeed K => hardTest R (winding K ω) x) := by
  exact (@measurable_of_countable (List (Cell K)) ℝ ⊤ inferInstance _ _
    (fun P => hardTest R P x)).comp (measurable_winding K)

theorem measurable_soft_seed (K Rc : ℕ) (x : Cell K) :
    Measurable (fun ω : WindingSeed K => softTest Rc (winding K ω) x) := by
  exact (@measurable_of_countable (List (Cell K)) ℝ ⊤ inferInstance _ _
    (fun P => softTest Rc P x)).comp (measurable_winding K)

theorem winding_aux_measurable (K R Rc u : ℕ) :
    Measurable[(windingTests K R Rc).past u]
      (fun z : WindingSeed K × WindingSeed K => (z.1.1,z.2)) := by
  exact measurable_iff_comap_le.mpr le_sup_left

theorem winding_opponent_measurable (K R Rc u : ℕ) :
    Measurable[(windingTests K R Rc).past u]
      (fun z : WindingSeed K × WindingSeed K => z.2) := by
  have h : Measurable (Prod.snd : (Fin K × Fin K) × WindingSeed K → WindingSeed K) :=
    measurable_snd
  exact h.comp (winding_aux_measurable K R Rc u)

theorem winding_root_measurable (K R Rc u : ℕ) :
    Measurable[(windingTests K R Rc).past u]
      (fun z : WindingSeed K × WindingSeed K => z.1.1) := by
  have h : Measurable (Prod.fst : (Fin K × Fin K) × WindingSeed K → Fin K × Fin K) :=
    measurable_fst
  exact h.comp (winding_aux_measurable K R Rc u)

theorem auxiliary_noiseContext {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (ν : Measure A) (τ : Measure B) [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] :
    noiseContext ((ν.prod noiseLaw).prod τ)
      (fun z : (A × Noise) × B => z.1.2)
      (MeasurableSpace.comap (fun z : (A × Noise) × B => (z.1.1,z.2)) inferInstance) := by
  let : IsProbabilityMeasure noiseLaw := noiseLaw_proved.1
  have hperm : MeasurePreserving (fun z : (A × Noise) × B => ((z.1.1,z.2),z.1.2))
      ((ν.prod noiseLaw).prod τ) ((ν.prod τ).prod noiseLaw) :=
    (Measure.measurePreserving_swap (μ := noiseLaw) (ν := ν.prod τ)).comp
      ((measurePreserving_prodAssoc noiseLaw ν τ).comp
        ((Measure.measurePreserving_swap (μ := ν) (ν := noiseLaw)).prod
          (MeasurePreserving.id τ)))
  refine ⟨inferInstance, measurable_fst.snd, ?_,
    (measurable_fst.fst.prodMk measurable_snd).comap_le, ?_⟩
  · change Measure.map ((Prod.snd : A × Noise → Noise) ∘ Prod.fst) _ = _
    rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod]
    simp only [measure_univ, one_smul, Measure.map_snd_prod]
  · intro S hS E hE
    obtain ⟨D,hD,rfl⟩ := hS
    have hrect (E : Set Noise) (hE : MeasurableSet E) :
        ((ν.prod noiseLaw).prod τ)
          ((fun z : (A × Noise) × B => (z.1.1,z.2)) ⁻¹' D ∩
            (fun z : (A × Noise) × B => z.1.2) ⁻¹' E) =
          (ν.prod τ) D * noiseLaw E := by
      rw [← Measure.prod_prod, ← hperm.map_eq,
        Measure.map_apply hperm.measurable (hD.prod hE)]
      rfl
    have hmass : ((ν.prod noiseLaw).prod τ)
        ((fun z : (A × Noise) × B => (z.1.1,z.2)) ⁻¹' D) = (ν.prod τ) D := by
      simpa using hrect Set.univ MeasurableSet.univ
    rw [hrect E hE, hmass]

theorem winding_noiseContext (K : ℕ) (hK : 0 < K) :
    noiseContext ((windingLaw K).prod (windingLaw K))
      (fun z : WindingSeed K × WindingSeed K => z.1.2)
      (MeasurableSpace.comap
        (fun z : WindingSeed K × WindingSeed K => (z.1.1,z.2)) inferInstance) := by
  let : NeZero K := ⟨ne_of_gt hK⟩
  let : IsProbabilityMeasure (uniformFinite (A := Fin K × Fin K)) :=
    uniformFinite_probability
  let : IsProbabilityMeasure (windingLaw K) := windingLaw_probability K hK
  exact auxiliary_noiseContext uniformFinite (windingLaw K)

end SFLean.Full.Routes.Fix.Reuse.RTW053
