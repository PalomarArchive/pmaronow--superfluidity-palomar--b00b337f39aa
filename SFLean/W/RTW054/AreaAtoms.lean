module

public import SFLean.W.RTW054.ProductFloor

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW054

open SFLean.Full.Routes

theorem noiseLaw_probability : IsProbabilityMeasure noiseLaw := by
  change IsProbabilityMeasure OAI.HardSphere.DyadicSkeleton.law
  infer_instance

theorem uniformFinite_probability {A : Type} [MeasurableSpace A] [Fintype A]
    [Nonempty A] : IsProbabilityMeasure (uniformFinite : Measure A) := by
  constructor
  simp only [uniformFinite, Measure.smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Fintype.card_ne_zero (α := A)))
    (ENNReal.natCast_ne_top _)

theorem areaLaw_probability (H : ℕ) : IsProbabilityMeasure (areaLaw H) := by
  let : IsProbabilityMeasure noiseLaw := noiseLaw_probability
  let : NeZero (H/2 - (H+2)/3 + 1) := ⟨by omega⟩
  let : IsProbabilityMeasure
      (uniformFinite : Measure (Fin 3 → Fin (H/2 - (H+2)/3 + 1))) := uniformFinite_probability
  unfold areaLaw
  infer_instance

theorem measurePreserving_moveRight
    {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun z : (A × B) × C => ((z.1.1,z.2),z.1.2))
      ((μ.prod ν).prod ρ) ((μ.prod ρ).prod ν) := by
  exact (MeasurePreserving.symm MeasurableEquiv.prodAssoc
    (measurePreserving_prodAssoc μ ρ ν)).comp
    (((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := ν) (ν := ρ))).comp
      (measurePreserving_prodAssoc μ ν ρ))

theorem measurePreserving_exchangeInner
    {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C)
    [SFinite μ] [SFinite ν] [SFinite ρ] :
    MeasurePreserving (fun z : A × (B × C) => ((z.1,z.2.2),z.2.1))
      (μ.prod (ν.prod ρ)) ((μ.prod ρ).prod ν) := by
  exact (measurePreserving_moveRight μ ν ρ).comp
    (MeasurePreserving.symm MeasurableEquiv.prodAssoc (measurePreserving_prodAssoc μ ν ρ))

abbrev AreaAux (H : ℕ) :=
  ((Fin 3 → Fin (H/2 - (H+2)/3 + 1)) × (Fin 3 → Noise)) × AreaSeed H

def areaAuxLaw (H : ℕ) : Measure (AreaAux H) :=
  (uniformFinite.prod (Measure.pi fun _ : Fin 3 => noiseLaw)).prod (areaLaw H)

def splitArea (H : ℕ) (b : Fin 4) (z : AreaSeed H × AreaSeed H) : AreaAux H × Noise :=
  (((z.1.1, fun j => z.1.2 (b.succAbove j)),z.2),z.1.2 b)

theorem splitArea_preserving (H : ℕ) (b : Fin 4) :
    MeasurePreserving (splitArea H b) ((areaLaw H).prod (areaLaw H))
      ((areaAuxLaw H).prod noiseLaw) := by
  let : IsProbabilityMeasure noiseLaw := noiseLaw_probability
  let : IsProbabilityMeasure (areaLaw H) := areaLaw_probability H
  let : NeZero (H/2 - (H+2)/3 + 1) := ⟨by omega⟩
  let : IsProbabilityMeasure
      (uniformFinite : Measure (Fin 3 → Fin (H/2 - (H+2)/3 + 1))) := uniformFinite_probability
  let ρ : Measure (Fin 3 → Fin (H/2 - (H+2)/3 + 1)) := uniformFinite
  let σ : Measure (Fin 3 → Noise) := Measure.pi fun _ => noiseLaw
  have hpi := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => noiseLaw) b
  have h1 := ((MeasurePreserving.id ρ).prod hpi).prod (MeasurePreserving.id (areaLaw H))
  have h2 := (measurePreserving_exchangeInner ρ noiseLaw σ).prod
    (MeasurePreserving.id (areaLaw H))
  have h3 := measurePreserving_moveRight (ρ.prod σ) noiseLaw (areaLaw H)
  exact h3.comp (h2.comp h1)

theorem areaPast_le (H R Rc : ℕ) (x : Vertex) (u : ℕ) :
    (areaTests H R Rc x).past u ≤
      (inferInstance : MeasurableSpace (AreaSeed H × AreaSeed H)) := by
  apply sup_le
  · exact ((measurable_fst.fst).prodMk measurable_snd).comap_le
  · refine iSup_le fun b => ?_
    exact (MeasurableSpace.comap_mono (revealed_le u)).trans
      (((measurable_pi_apply b).comp measurable_fst.snd).comap_le)

theorem areaPast_mono (H R Rc : ℕ) (x : Vertex) : Monotone (areaTests H R Rc x).past := by
  intro u v huv
  apply sup_le_sup le_rfl
  exact iSup_mono fun _ => MeasurableSpace.comap_mono (revealed_mono huv)

theorem areaPast_split_le (H R Rc : ℕ) (x : Vertex) (u : ℕ) (b : Fin 4) :
    (areaTests H R Rc x).past u ≤
      MeasurableSpace.comap (splitArea H b) (productPast inferInstance u) := by
  let G := productPast (inferInstance : MeasurableSpace (AreaAux H)) u
  have hsplit : @Measurable (AreaSeed H × AreaSeed H) (AreaAux H × Noise)
      (MeasurableSpace.comap (splitArea H b) G) G (splitArea H b) :=
    Measurable.of_comap_le le_rfl
  have hfst : @Measurable (AreaAux H × Noise) (AreaAux H) G inferInstance Prod.fst :=
    Measurable.of_comap_le le_sup_left
  have hsnd : @Measurable (AreaAux H × Noise) Noise G (revealed u) Prod.snd :=
    Measurable.of_comap_le le_sup_right
  apply sup_le
  · exact ((hfst.fst.fst.prodMk hfst.snd).comp hsplit).comap_le
  · refine iSup_le fun c => ?_
    by_cases hcb : c = b
    · subst c
      exact (hsnd.comp hsplit).comap_le
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hcb
      have hj := ((measurable_pi_apply j).comp hfst.fst.snd).comp hsplit
      exact (MeasurableSpace.comap_mono (revealed_le u)).trans hj.comap_le

theorem area_conditional_floor (H R Rc : ℕ) (x : Vertex) (u k : ℕ) (hk : 0 < k)
    (b : Fin 4) (w : Fin 2 → ℤ) :
    ∀ᵐ z ∂(areaLaw H).prod (areaLaw H), condExp ((areaTests H R Rc x).past u)
      ((areaLaw H).prod (areaLaw H))
      (fun y => if (fun j => ⌊position (y.1.2 b) j (u+k) / 8⌋) = w then (1 : ℝ) else 0) z ≤
        (1024 / cvel^2) * (k : ℝ)^(-(3 : ℝ)/2) := by
  let : IsProbabilityMeasure noiseLaw := noiseLaw_probability
  let : IsProbabilityMeasure (areaLaw H) := areaLaw_probability H
  let : NeZero (H/2 - (H+2)/3 + 1) := ⟨by omega⟩
  let : IsProbabilityMeasure
      (uniformFinite : Measure (Fin 3 → Fin (H/2 - (H+2)/3 + 1))) := uniformFinite_probability
  let : IsProbabilityMeasure (areaAuxLaw H) := by unfold areaAuxLaw; infer_instance
  apply conditional_map_bound (splitArea_preserving H b) (areaPast_split_le H R Rc x u b)
    (productPast_le u)
    (Measurable.ite
      (((floor_position_measurable (u+k)).comp measurable_snd) (measurableSet_singleton w))
      (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ))))
    (fun z => by split_ifs <;> norm_num) (fun z => by split_ifs <;> norm_num)
    (by positivity) (conditional_prod_floor (areaAuxLaw H) u k hk w)

theorem folded_time (n v s : ℕ) (hv : v ≤ n/2)
    (hs : s ∈ ({v,n-v} : Finset ℕ)) : min s (n-s) = v := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> omega

theorem perturb_unfolded (n v s : ℕ) (hv : v ≤ n/2)
    (hs : s ∈ ({v,n-v} : Finset ℕ)) (ω : Noise) (j : Fin 2) :
    perturb n ω j s = ⌊position ω j v / 8⌋ := by
  rw [perturb, folded_time n v s hv hs]

theorem area_conditional_weighted_test (H R Rc : ℕ) (x : Vertex)
    (u v : ℕ) (huv : u < v) (b : Fin 4)
    (a : (Fin 2 → ℤ) → (AreaSeed H × AreaSeed H) → ℝ)
    (ha : ∀ w, Measurable[(areaTests H R Rc x).past u] (a w))
    (hpos : ∀ w z, 0 ≤ a w z) (C : ℝ)
    (hsum : ∀ z, Summable (fun w => a w z) ∧ (∑' w, a w z) ≤ C) :
    ∀ᵐ z ∂(areaLaw H).prod (areaLaw H), condExp ((areaTests H R Rc x).past u)
      ((areaLaw H).prod (areaLaw H))
      (fun y => a (fun j => ⌊position (y.1.2 b) j v / 8⌋) y) z ≤
        ((1024 / cvel^2) * ((v-u : ℕ) : ℝ)^(-(3 : ℝ)/2)) * C := by
  let : IsProbabilityMeasure (areaLaw H) := areaLaw_probability H
  apply condExp_countable_test (areaPast_le H R Rc x u)
    ((floor_position_measurable v).comp
      ((measurable_pi_apply b).comp measurable_fst.snd))
    a ha hpos C _ (by positivity) hsum
  intro w
  convert area_conditional_floor H R Rc x u (v-u) (by omega) b w using 1
  simp only [Nat.add_sub_of_le huv.le, Function.comp_def]
  funext z
  congr 2
  funext y
  split_ifs <;> rfl

end SFLean.Full.W.RTW054
