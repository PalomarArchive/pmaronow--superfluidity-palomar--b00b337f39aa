module

public import SFLean.Full.Routes.NominalNodes
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section
open MeasureTheory
open scoped ENNReal BigOperators Classical

namespace SFLean.Full.W.RTW056
open SFLean.Full.Routes

theorem revealed_mono {u v : ℕ} (h : u ≤ v) : revealed u ≤ revealed v := by
  refine iSup_le fun q => iSup_le fun hq => ?_
  exact le_iSup_of_le q (le_iSup_of_le (lt_of_lt_of_le hq h) le_rfl)

theorem revealed_le (u : ℕ) : revealed u ≤ (inferInstance : MeasurableSpace Noise) := by
  refine iSup_le fun q => iSup_le fun _ => ?_
  exact (measurable_pi_apply q).comap_le

theorem measurable_uniform_past {u i : ℕ} (hi : i < u) (j : Fin 2) (l : ℕ) :
    Measurable[revealed u] (fun ω : Noise => uniform ω j l (i / 2^l)) := by
  have hq : (i / 2^l) * 2^l < u :=
    lt_of_le_of_lt (Nat.div_mul_le_self i (2^l)) hi
  have he : Measurable[revealed u] (fun ω : Noise => ω (j,l,i / 2^l)) :=
    (comap_measurable _).mono
      (le_iSup_of_le (j,l,i / 2^l) (le_iSup_of_le hq le_rfl)) le_rfl
  exact (he.subtype_val.const_mul 2).sub_const 1

theorem measurable_position_past {u s : ℕ} (hs : s ≤ u) (j : Fin 2) :
    Measurable[revealed u] (fun ω : Noise => position ω j s) := by
  unfold position velocity
  refine Finset.measurable_sum _ fun i hi => ?_
  refine (@Measurable.tsum Noise ℝ ℕ (revealed u) _ _ _ _ _ _ _ _ _ _ _ _
    (fun l => ?_)).const_mul _
  exact (measurable_uniform_past (lt_of_lt_of_le (Finset.mem_range.mp hi) hs) j l).const_mul _

theorem measurable_position (j : Fin 2) (s : ℕ) :
    Measurable (fun ω : Noise => position ω j s) :=
  (measurable_position_past le_rfl j).mono (revealed_le s) le_rfl

theorem measurable_areaRoot (H : ℕ) (x : Vertex) : Measurable (areaRoot H x) := by
  exact (measurable_of_countable (fun r : Fin 3 → Fin (H/2 - (H+2)/3 + 1) =>
    ofInt fun i => intCoord x i + ((H+2)/3 : ℕ) + (r i).val)).comp measurable_fst

theorem measurable_areaBase_comp {Ω : Type*} [m : MeasurableSpace Ω]
    (H : ℕ) (b : Fin 4) (s : ℕ) (f : Ω → AreaSeed H)
    (hp : ∀ j : Fin 2, Measurable (fun z => perturb (H/64) ((f z).2 b) j s)) :
    Measurable (fun z => areaBase H (f z) b s) := by
  have hg : Measurable (fun z =>
      (perturb (H/64) ((f z).2 b) 0 s, perturb (H/64) ((f z).2 b) 1 s)) :=
    (hp 0).prodMk (hp 1)
  exact (measurable_of_countable (fun p : ℤ × ℤ =>
    ofInt (if b = 0 then ![(s : ℤ), -2*(s : ℤ)+p.1, p.2] else
      if b = 1 then ![((H/64 : ℕ) : ℤ)+(s : ℤ),
        -2*((H/64 : ℕ) : ℤ)+2*(s : ℤ)+p.1, p.2] else
      if b = 2 then ![2*((H/64 : ℕ) : ℤ)-(s : ℤ), 2*(s : ℤ)+p.1, p.2] else
        ![((H/64 : ℕ) : ℤ)-(s : ℤ), 2*((H/64 : ℕ) : ℤ)-2*(s : ℤ)+p.1, p.2]))).comp hg

theorem measurable_areaBase (H : ℕ) (b : Fin 4) (s : ℕ) :
    Measurable (fun ω : AreaSeed H => areaBase H ω b s) := by
  refine measurable_areaBase_comp H b s id fun j => ?_
  have he : Measurable (fun ω : AreaSeed H => ω.2 b) :=
    (measurable_pi_apply b).comp measurable_snd
  exact (((measurable_position j (min s (H/64-s))).comp he).div_const 8).floor

theorem measurable_list_append {Ω A : Type*} [m : MeasurableSpace Ω] [Countable A]
    {f g : Ω → List A} (hf : Measurable[m, ⊤] f) (hg : Measurable[m, ⊤] g) :
    Measurable[m, ⊤] (fun z => f z ++ g z) := by
  exact (@measurable_of_countable (List A × List A) (List A) (MeasurableSpace.prod ⊤ ⊤) ⊤ _ _
    (fun p : List A × List A => p.1 ++ p.2)).comp
    (@Measurable.prodMk Ω m (List A) (List A) ⊤ ⊤ f g hf hg)

theorem measurable_list_singleton {Ω A : Type*} [m : MeasurableSpace Ω]
    [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A]
    {f : Ω → A} (hf : Measurable f) : Measurable[m, ⊤] (fun z => [f z]) :=
  (@measurable_of_countable A (List A) _ ⊤ _ _ (fun a : A => [a])).comp hf

theorem measurable_list_flatMap {Ω A I : Type*} [m : MeasurableSpace Ω] [Countable A]
    (L : List I) (f : I → Ω → List A)
    (hf : ∀ i ∈ L, Measurable[m, ⊤] (f i)) :
    Measurable[m, ⊤] (fun z => L.flatMap (fun i => f i z)) := by
  induction L with
  | nil => exact measurable_const
  | cons i L ih =>
    exact measurable_list_append (hf i (by simp))
      (ih (fun j hj => hf j (by simp [hj])))

theorem measurable_segment {Ω : Type*} [m : MeasurableSpace Ω]
    (n : ℕ) (f : ℕ → Ω → Vertex) (hf : ∀ s, Measurable (f s)) :
    Measurable[m, ⊤] (fun z => segment n (fun s => f s z)) := by
  refine measurable_list_append ?_ (measurable_list_singleton (hf n))
  refine measurable_list_flatMap (List.range n) _ fun s _ => ?_
  exact (@measurable_of_countable (Vertex × Vertex) (List Vertex) _ ⊤ _ _ (fun p =>
    (refine p.1 p.2).dropLast)).comp ((hf s).prodMk (hf (s+1)))

theorem measurable_polygon (H : ℕ) (x : Vertex) :
    Measurable[inferInstance, ⊤] (polygon H x) := by
  refine measurable_list_flatMap (List.finRange 4) _ fun b _ => ?_
  have hs := measurable_segment (H/64) (fun s (ω : AreaSeed H) => areaBase H ω b s)
    (measurable_areaBase H b)
  exact (@measurable_of_countable (Vertex × List Vertex) (List Vertex)
    (MeasurableSpace.prod inferInstance ⊤) ⊤ _ _
    (fun p : Vertex × List Vertex => (p.2.map (translate p.1)).dropLast)).comp
    (@Measurable.prodMk (AreaSeed H) _ Vertex (List Vertex) _ ⊤ _ _
      (measurable_areaRoot H x) hs)

theorem area_past_mono (H R Rc : ℕ) (x : Vertex) {u v : ℕ} (huv : u ≤ v) :
    (areaTests H R Rc x).past u ≤ (areaTests H R Rc x).past v := by
  exact sup_le_sup le_rfl (iSup_mono fun b =>
    MeasurableSpace.comap_mono (revealed_mono huv))

theorem area_past_le (H R Rc : ℕ) (x : Vertex) (u : ℕ) :
    (areaTests H R Rc x).past u ≤
      (inferInstance : MeasurableSpace (AreaSeed H × AreaSeed H)) := by
  refine sup_le ?_ (iSup_le fun b => ?_)
  · exact (measurable_fst.fst.prodMk measurable_snd).comap_le
  · exact (MeasurableSpace.comap_mono (revealed_le u)).trans
      (((measurable_pi_apply b).comp measurable_fst.snd).comap_le)

theorem measurable_area_sample (H R Rc : ℕ) (x : Vertex) (u : ℕ) (b : Fin 4)
    (s : ℕ) (hs : min s (H/64-s) ≤ u) :
    Measurable[(areaTests H R Rc x).past u]
      (fun z : AreaSeed H × AreaSeed H =>
        translate (areaRoot H x z.1) (areaBase H z.1 b s)) := by
  have hr : Measurable[(areaTests H R Rc x).past u]
      (fun z : AreaSeed H × AreaSeed H => (z.1.1,z.2)) :=
    (comap_measurable _).mono le_sup_left le_rfl
  have ha : Measurable[(areaTests H R Rc x).past u]
      (fun z : AreaSeed H × AreaSeed H => areaRoot H x z.1) :=
    (measurable_of_countable (fun r : Fin 3 → Fin (H/2 - (H+2)/3 + 1) =>
      ofInt fun i => intCoord x i + ((H+2)/3 : ℕ) + (r i).val)).comp hr.fst
  have hb : Measurable[(areaTests H R Rc x).past u]
      (fun z : AreaSeed H × AreaSeed H => areaBase H z.1 b s) := by
    refine @measurable_areaBase_comp (AreaSeed H × AreaSeed H)
      ((areaTests H R Rc x).past u) H b s Prod.fst fun j => ?_
    have he : Measurable[(areaTests H R Rc x).past u, revealed u]
        (fun z : AreaSeed H × AreaSeed H => z.1.2 b) :=
      (comap_measurable _).mono
        (le_sup_of_le_right (le_iSup (fun c : Fin 4 =>
          MeasurableSpace.comap (fun z : AreaSeed H × AreaSeed H => z.1.2 c)
            (revealed u)) b)) le_rfl
    have ht : Measurable[(areaTests H R Rc x).past u]
        (fun z : AreaSeed H × AreaSeed H => position (z.1.2 b) j (min s (H/64-s))) :=
      @Measurable.comp (AreaSeed H × AreaSeed H) Noise ℝ
        ((areaTests H R Rc x).past u) (revealed u) _ _ _
        (measurable_position_past hs j) he
    exact @Measurable.floor (AreaSeed H × AreaSeed H) ℝ
      ((areaTests H R Rc x).past u) _ _ _ _ _ _ _ _ (ht.div_const 8)
  exact (measurable_of_countable (fun p : Vertex × Vertex => translate p.1 p.2)).comp
    (ha.prodMk hb)

theorem reflected_time_le (n u s : ℕ) (hs : s ∈ ({u,n-u} : Finset ℕ)) :
    min s (n-s) ≤ u := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl <;> omega

theorem measurable_area_tests (H R Rc : ℕ) (x : Vertex) (u : ℕ) :
    Measurable[(areaTests H R Rc x).past u] ((areaTests H R Rc x).hard u) ∧
    Measurable[(areaTests H R Rc x).past u] ((areaTests H R Rc x).soft u) := by
  have hp : Measurable[(areaTests H R Rc x).past u, ⊤]
      (fun z : AreaSeed H × AreaSeed H => polygon H x z.2) := by
    have hr : Measurable[(areaTests H R Rc x).past u]
        (fun z : AreaSeed H × AreaSeed H => (z.1.1,z.2)) :=
      (comap_measurable _).mono le_sup_left le_rfl
    exact (measurable_polygon H x).comp hr.snd
  have ht (g : List Vertex → Vertex → ℝ) (b : Fin 4) (s : ℕ)
      (hs : s ∈ ({u,H/64-u} : Finset ℕ)) :
      Measurable[(areaTests H R Rc x).past u]
        (fun z : AreaSeed H × AreaSeed H =>
          g (polygon H x z.2) (translate (areaRoot H x z.1) (areaBase H z.1 b s))) := by
    exact (@measurable_of_countable (List Vertex × Vertex) ℝ
      (MeasurableSpace.prod ⊤ inferInstance) _ _ _
      (fun p => g p.1 p.2)).comp
      (@Measurable.prodMk (AreaSeed H × AreaSeed H) _ (List Vertex) Vertex ⊤ _ _ _ hp
        (measurable_area_sample H R Rc x u b s (reflected_time_le _ _ _ hs)))
  constructor
  · exact (Finset.measurable_sum _ fun b _ =>
      Finset.measurable_sum _ fun s hs => ht (hardTest (R+3)) b s hs).div_const _
  · exact (Finset.measurable_sum _ fun b _ =>
      Finset.measurable_sum _ fun s hs => ht (softTest Rc) b s hs).div_const _

theorem probability_uniformFinite (A : Type*) [MeasurableSpace A] [Fintype A]
    [MeasurableSingletonClass A] [Nonempty A] :
    IsProbabilityMeasure (uniformFinite (A := A)) := by
  constructor
  simp only [uniformFinite, Measure.smul_apply, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (by simp)

theorem probability_areaLaw (H : ℕ) : IsProbabilityMeasure (areaLaw H) := by
  have : Nonempty (Fin (H/2 - (H+2)/3 + 1)) := ⟨⟨0, by omega⟩⟩
  have : IsProbabilityMeasure (uniformFinite
      (A := Fin 3 → Fin (H/2 - (H+2)/3 + 1))) := probability_uniformFinite _
  have : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  unfold areaLaw
  infer_instance

end SFLean.Full.W.RTW056
