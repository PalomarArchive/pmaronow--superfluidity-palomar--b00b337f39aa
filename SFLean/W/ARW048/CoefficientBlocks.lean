module

public import SFLean.Full.Area.SeriesNodes
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open SFLean.Full.Defs.Paths SFLean.Full.Area

namespace SFLean.Full.W.ARW048

theorem scalar_coordinates_independent :
    iIndepFun (fun p : Fin 3 × Index => fun ξ : Noise3 => ξ p.1 p.2) noise3Law := by
  unfold noise3Law noiseLaw
  rw [← Measure.infinitePi_eq_pi]
  exact iIndepFun_uncurry_infinitePi'
    (fun (_ : Fin 3) (_ : Index) => gaussianReal 0 1) (by intro i j; exact measurable_id)

theorem scalar_coordinate_law (i : Fin 3) (j : Index) :
    noise3Law.map (fun ξ => ξ i j) = gaussianReal 0 1 := by
  change (Measure.pi (fun _ : Fin 3 => noiseLaw)).map
    ((fun ω : Noise => ω j) ∘ (fun ξ : Noise3 => ξ i)) = _
  have hp : IsProbabilityMeasure noiseLaw := by unfold noiseLaw; infer_instance
  rw [← Measure.map_map (measurable_pi_apply j) (measurable_pi_apply i),
    (measurePreserving_eval (fun _ : Fin 3 => noiseLaw) i).map_eq]
  exact Measure.infinitePi_map_eval (fun _ : Index => gaussianReal 0 1) j

theorem independent_coordinate_blocks {ι A B Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {X : ι → Ω → E} (hX : ∀ i, Measurable (X i))
    (hi : iIndepFun X μ) (f : A → ι) (g : B → ι)
    (hfg : ∀ a b, f a ≠ g b) :
    IndepFun (fun ω a => X (f a) ω) (fun ω b => X (g b) ω) μ := by
  have hdis : Disjoint (Set.range f) (Set.range g) := by
    rw [Set.disjoint_left]
    rintro i ⟨a, rfl⟩ ⟨b, h⟩
    exact hfg a b h.symm
  have h := indep_iSup_of_disjoint (fun i => (hX i).comap_le)
    ((iIndepFun_iff_iIndep _ _ _).mp hi) hdis
  rw [IndepFun_iff_Indep, MeasurableSpace.comap_process_pi,
    MeasurableSpace.comap_process_pi]
  refine indep_of_indep_of_le h ?_ ?_
  · exact iSup_le fun a => le_iSup_of_le (f a)
      (le_iSup_of_le (Set.mem_range_self a) le_rfl)
  · exact iSup_le fun b => le_iSup_of_le (g b)
      (le_iSup_of_le (Set.mem_range_self b) le_rfl)

theorem measurable_head_coordinates (m : ℕ) : Measurable (headCoordinates m) := by
  unfold headCoordinates
  fun_prop

theorem measurable_detail_coordinates (m : ℕ) : Measurable (detailCoordinates m) := by
  unfold detailCoordinates coefficient
  fun_prop

theorem head_detail_independent (m : ℕ) :
    IndepFun (headCoordinates m) (detailCoordinates m) noise3Law := by
  have h := independent_coordinate_blocks
    (X := fun p : Fin 3 × Index => fun ξ : Noise3 => ξ p.1 p.2)
    (fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
    scalar_coordinates_independent
    (fun p : Head m => (p.1, p.2.val))
    (fun p : Fin (2^m) × Fin 3 => (p.2, Sum.inr ⟨m, p.1⟩)) (by
      rintro ⟨i, j, hj⟩ ⟨k, c⟩ heq
      have h : j = Sum.inr ⟨m, k⟩ := congrArg Prod.snd heq
      rw [h] at hj
      exact (Nat.lt_irrefl m) hj)
  exact h.comp measurable_id (by fun_prop : Measurable
    (fun d : (Fin (2^m) × Fin 3 → ℝ) => fun k => WithLp.toLp 2 (fun i => d (k,i))))

theorem regroup_gaussian_detail_law (m : ℕ) :
    (Measure.infinitePi (fun _ : Fin (2^m) × Fin 3 => gaussianReal 0 1)).map
      (fun x k => WithLp.toLp 2 (fun i => x (k,i))) = detailLaw m := by
  change (Measure.infinitePi (fun _ : Fin (2^m) × Fin 3 => gaussianReal 0 1)).map
    ((fun v : Fin (2^m) → Fin 3 → ℝ => fun k => WithLp.toLp 2 (v k)) ∘
      MeasurableEquiv.curry (Fin (2^m)) (Fin 3) ℝ) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.infinitePi_map_curry (fun (_ : Fin (2^m)) (_ : Fin 3) => gaussianReal 0 1)]
  simp_rw [Measure.infinitePi_eq_pi]
  exact Measure.pi_map_pi (fun _ => (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).aemeasurable)

theorem detail_coordinates_law (m : ℕ) :
    noise3Law.map (detailCoordinates m) = detailLaw m := by
  let f : Fin (2^m) × Fin 3 → Fin 3 × Index :=
    fun p => (p.2, Sum.inr ⟨m, p.1⟩)
  have hf : Function.Injective f := by
    intro p q h
    have hc : p.2 = q.2 := congrArg Prod.fst h
    have hk : p.1 = q.1 := by
      have hs := Sum.inr.inj (congrArg Prod.snd h)
      exact eq_of_heq (Sigma.mk.inj hs).2
    exact Prod.ext hk hc
  have hi := scalar_coordinates_independent.precomp hf
  have hmap := hi.map_fun_eq_infinitePi_map
    (X := fun p (ξ : Noise3) => ξ (f p).1 (f p).2) (by intro p; fun_prop)
  simp_rw [scalar_coordinate_law] at hmap
  change noise3Law.map ((fun d : Fin (2^m) × Fin 3 → ℝ =>
    fun k => WithLp.toLp 2 (fun i => d (k,i))) ∘
    (fun ξ p => ξ (f p).1 (f p).2)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), hmap]
  exact regroup_gaussian_detail_law m

theorem CoefficientBlocksStatement_holds : SFLean.Full.Area.CoefficientBlocksStatement := by
  intro m
  have hp := scalar_coordinates_independent.isProbabilityMeasure
  rw [(head_detail_independent m).map_prod_eq_prod_map_map
    (measurable_head_coordinates m).aemeasurable
    (measurable_detail_coordinates m).aemeasurable, detail_coordinates_law m]

end SFLean.Full.W.ARW048
