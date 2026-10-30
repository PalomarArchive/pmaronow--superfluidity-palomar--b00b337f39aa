module

public import SFLean.W.RESID408S.Approximation

@[expose] public section

noncomputable section

open Classical MeasureTheory Filter Set
open scoped Topology

namespace SFLean.Full.W.RESID408S

/-- Selection of one value from a function range gives a series with one nonzero term. -/
theorem hasSum_range_select
    {A E F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    (d : A → E) (v : E → F) (x : A) :
    HasSum (fun y : Set.range d => if d x = y.1 then v y.1 else 0) (v (d x)) := by
  classical
  let y0 : Set.range d := ⟨d x, ⟨x, rfl⟩⟩
  have h := hasSum_single (f := fun y : Set.range d =>
    if d x = y.1 then v y.1 else 0) y0 (fun y hy => by
      have hne : d x ≠ y.1 := by
        intro h
        apply hy
        exact Subtype.ext h.symm
      simp only [hne, ↓reduceIte])
  simpa only [y0, ↓reduceIte] using h

/-- A measurable 0/1 coefficient dictionary for any strongly measurable Banach-valued map. -/
theorem stronglyMeasurable_dictionary
    {A E : Type*} [MeasurableSpace A] [Nonempty A] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : A → E) (hf : StronglyMeasurable f) :
    ∃ (u : ℕ → E) (c : ℕ → A → ℂ), (∀ k, Measurable (c k)) ∧
      (∀ k x, c k x = 0 ∨ c k x = 1) ∧
      ∀ x, Summable (fun k => ‖c k x • u k‖) ∧
        (∑' k, c k x • u k) = f x := by
  classical
  obtain ⟨d, hdm, hdc, hdx⟩ := SFLean.Full.W.RESID408S.countable_increment_series f hf
  let I := Σ n, Set.range (d n)
  let a (i : I) : E := i.2.1
  let b (i : I) (x : A) : ℂ := if d i.1 x = i.2.1 then 1 else 0
  let t (i : I) (x : A) : E := if d i.1 x = i.2.1 then i.2.1 else 0
  have ht (i : I) (x : A) : b i x • a i = t i x := by
    simp only [b, a, t, ite_smul, one_smul, zero_smul]
  have hrows (n : ℕ) (x : A) :
      HasSum (fun y : Set.range (d n) => t ⟨n, y⟩ x) (d n x) := by
    exact SFLean.Full.W.RESID408S.hasSum_range_select (d n) id x
  have hnrows (n : ℕ) (x : A) :
      HasSum (fun y : Set.range (d n) => ‖t ⟨n, y⟩ x‖) ‖d n x‖ := by
    simpa only [t, apply_ite, norm_zero] using
      SFLean.Full.W.RESID408S.hasSum_range_select (d n) (fun v => ‖v‖) x
  have hnorm (x : A) : Summable (fun i : I => ‖t i x‖) := by
    apply (summable_sigma_of_nonneg (fun i : I => norm_nonneg (t i x))).2
    refine ⟨fun n => (hnrows n x).summable, ?_⟩
    simpa only [(fun n => (hnrows n x).tsum_eq)] using (hdx x).1
  have hsum (x : A) : HasSum (fun i : I => t i x) (f x) :=
    (hdx x).2.sigma_of_hasSum (fun n => hrows n x) (hnorm x).of_norm
  let : ∀ n, Countable (Set.range (d n)) := fun n => (hdc n).to_subtype
  let : Encodable I := Encodable.ofCountable I
  let x0 : A := Classical.choice ‹Nonempty A›
  let inject (n : ℕ) : I := ⟨n, ⟨d n x0, ⟨x0, rfl⟩⟩⟩
  let : Infinite I := Infinite.of_injective inject (by
    intro n m h
    exact congrArg Sigma.fst h)
  let : Denumerable I := Denumerable.ofEncodableOfInfinite I
  let e : ℕ ≃ I := (Denumerable.eqv I).symm
  refine ⟨fun k => a (e k), fun k => b (e k), ?_, ?_, ?_⟩
  · intro k
    exact measurable_const.ite
      ((hdm (e k).1) (measurableSet_singleton (e k).2.1)) measurable_const
  · intro k x
    dsimp [b]
    split_ifs <;> simp
  · intro x
    constructor
    · simpa only [ht, Function.comp_def] using e.summable_iff.2 (hnorm x)
    · simpa only [ht, Function.comp_def] using (e.hasSum_iff.2 (hsum x)).tsum_eq

end SFLean.Full.W.RESID408S

