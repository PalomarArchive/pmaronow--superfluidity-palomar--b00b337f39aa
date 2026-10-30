module

public import SFLean.Full.Surgery.IntegrationNodes
public import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical

namespace SFLean.Full.W.SGW018
open SFLean.SkeletonB

lemma measurable_of_countable_fibers {A B Y : Type} [MeasurableSpace A]
    [MeasurableSpace Y] [Countable B] (f : A → B)
    (hf : ∀ b, MeasurableSet {x | f x = b}) (g : A → Y)
    (hg : ∀ x y, f x = f y → g x = g y) : Measurable g := by
  intro s _
  have heq : g ⁻¹' s =
      ⋃ b : {b : B // ∃ x, f x = b ∧ g x ∈ s}, {x | f x = b.1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro hx
      exact ⟨⟨f x, x, rfl, hx⟩, rfl⟩
    · rintro ⟨⟨b, y, hy, hys⟩, hx⟩
      rwa [hg y x (hy.trans hx.symm)] at hys
  rw [heq]
  exact MeasurableSet.iUnion (fun b => hf b.1)

def momentExponent (S : SurgeryModel) (V : S.X → Finset S.Cell) (ε c : ℝ)
    (z : S.X × (S.Skel × S.Skel)) : ℝ :=
  ε * SFLean.Surgery.encounter S.geom S.cmp.R
      (S.router.skelCells z.2.1) (S.router.skelCells z.2.2) +
    c * SFLean.Surgery.Astar S.router S.cmp.Rc (V z.1) z.2.1 z.2.2

lemma momentExponent_measurable (S : SurgeryModel) [Countable S.Cell]
    (henv : S.envMeas = ⊤)
    (hl : ∀ l : List S.Cell, MeasurableSet {Γ | S.router.skelCells Γ = l})
    (V : S.X → Finset S.Cell) (hV : Measurable V) (ε c : ℝ) :
    Measurable (momentExponent S V ε c) := by
  apply measurable_of_countable_fibers
    (fun z : S.X × (S.Skel × S.Skel) =>
      (V z.1, S.router.skelCells z.2.1, S.router.skelCells z.2.2))
  · rintro ⟨v, l, l'⟩
    have hv : MeasurableSet {z : S.X × (S.Skel × S.Skel) | V z.1 = v} := by
      have hs : MeasurableSet ({v} : Set (Finset S.Cell)) := by rw [henv]; trivial
      exact hs.preimage (hV.comp measurable_fst)
    simpa only [Prod.mk.injEq, Set.setOf_and, Function.comp_def, Set.preimage_setOf_eq] using
      hv.inter (((hl l).preimage (measurable_fst.comp measurable_snd)).inter
        ((hl l').preimage (measurable_snd.comp measurable_snd)))
  · intro x y h
    have hv := congrArg Prod.fst h
    have hl := congrArg (fun z => z.2.1) h
    have hr := congrArg (fun z => z.2.2) h
    dsimp only at hv hl hr
    unfold momentExponent
    rw [hv]
    simp only [SFLean.Surgery.Astar, hl, hr]

lemma momentExponent_nonneg (S : SurgeryModel) (V : S.X → Finset S.Cell)
    {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) (z : S.X × (S.Skel × S.Skel)) :
    0 ≤ momentExponent S V ε c z :=
  add_nonneg (mul_nonneg hε (Nat.cast_nonneg _)) (mul_nonneg hc (Nat.cast_nonneg _))

lemma lintegral_exp_sub_one {A : Type} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : A → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (f x) - 1) ∂μ) =
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ) - 1 := by
  simp_rw [ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_one]
  rw [lintegral_sub measurable_const (by simp)]
  · simp
  · exact Filter.Eventually.of_forall (fun x =>
      ENNReal.one_le_ofReal.mpr (Real.one_le_exp (hf x)))

lemma lintegral_disintegration_pair {X E G : Type} [MeasurableSpace X]
    [MeasurableSpace E] [MeasurableSpace G] (μ : Measure X) (ν : Measure E)
    (κ : Kernel E X) (p : Measure G) [SFinite p] (hκ : ν.bind κ = μ)
    (f : X × (G × G) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ e, ∫⁻ x, ∫⁻ a, ∫⁻ b, f (x, a, b) ∂p ∂p ∂κ e ∂ν) =
      ∫⁻ z, f z ∂(μ.prod (p.prod p)) := by
  have hsection : ∀ x, Measurable (fun z : G × G => f (x, z)) :=
    fun x => hf.comp (measurable_const.prodMk measurable_id)
  calc
    _ = ∫⁻ e, ∫⁻ x, ∫⁻ z, f (x, z) ∂(p.prod p) ∂κ e ∂ν := by
      apply lintegral_congr
      intro e
      apply lintegral_congr
      intro x
      exact (lintegral_prod _ (hsection x).aemeasurable).symm
    _ = ∫⁻ x, ∫⁻ z, f (x, z) ∂(p.prod p) ∂μ := by
      rw [← hκ]
      exact (Measure.lintegral_bind κ.aemeasurable
        hf.lintegral_prod_right'.aemeasurable).symm
    _ = _ := (lintegral_prod _ hf.aemeasurable).symm

end SFLean.Full.W.SGW018
