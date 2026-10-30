module

public import SFLean.W.SLW010.TimeCoverage
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace SFLean.Full.W.SLW010
open SFLean.Full.Defs.Paths SFLean.Full.Slabs

theorem continuous_prefixCode {N J : ℕ} {X : Type} [TopologicalSpace X] (m : ℕ) :
    Continuous (fun p : Fin J → Slab N X =>
      (⟨prefixPermutation p m, (prefixPermutation p m).bijective⟩ : PermCode N)) := by
  classical
  let f (q : Fin J → PermCode N) : Equiv.Perm (Fin N) :=
    (List.range m).foldl (fun σ k => if hk : k < J then codeEquiv (q ⟨k, hk⟩) * σ else σ) 1
  have hf : Continuous (fun q => (⟨f q, (f q).bijective⟩ : PermCode N)) :=
    continuous_of_discreteTopology
  exact hf.comp (continuous_pi fun j => continuous_fst.comp (continuous_apply j))

theorem isClosed_joins {N : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (β δ : Duration) :
    IsClosed {z : Decomposed N X β δ × SlabPath N X | Joins β δ z.1.2 z.2} := by
  simp only [Joins, ofPred_forall]
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro u
  apply isClosed_iInter
  intro i
  apply isClosed_eq
  · fun_prop
  · have hp : Continuous (fun z : Decomposed N X β δ × SlabPath N X =>
        (prefixPermutation z.1.2 j.val i : Fin N)) :=
      (continuous_apply i).comp
        (continuous_subtype_val.comp ((continuous_prefixCode j.val).comp (by fun_prop)))
    have heval : Continuous (fun z : (Fin N → X) × Fin N => z.1 z.2) :=
      continuous_prod_of_discrete_right.2 fun i => continuous_apply i
    exact heval.comp
      ((by fun_prop : Continuous (fun z : Decomposed N X β δ × SlabPath N X =>
        (z.1.2 j).2 u)).prodMk hp)

theorem measurable_catPath {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    (G : Gas N X) (β δ : Duration) (hle : δ.val ≤ β.val)
    [StandardBorelSpace (Decomposed N X β δ)] [StandardBorelSpace (SlabPath N X)] :
    Measurable (catPath G β δ) := by
  classical
  let : BorelSpace (Pieces N X β δ) := Pi.borelSpace
  let S : Set (Decomposed N X β δ × SlabPath N X) :=
    {z | Joins β δ z.1.2 z.2}
  have hS : MeasurableSet S := (isClosed_joins β δ).measurableSet
  let : StandardBorelSpace S := hS.standardBorel
  let f : S → Decomposed N X β δ := fun z => z.val.1
  let g : S → SlabPath N X := fun z => z.val.2
  have hf : Function.Injective f := by
    intro z z' h
    apply Subtype.ext
    apply Prod.ext h
    change z.val.1 = z'.val.1 at h
    apply joins_unique β δ hle z.val.1.2 z.property
    rw [h]
    exact z'.property
  let : MeasurableSpace.CountablyGenerated (Decomposed N X β δ) :=
    countablyGenerated_of_standardBorel
  let : MeasurableSingletonClass (Decomposed N X β δ) := measurableSingleton_of_standardBorel
  let : MeasurableSpace.CountablySeparated (Decomposed N X β δ) :=
    MeasurableSpace.countablySeparated_of_separatesPoints
  have he : MeasurableEmbedding f :=
    (measurable_fst.comp measurable_subtype_coe).measurableEmbedding hf
  let g₀ : Decomposed N X β δ → SlabPath N X :=
    fun _ => ContinuousMap.const Time (fun _ => G.point)
  have hm : Measurable (Function.extend f g g₀) :=
    he.measurable_extend (measurable_snd.comp measurable_subtype_coe) measurable_const
  convert hm using 1
  funext w
  unfold catPath
  split_ifs with h
  · let z : S := ⟨(w, h.choose), h.choose_spec⟩
    exact (hf.extend_apply g g₀ z).symm
  · symm
    apply Function.extend_apply'
    rintro ⟨z, hz⟩
    apply h
    change z.val.1 = w at hz
    refine ⟨z.val.2, ?_⟩
    rw [← hz]
    exact z.property

theorem measurable_cat {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [T2Space X] [SecondCountableTopology X] [BorelSpace X]
    (G : Gas N X) (β δ : Duration) (hle : δ.val ≤ β.val)
    [StandardBorelSpace (Decomposed N X β δ)] [StandardBorelSpace (SlabPath N X)] :
    Measurable (Cat G β δ) := by
  let : BorelSpace (Pieces N X β δ) := Pi.borelSpace
  exact (((continuous_prefixCode (slabCount β δ)).comp continuous_snd).measurable).prodMk
    (measurable_catPath G β δ hle)

theorem CatMeasurableStatement_holds : SFLean.Full.Slabs.CatMeasurableStatement := by
  constructor
  · intro N L a _ β δ hle
    have : Fact (0 < L.val) := ⟨L.property⟩
    let : StandardBorelSpace (Torus L) := inferInstance
    let : StandardBorelSpace (Slab N (Torus L)) := StandardBorelSpace.prod
    let : StandardBorelSpace (Pieces N (Torus L) β δ) := StandardBorelSpace.pi_countable
    exact measurable_cat _ β δ hle
  · intro N L a Ω x₀ _ β δ hle
    let : StandardBorelSpace (Slab N R3) := StandardBorelSpace.prod
    let : StandardBorelSpace (Pieces N R3 β δ) := StandardBorelSpace.pi_countable
    exact measurable_cat _ β δ hle

end SFLean.Full.W.SLW010
