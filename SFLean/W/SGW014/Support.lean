module

public import SFLean.Full.Surgery.GlobalNodes
public import SFLean.Proofs.Surgery.B2

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace SFLean.Full.W.SGW014
open SFLean.SkeletonB

variable (S : SurgeryModel)

/-- Permitted paths expressed in the common natural-number coordinates. -/
def codedPermittedState (x : S.X) : Prop :=
  ∀ i, i ∈ S.rowLabels (S.exposed x) → ∀ j, S.matchingCode x i = j →
    S.pathsCode x i ∈ S.codedPermitted (S.exposed x) i j

lemma measurableSet_codedPermittedState (hM : S.MeasurableFamilyLaws)
    (hexp : Measurable S.exposed) : MeasurableSet {x | codedPermittedState S x} := by
  rcases hM with ⟨hr,hs,hg,ha,hA,hp,hc,hm,hω,hcode⟩
  simp only [codedPermittedState, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.imp
  · exact (MeasurableSet.of_discrete : MeasurableSet {s : Finset ℕ | i ∈ s}).preimage
      (hr.comp hexp)
  · simp only [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    exact (measurableSet_eq_fun (hm i) measurable_const).imp
      ((hp i j).preimage (hexp.prodMk (hω i)))

lemma codedPermittedState_embed (hM : S.MeasurableFamilyLaws)
    (he : ∀ e y, S.exposed (S.embed e y) = e) (e : S.Exp)
    (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
    codedPermittedState S (S.embed e y) ↔
      (S.fiber e).PermittedOn y.matching Finset.univ y.paths := by
  rcases hM with ⟨hr,hs,hg,ha,hA,hp,hc,hm,hω,hcode⟩
  rcases hcode e with ⟨hri,hsj,hrange,hsrange,hag,hdata,hcheck,hread⟩
  simp only [codedPermittedState, he]
  constructor
  · intro h i _
    have hi : S.rowCode e i ∈ S.rowLabels e := by
      rw [← hrange]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hh := h (S.rowCode e i) hi (S.slotCode e (y.matching i)) (hread y i).1
    simpa only [(hread y i).2, ← (hdata i (y.matching i)).2.2] using hh
  · intro h i hi j hj
    rw [← hrange] at hi
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
    rw [(hread y k).1] at hj
    rw [← hj, (hread y k).2, ← (hdata k (y.matching k)).2.2]
    exact h k (Finset.mem_univ _)

/-- The common state law is supported on the permitted paths. -/
lemma ae_codedPermittedState (hM : S.MatchingLaws) :
    ∀ᵐ x ∂S.μ, codedPermittedState S x := by
  rcases hM with ⟨hMF,hC,hE,hX,hP,hν,hμ,hexp,hmap,hκ,hdis,
    hm,hM,hmst,hgeom,hlaws,hrows,hae⟩
  let := hκ
  have hmeas := measurableSet_codedPermittedState S hMF hexp
  have hemb (e : S.Exp) : Measurable (S.embed e) := by
    rcases hrows e with ⟨_,_,_,_,_,h,_,_,_⟩
    exact h
  have he (e : S.Exp) (y : SFLean.Surgery.State (S.I e) (S.J e) S.Path) :
      S.exposed (S.embed e y) = e := by
    rcases hrows e with ⟨_,_,_,_,_,_,h,_,_⟩
    exact h y
  have hcomp : S.cond ∘ₘ S.ν = S.μ := by simpa only [hmap] using hdis.2
  rw [← hcomp]
  apply Measure.ae_comp_of_ae_ae hmeas
  filter_upwards [hae] with e hbase
  rw [hbase.2]
  apply (ae_map_iff (hemb e).aemeasurable hmeas).mpr
  filter_upwards [(S.fiber e).ae_permitted_μE hbase.1.1] with y hy
  exact (codedPermittedState_embed S hMF he e y).mpr hy

end SFLean.Full.W.SGW014
