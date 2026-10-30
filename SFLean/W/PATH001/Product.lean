module

public import SFLean.W.PATH001.Scalar

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory

namespace SFLean.Full.W.PATH001

theorem product_independent {ι Ω A B : Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ι → Ω → A) (Y : ι → Ω → B)
    (hX : ∀ i, Measurable (X i)) (hY : ∀ i, Measurable (Y i))
    (hind : ∀ i, IndepFun (X i) (Y i) μ) :
    (Measure.pi (fun _ : ι => μ)).map
      (fun ω => (fun i => X i (ω i), fun i => Y i (ω i))) =
    ((Measure.pi (fun _ : ι => μ)).map (fun ω i => X i (ω i))).prod
      ((Measure.pi (fun _ : ι => μ)).map (fun ω i => Y i (ω i))) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow A B ι
  have hm : Measurable (fun ω : ι → Ω => fun i => (X i (ω i), Y i (ω i))) :=
    measurable_pi_iff.2 (fun i =>
      ((hX i).comp (measurable_pi_apply i)).prodMk ((hY i).comp (measurable_pi_apply i)))
  calc
    _ = (Measure.pi (fun i => μ.map (fun ω => (X i ω, Y i ω)))).map e := by
      rw [← Measure.pi_map_pi (fun i => ((hX i).prodMk (hY i)).aemeasurable),
        Measure.map_map e.measurable hm]
      rfl
    _ = (Measure.pi (fun i => (μ.map (X i)).prod (μ.map (Y i)))).map e := by
      congr 2
      funext i
      exact (hind i).map_prod_eq_prod_map_map (hX i).aemeasurable (hY i).aemeasurable
    _ = (Measure.pi (fun i => μ.map (X i))).prod (Measure.pi (fun i => μ.map (Y i))) :=
      (measurePreserving_arrowProdEquivProdArrow A B ι (fun i => μ.map (X i))
        (fun i => μ.map (Y i))).map_eq
    _ = _ := by
      rw [Measure.pi_map_pi (fun i => (hX i).aemeasurable),
        Measure.pi_map_pi (fun i => (hY i).aemeasurable)]

theorem transpose_product {ι κ A : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν] :
    (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => ν))).map
      (fun z k i => z i k) = Measure.pi (fun _ : κ => Measure.pi (fun _ : ι => ν)) := by
  have hu : (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => ν))).map
      (MeasurableEquiv.curry ι κ A).symm = Measure.pi (fun _ : ι × κ => ν) := by
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry_symm (fun (_ : ι) (_ : κ) => ν))
  have hs : (Measure.pi (fun _ : ι × κ => ν)).map
      (MeasurableEquiv.piCongrLeft (fun _ : κ × ι => A) (Equiv.prodComm ι κ)) =
      Measure.pi (fun _ : κ × ι => ν) :=
    (measurePreserving_piCongrLeft (fun _ : κ × ι => ν) (Equiv.prodComm ι κ)).map_eq
  have hc : (Measure.pi (fun _ : κ × ι => ν)).map (MeasurableEquiv.curry κ ι A) =
      Measure.pi (fun _ : κ => Measure.pi (fun _ : ι => ν)) := by
    simpa only [Measure.infinitePi_eq_pi] using
      (Measure.infinitePi_map_curry (fun (_ : κ) (_ : ι) => ν))
  rw [← hc, ← hs, ← hu, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end SFLean.Full.W.PATH001
