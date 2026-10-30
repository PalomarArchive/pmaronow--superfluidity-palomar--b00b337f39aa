module

public import SFLean.W.CC01.Cyc.Products

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.W.CC01.Cyc
open SFLean.Full.Defs.Paths SFLean.Full.Cycles
open SFLean.Full.W.CYW010

attribute [local irreducible] torusBridge

def chainKernel (n : ℕ) (L : Length) (β : Duration)
    (p : R3 × R3) (X : Start n) : Measure (ConfigurationPath (n + 1) L) :=
  torusBridge (n + 1) L β (Fin.cons p.1 X) (Fin.snoc X p.2)

def chainLaw (n : ℕ) (L : Length) (β : Duration) (x z : R3) :
    Measure (ConfigurationPath (n + 1) L) :=
  (startLaw n L).bind (chainKernel n L β (x,z))

theorem measurable_chainKernel (hK : EuclideanKernelMeasurableStatement)
    (n : ℕ) (L : Length) (β : Duration) :
    Measurable (Function.uncurry (chainKernel n L β)) := by
  apply (SFLean.Full.W.CYW011.measurable_torusBridge hK (n + 1) L β).comp
    (f := fun p : (R3 × R3) × Start n => (Fin.cons p.1.1 p.2, Fin.snoc p.2 p.1.2))
  fun_prop

theorem measurable_chainLaw (hK : EuclideanKernelMeasurableStatement)
    (n : ℕ) (L : Length) (β : Duration) :
    Measurable (fun p : R3 × R3 => chainLaw n L β p.1 p.2) := by
  letI := start_finite n L
  exact (measurable_chainKernel hK n L β).measurable_bind_left

theorem measurable_chainKernel_fixed (hK : EuclideanKernelMeasurableStatement)
    (n : ℕ) (L : Length) (β : Duration) (x z : R3) :
    Measurable (chainKernel n L β (x,z)) :=
  (measurable_chainKernel hK n L β).of_uncurry_left

theorem finite_bind_of_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] (K : A → Measure B) (hK : Measurable K)
    (C : ℝ≥0∞) (hC : C < ∞) (hb : ∀ a, K a univ ≤ C) : IsFiniteMeasure (μ.bind K) := by
  constructor
  rw [Measure.bind_apply MeasurableSet.univ hK.aemeasurable]
  exact (lintegral_mono hb).trans_lt (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top hC (measure_lt_top _ _))

theorem torusBridge_uniform_bound (n : ℕ) (L : Length) (β : Duration) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ X Y : Start n, torusBridge n L β X Y univ ≤ C := by
  obtain ⟨C, hC, hb⟩ := SFLean.Full.W.PATH009.GaussianLatticeBoundStatement_holds L β
  refine ⟨ENNReal.ofReal C ^ n, (ENNReal.pow_ne_top (by simp)).lt_top, fun X Y => ?_⟩
  rw [SFLean.Full.W.SLW042.torusBridge_univ]
  calc
    _ ≤ ∏ _i : Fin n, ENNReal.ofReal C := by
      apply Finset.prod_le_prod'
      intro i _
      simpa only [sub_add_eq_add_sub] using hb (Y i - X i)
    _ = _ := by simp

theorem chainLaw_finite (hK : EuclideanKernelMeasurableStatement)
    (n : ℕ) (L : Length) (β : Duration) (x z : R3) : IsFiniteMeasure (chainLaw n L β x z) := by
  letI := start_finite n L
  obtain ⟨C,hC,hb⟩ := torusBridge_uniform_bound (n + 1) L β
  exact finite_bind_of_bound _ _ (measurable_chainKernel_fixed hK n L β x z) C hC
    (fun X => hb _ _)

theorem prod_bind_right {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) [IsFiniteMeasure μ] (ν : Measure B)
    (K : B → Measure C) (hK : Measurable K) (hf : ∀ b, IsFiniteMeasure (K b))
    [IsFiniteMeasure (ν.bind K)] :
    μ.prod (ν.bind K) = ν.bind (fun b => μ.prod (K b)) := by
  letI : ∀ b, IsFiniteMeasure (K b) := hf
  have hp : Measurable (fun b => μ.prod (K b)) :=
    measurable_product measurable_const hK (fun _ => inferInstance) hf
  apply Measure.prod_eq
  intro s t hs ht
  rw [Measure.bind_apply (hs.prod ht) hp.aemeasurable,
    Measure.bind_apply ht hK.aemeasurable]
  simp_rw [Measure.prod_prod]
  exact lintegral_const_mul (μ s) ((Measure.measurable_coe ht).comp hK)

theorem bind_prod {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (ν : Measure B) [SFinite ν]
    (K : A × B → Measure C) (hK : Measurable K) :
    (μ.prod ν).bind K = μ.bind (fun a => ν.bind (fun b => K (a,b))) := by
  have hc : Measurable (Function.uncurry (fun a b => K (a,b))) := hK
  ext s hs
  rw [Measure.bind_apply hs hK.aemeasurable,
    Measure.bind_apply hs hc.measurable_bind_left.aemeasurable]
  simp_rw [Measure.bind_apply hs hc.of_uncurry_left.aemeasurable]
  exact lintegral_prod _ ((Measure.measurable_coe hs).comp hK).aemeasurable

theorem scalarBridge_finite (L : Length) (β : Duration) (x z : R3) :
    IsFiniteMeasure (scalarBridge L β x z) := by
  letI := SFLean.Full.W.SLW042.torusBridge_finite 1 L β (fun _ => x) (fun _ => z)
  unfold scalarBridge
  infer_instance

theorem measurable_scalarBridge (hK : EuclideanKernelMeasurableStatement)
    (L : Length) (β : Duration) :
    Measurable (fun p : R3 × R3 => scalarBridge L β p.1 p.2) := by
  apply (Measure.measurable_map _
    (SFLean.Full.W.CYW011.continuous_particlePath 1 L 0).measurable).comp
  apply (SFLean.Full.W.CYW011.measurable_torusBridge hK 1 L β).comp
    (f := fun p : R3 × R3 => ((fun _ : Fin 1 => p.1), (fun _ : Fin 1 => p.2)))
  fun_prop

theorem measurable_scalar_product (hK : EuclideanKernelMeasurableStatement)
    (L : Length) (s t : Duration) (x z : R3) :
    Measurable (fun y : R3 => (scalarBridge L s x y).prod (scalarBridge L t y z)) :=
  measurable_product ((measurable_scalarBridge hK L s).comp (measurable_const.prodMk measurable_id))
    ((measurable_scalarBridge hK L t).comp (measurable_id.prodMk measurable_const))
    (fun y => scalarBridge_finite L s x y) (fun y => scalarBridge_finite L t y z)

theorem startLaw_one_scalar (L : Length) :
    startLaw 1 L = (spatialLaw L).map (fun x _ => x) := by
  letI := spatialLaw_finite L
  rw [startLaw_cons, startLaw_zero, Measure.prod_dirac]
  rw [Measure.map_map (by fun_prop) measurable_prodMk_right]
  congr 1
  funext x i
  have hi : i = 0 := Fin.eq_zero i
  subst i
  rfl

theorem scalarBridge_split (hK : EuclideanKernelMeasurableStatement)
    (L : Length) (s t : Duration) (x z : R3) :
    (scalarBridge L (addDuration s t) x z).map (SFLean.Full.W.SLW040.splitPair s t) =
      (spatialLaw L).bind (fun y => (scalarBridge L s x y).prod (scalarBridge L t y z)) := by
  have hp := (SFLean.Full.W.CYW011.continuous_particlePath 1 L 0).measurable
  have hs := (SFLean.Full.W.SLW040.continuous_splitPair (E := Torus L) s t).measurable
  have ht := (SFLean.Full.W.SLW040.continuous_splitPair (E := Configuration 1 L) s t).measurable
  have he : SFLean.Full.W.SLW040.splitPair s t ∘ (fun p => particlePath 1 L p 0) =
      Prod.map (fun p => particlePath 1 L p 0) (fun p => particlePath 1 L p 0) ∘
        SFLean.Full.W.SLW040.splitPair s t := rfl
  rw [scalarBridge, Measure.map_map hs hp, he, ← Measure.map_map (hp.prodMap hp) ht,
    SFLean.Full.W.SLW040.torus_split_cube]
  have hm : Measurable (fun U : Start 1 =>
      (torusBridge 1 L s (fun _ => x) U).prod (torusBridge 1 L t U (fun _ => z))) :=
    measurable_product
    ((SFLean.Full.W.CYW011.measurable_torusBridge hK 1 L s).of_uncurry_left)
    ((SFLean.Full.W.CYW011.measurable_torusBridge hK 1 L t).of_uncurry_right)
    (fun U => SFLean.Full.W.SLW042.torusBridge_finite 1 L s _ U)
    (fun U => SFLean.Full.W.SLW042.torusBridge_finite 1 L t U _)
  have hmap : Measurable (fun U : Start 1 =>
      ((torusBridge 1 L s (fun _ => x) U).prod (torusBridge 1 L t U (fun _ => z))).map
        (Prod.map (fun p => particlePath 1 L p 0) (fun p => particlePath 1 L p 0))) :=
    (Measure.measurable_map _ (hp.prodMap hp)).comp hm
  rw [map_bind _ hm (hp.prodMap hp), startLaw_one_scalar,
    bind_map _ (by fun_prop) hmap]
  congr 1
  funext y
  letI := SFLean.Full.W.SLW042.torusBridge_finite 1 L s (fun _ => x) (fun _ => y)
  letI := SFLean.Full.W.SLW042.torusBridge_finite 1 L t (fun _ => y) (fun _ => z)
  exact (Measure.map_prod_map _ _ hp hp).symm

theorem chainLaw_succ (hK : EuclideanKernelMeasurableStatement)
    (n : ℕ) (L : Length) (β : Duration) (x z : R3) :
    chainLaw (n + 1) L β x z = (spatialLaw L).bind (fun y =>
      ((scalarBridge L β x y).prod (chainLaw n L β y z)).map prependPath) := by
  letI := start_finite n L
  let K := chainKernel (n + 1) L β (x,z)
  have hKf := measurable_chainKernel_fixed hK (n + 1) L β x z
  have hc : Measurable (fun p : R3 × Start n => (Fin.cons p.1 p.2 : Start (n + 1))) := by fun_prop
  have hm : Measurable (fun p : R3 × Start n => K (Fin.cons p.1 p.2)) := hKf.comp hc
  letI := spatialLaw_finite L
  rw [chainLaw, startLaw_cons, bind_map _ hc hKf, bind_prod _ _ _ hm]
  congr 1
  funext y
  letI := scalarBridge_finite L β x y
  letI : IsFiniteMeasure ((startLaw n L).bind (chainKernel n L β (y,z))) :=
    chainLaw_finite hK n L β y z
  have htail := measurable_chainKernel_fixed hK n L β y z
  have hp : Measurable (fun U => (scalarBridge L β x y).prod (chainKernel n L β (y,z) U)) :=
    measurable_product measurable_const htail (fun _ => inferInstance)
      (fun U => SFLean.Full.W.SLW042.torusBridge_finite (n + 1) L β _ _)
  rw [chainLaw, prod_bind_right (scalarBridge L β x y) (startLaw n L)
    (chainKernel n L β (y,z)) htail (fun U => SFLean.Full.W.SLW042.torusBridge_finite (n + 1) L β _ _),
    map_bind _ hp (continuous_prependPath (n + 1) L).measurable]
  congr 1
  funext U
  change torusBridge (n + 1 + 1) L β (Fin.cons x (Fin.cons y U))
    (Fin.snoc (Fin.cons y U) z) = _
  rw [← Fin.cons_snoc_eq_snoc_cons, torusBridge_prepend]
  rfl

end SFLean.Full.W.CC01.Cyc
