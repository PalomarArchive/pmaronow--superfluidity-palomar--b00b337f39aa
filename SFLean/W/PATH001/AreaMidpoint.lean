module

public import SFLean.W.PATH001.Product
public import SFLean.W.PATH001.Physical

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory
open SFLean.Full.Defs.Paths

namespace SFLean.Full.W.PATH001

def noiseVertices (m : ℕ) (ω : Fin 3 → Noise) (c : Fin 3) : Fin (2 ^ m + 1) → ℝ :=
  scalarVertices m (OAI.HardSphere.Wiener.bridge (ω c))

def noiseResidual (β : Duration) (m : ℕ) (ω : Fin 3 → Noise)
    (c : Fin 3) (k : Fin (2 ^ m)) : ℝ :=
  Real.sqrt (2 * β.val) * scalarResidual m (OAI.HardSphere.Wiener.bridge (ω c)) k

def packVertices (β : Duration) (x y : R3) (m : ℕ)
    (v : Fin 3 → Fin (2 ^ m + 1) → ℝ) (j : Fin (2 ^ m + 1)) : R3 :=
  WithLp.toLp 2 (fun c => x c + (meshTime m j.val).val * (y c - x c) +
    Real.sqrt (2 * β.val) * v c j)

def packResidual (m : ℕ) (v : Fin 3 → Fin (2 ^ m) → ℝ) (k : Fin (2 ^ m)) : R3 :=
  WithLp.toLp 2 (fun c => v c k)

theorem noiseVertices_measurable (m : ℕ) : Measurable (noiseVertices m) :=
  measurable_pi_iff.2 (fun c => (scalarVertices_continuous m).measurable.comp
    (OAI.HardSphere.Wiener.measurable_bridge.comp (measurable_pi_apply c)))

theorem noiseResidual_measurable (β : Duration) (m : ℕ) : Measurable (noiseResidual β m) := by
  have h : Continuous (fun v : Fin (2 ^ m) → ℝ => fun k => Real.sqrt (2 * β.val) * v k) := by
    fun_prop
  exact measurable_pi_iff.2 (fun c => h.measurable.comp
    ((scalarResidual_continuous m).measurable.comp
      (OAI.HardSphere.Wiener.measurable_bridge.comp (measurable_pi_apply c))))

theorem packVertices_continuous (β : Duration) (x y : R3) (m : ℕ) :
    Continuous (packVertices β x y m) := by
  unfold packVertices
  fun_prop

theorem packResidual_continuous (m : ℕ) : Continuous (packResidual m) := by
  unfold packResidual
  fun_prop

theorem dyadicVertices_continuous (m : ℕ) : Continuous (dyadicVertices m) := by
  unfold dyadicVertices
  fun_prop

theorem midpointResidual_continuous (m : ℕ) : Continuous (midpointResidual m) := by
  unfold midpointResidual
  fun_prop

theorem noise_joint_law (β : Duration) (m : ℕ) :
    spatialNoiseLaw.map (fun ω => (noiseVertices m ω, noiseResidual β m ω)) =
      (spatialNoiseLaw.map (noiseVertices m)).prod (spatialNoiseLaw.map (noiseResidual β m)) := by
  let : IsProbabilityMeasure noiseLaw := noiseLaw_probability
  have hs : Continuous (fun v : Fin (2 ^ m) → ℝ => fun k => Real.sqrt (2 * β.val) * v k) := by
    fun_prop
  exact product_independent noiseLaw
    (fun _ : Fin 3 => fun ω => scalarVertices m (OAI.HardSphere.Wiener.bridge ω))
    (fun _ : Fin 3 => fun ω k => Real.sqrt (2 * β.val) *
      scalarResidual m (OAI.HardSphere.Wiener.bridge ω) k)
    (fun _ => (scalarVertices_continuous m).measurable.comp OAI.HardSphere.Wiener.measurable_bridge)
    (fun _ => hs.measurable.comp
      ((scalarResidual_continuous m).measurable.comp OAI.HardSphere.Wiener.measurable_bridge))
    (fun _ => (scalar_independent m).comp measurable_id hs.measurable)

theorem noise_residual_law (β : Duration) (m : ℕ) :
    spatialNoiseLaw.map (noiseResidual β m) =
      Measure.pi (fun _ : Fin 3 => Measure.pi (fun _ : Fin (2 ^ m) =>
        gaussianReal 0 (Real.toNNReal (β.val / (2 * (2 : ℝ) ^ m))))) := by
  let : IsProbabilityMeasure noiseLaw := noiseLaw_probability
  unfold spatialNoiseLaw noiseResidual
  rw [Measure.pi_map_pi (fun _ => (scaled_scalar_residual_law β m).aemeasurable)]
  congr 1
  funext c
  exact (scaled_scalar_residual_law β m).map_eq

theorem pack_residual_law (β : Duration) (m : ℕ) :
    (Measure.pi (fun _ : Fin 3 => Measure.pi (fun _ : Fin (2 ^ m) =>
      gaussianReal 0 (Real.toNNReal (β.val / (2 * (2 : ℝ) ^ m)))))).map (packResidual m) =
      midpointNoiseLaw β m := by
  let ν := gaussianReal 0 (Real.toNNReal (β.val / (2 * (2 : ℝ) ^ m)))
  change (Measure.pi (fun _ : Fin 3 => Measure.pi (fun _ : Fin (2 ^ m) => ν))).map
    (packResidual m) = Measure.pi (fun _ : Fin (2 ^ m) =>
      (Measure.pi (fun _ : Fin 3 => ν)).map (WithLp.toLp 2))
  calc
    _ = ((Measure.pi (fun _ : Fin 3 => Measure.pi (fun _ : Fin (2 ^ m) => ν))).map
        (fun z k c => z c k)).map (fun z k => WithLp.toLp 2 (z k)) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [transpose_product, Measure.pi_map_pi (fun _ => (by fun_prop :
        Measurable (WithLp.toLp 2 : (Fin 3 → ℝ) → R3)).aemeasurable)]

theorem packed_noise_residual_law (β : Duration) (m : ℕ) :
    (spatialNoiseLaw.map (noiseResidual β m)).map (packResidual m) = midpointNoiseLaw β m := by
  rw [noise_residual_law, pack_residual_law]

theorem AreaMidpointStatement_holds : SFLean.Full.Defs.Paths.AreaMidpointStatement := by
  intro β x y m
  let : IsProbabilityMeasure noiseLaw := noiseLaw_probability
  let : IsProbabilityMeasure spatialNoiseLaw := by unfold spatialNoiseLaw; infer_instance
  have hV := (dyadicVertices_continuous m).measurable
  have hR := (midpointResidual_continuous m).measurable
  have hP := spatialPath_measurable β x y
  have hv : Measurable (packVertices β x y m) := (packVertices_continuous β x y m).measurable
  have hr : Measurable (packResidual m) := (packResidual_continuous m).measurable
  have hnv := noiseVertices_measurable m
  have hnr := noiseResidual_measurable β m
  rw [singleBridge_eq]
  calc
    _ = (spatialNoiseLaw.map (fun ω => (noiseVertices m ω, noiseResidual β m ω))).map
        (Prod.map (packVertices β x y m) (packResidual m)) := by
      rw [Measure.map_map (hV.prodMk hR) hP, Measure.map_map (hv.prodMap hr) (hnv.prodMk hnr)]
      congr 1
      funext ω
      exact Prod.ext (spatial_vertices β x y m ω) (spatial_residual β x y m ω)
    _ = ((spatialNoiseLaw.map (noiseVertices m)).map (packVertices β x y m)).prod
        ((spatialNoiseLaw.map (noiseResidual β m)).map (packResidual m)) := by
      rw [noise_joint_law, Measure.map_prod_map _ _ hv hr]
    _ = ((spatialNoiseLaw.map (spatialPath β x y)).map (dyadicVertices m)).prod
        (midpointNoiseLaw β m) := by
      rw [packed_noise_residual_law, Measure.map_map hv hnv, Measure.map_map hV hP]
      congr 2
      funext ω
      exact (spatial_vertices β x y m ω).symm

end SFLean.Full.W.PATH001
