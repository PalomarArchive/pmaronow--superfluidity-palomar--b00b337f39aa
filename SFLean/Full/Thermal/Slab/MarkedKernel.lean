module

public import SFLean.Full.Thermal.Slab.FreePaths

@[expose] public section

/-! Lemma 5.5, including auxiliary neighborhoods outside physical container walls. -/
noncomputable section
open Classical MeasureTheory Set
open scoped ENNReal BigOperators
namespace SFLean.Full.Thermal.Slab
open SFLean.Full.Defs.Paths

inductive Event where
  | all
  | diameter
  | irregular
  deriving DecidableEq
def pathEvent (s : Spatial) (q : Parameters) (E : Event) (z : SinglePath) : Prop :=
  match E with
  | .all => True
  | .diameter => 1 < pathDiameter z
  | .irregular => ¬regular s q z
def visitsTo (g : Geometry) (A : Finset Site) (z : SinglePath) : ℕ := by
  classical
  exact (A.filter fun v => visits g v z).card
def distanceTo (g : Geometry) (A : Finset Site) (x : R3) : ℝ :=
  sInf {a : ℝ | ∃ v ∈ A, a = distance g x (center v)}
def neighborhood (g : Geometry) (A : Finset Site) (n : ℕ) : Set R3 :=
  {x | distanceTo g A x < 32*((n:ℝ)+1)+2}
def cutoff (g : Geometry) (A : Finset Site) (n : ℕ) (x : R3) : ℝ :=
  max 0 (min 1 (32*((n:ℝ)+1)+1-distanceTo g A x))
def auxiliaryKernel (g : Geometry) (A : Finset Site) (n : ℕ) (u : ℝ)
    (y z : R3) : ℝ≥0∞ :=
  freeBridge g 1 u (fun _ => y) (fun _ => z)
    {w | ∀ a : Time, w a 0 ∈ neighborhood g A n}

structure KernelConstants where
  C : ℝ
  c : ℝ
  Cirregular : ℝ → ℝ
  floor : ℝ → ℝ
  m0 : ℝ
def kernelConstantsValid (k : KernelConstants) : Prop :=
  0 < k.C ∧ 0 < k.c ∧ 2 ≤ k.m0 ∧ ∀ t, 0 < t → 0 < k.Cirregular t
def epsilon (k : KernelConstants) (q : Parameters) (E : Event) : ℝ :=
  match E with
  | .all => 1
  | .diameter => k.C*Real.exp (-k.c/q.t)
  | .irregular => k.Cirregular q.t*density q^(-12 : ℝ)
def markFactor (k : KernelConstants) (lam : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt k.C*lam*((n:ℝ)+1)*Real.exp (k.C*lam*((n:ℝ)+1))
def rareFactor (k : KernelConstants) (q : Parameters) (E : Event) (n : ℕ) : ℝ :=
  Real.sqrt k.C*Real.exp (-k.c*(n:ℝ)^2/q.t)*epsilon k q E^(1/3 : ℝ)
def ell (k : KernelConstants) (q : Parameters) (E : Event) (lam : ℝ) (n : ℕ) : ℝ :=
  markFactor k lam n * rareFactor k q E n
def gap (k : KernelConstants) (q : Parameters) (n : ℕ) : ℝ := (k.m0+n)/delta q
def eta (k : KernelConstants) (q : Parameters) (E : Event) (lam : ℝ) (n : ℕ) : ℝ :=
  ell k q E lam n * Real.exp (k.m0+n)
theorem ell_formula (k : KernelConstants) (q : Parameters) (E : Event) (lam : ℝ) (n : ℕ)
    (hC : 0 ≤ k.C) : ell k q E lam n =
      k.C*lam*((n:ℝ)+1)*Real.exp (k.C*lam*((n:ℝ)+1))*
        Real.exp (-k.c*(n:ℝ)^2/q.t)*epsilon k q E^(1/3:ℝ) := by
  unfold ell markFactor rareFactor
  calc
    _ = (Real.sqrt k.C*Real.sqrt k.C)*lam*((n:ℝ)+1)*
        Real.exp (k.C*lam*((n:ℝ)+1))*Real.exp (-k.c*(n:ℝ)^2/q.t)*
          epsilon k q E^(1/3:ℝ) := by ring
    _ = _ := by rw [Real.mul_self_sqrt hC]
def weightedEta (k : KernelConstants) (q : Parameters) (E : Event) (lam : ℝ) : ℝ :=
  ∑' n : ℕ, ((n:ℝ)+1)^3*eta k q E lam n
def gapSum (k : KernelConstants) (q : Parameters) : ℝ :=
  ∑' n : ℕ, ((n:ℝ)+1)^3*Real.exp (-(k.m0+n)/(2*delta q*q.T))

structure KernelJob where
  q : Parameters
  A : Finset Site
  E : Event
  lam : ℝ
  n : ℕ
  y : R3
  z : R3
def kernelJobValid (s : Spatial) (k : KernelConstants) (j : KernelJob) : Prop :=
  basicRanges j.q ∧ alphaWindow s j.q ∧ scaleRanges s j.q ∧
  k.floor j.q.t ≤ density j.q ∧ j.A.Nonempty ∧ latticeSet j.q.geometry j.A ∧ 0 < j.lam
def unmarkedKernel (s : Spatial) (j : KernelJob) : ℝ≥0∞ :=
  freeBridge j.q.geometry 1 (delta j.q) (fun _ => j.y) (fun _ => j.z)
    {w | pathEvent s j.q j.E (particle w 0) ∧ exitCount (particle w 0) = j.n ∧
      0 < visitsTo j.q.geometry j.A (particle w 0)}
def markedKernel (s : Spatial) (j : KernelJob) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal (Real.exp (j.lam*visitsTo j.q.geometry j.A (particle w 0))-1) *
    (if pathEvent s j.q j.E (particle w 0) ∧ exitCount (particle w 0) = j.n then 1 else 0)
    ∂freeBridge j.q.geometry 1 (delta j.q) (fun _ => j.y) (fun _ => j.z)

def BinGeometryStatement (j : KernelJob) : Prop :=
  ∀ w : SinglePath, exitCount w = j.n →
    visitsTo j.q.geometry j.A w ≤ 200000*((j.n:ℕ)+1) ∧
    ‖w oneTime-w zeroTime‖ ≤ (j.n:ℝ)+2 ∧
    (0 < visitsTo j.q.geometry j.A w →
      cutoff j.q.geometry j.A j.n (w zeroTime) = 1 ∧
      cutoff j.q.geometry j.A j.n (w oneTime) = 1)
def NeighborhoodCoverStatement (j : KernelJob) : Prop :=
  ∃ B : Finset Site, latticeSet j.q.geometry B ∧
    B.card ≤ 1000000*(j.n+1)^3*j.A.card ∧
    (∀ x ∈ neighborhood j.q.geometry j.A j.n, ∃ v ∈ B, inCell j.q.geometry v x) ∧
    (positionLaw j.q.geometry 1) {X | X 0 ∈ neighborhood j.q.geometry j.A j.n} ≤
      ENNReal.ofReal (1000000*((j.n:ℝ)+1)^3*j.A.card)
def CutoffLipschitzStatement (j : KernelJob) : Prop :=
  LipschitzWith 1 (cutoff j.q.geometry j.A j.n) ∧
    (∀ x, 0 ≤ cutoff j.q.geometry j.A j.n x ∧ cutoff j.q.geometry j.A j.n x ≤ 1) ∧
    (∀ x, cutoff j.q.geometry j.A j.n x ≠ 0 → x ∈ neighborhood j.q.geometry j.A j.n)
def MarkWeightStatement (s : Spatial) (k : KernelConstants) (j : KernelJob) : Prop :=
  markedKernel s j ≤ ENNReal.ofReal (markFactor k j.lam j.n)*unmarkedKernel s j
def ThreeKernelBoundsStatement (s : Spatial) (k : KernelConstants) (j : KernelJob) : Prop :=
  unmarkedKernel s j ≤ freeBridge j.q.geometry 1 (delta j.q)
    (fun _ => j.y) (fun _ => j.z) univ ∧
  unmarkedKernel s j ≤ ENNReal.ofReal
    (k.C*j.q.t^(-3/2 : ℝ)*Real.exp (-k.c*(j.n:ℝ)^2/j.q.t)) ∧
  unmarkedKernel s j ≤ ENNReal.ofReal
    (k.C*j.q.t^(-3/2 : ℝ)*epsilon k j.q j.E)
def LocalizedInterpolationStatement (s : Spatial) (k : KernelConstants) (j : KernelJob) : Prop :=
  unmarkedKernel s j ≤ ENNReal.ofReal (rareFactor k j.q j.E j.n) *
    ENNReal.ofReal (cutoff j.q.geometry j.A j.n j.y*cutoff j.q.geometry j.A j.n j.z) *
    auxiliaryKernel j.q.geometry j.A j.n (3*delta j.q) j.y j.z
def MarkedKernelAtStatement (s : Spatial) (k : KernelConstants) (j : KernelJob) : Prop :=
  markedKernel s j ≤ ENNReal.ofReal (ell k j.q j.E j.lam j.n) *
    ENNReal.ofReal (cutoff j.q.geometry j.A j.n j.y*cutoff j.q.geometry j.A j.n j.z) *
    auxiliaryKernel j.q.geometry j.A j.n (3*delta j.q) j.y j.z
def MarkedKernelStatement (s : Spatial) (k : KernelConstants) : Prop :=
  ∀ j : KernelJob, kernelJobValid s k j → MarkedKernelAtStatement s k j
def MarkWeightSupplyStatement (s : Spatial) (k : KernelConstants) : Prop :=
  ∀ j : KernelJob, kernelJobValid s k j → MarkWeightStatement s k j
def LocalizedKernelSupplyStatement (s : Spatial) (k : KernelConstants) : Prop :=
  ∀ j : KernelJob, kernelJobValid s k j → LocalizedInterpolationStatement s k j
def TubeLowerStatement (s : Spatial) (k : KernelConstants) (j : KernelJob) : Prop :=
  0 < unmarkedKernel s j →
    freeBridge j.q.geometry 1 (3*delta j.q) (fun _ => j.y) (fun _ => j.z) univ ≤
      ENNReal.ofReal k.C*auxiliaryKernel j.q.geometry j.A j.n (3*delta j.q) j.y j.z

theorem markedKernel_assembly (s : Spatial) (k : KernelConstants) (j : KernelJob)
    (hC : 0 ≤ k.C) (hlam : 0 ≤ j.lam) (hw : MarkWeightStatement s k j)
    (hi : LocalizedInterpolationStatement s k j) : MarkedKernelAtStatement s k j := by
  have hf : 0 ≤ markFactor k j.lam j.n := by unfold markFactor; positivity
  calc
    _ ≤ ENNReal.ofReal (markFactor k j.lam j.n)*unmarkedKernel s j := hw
    _ ≤ ENNReal.ofReal (markFactor k j.lam j.n)*
        (ENNReal.ofReal (rareFactor k j.q j.E j.n)*
        ENNReal.ofReal (cutoff j.q.geometry j.A j.n j.y*cutoff j.q.geometry j.A j.n j.z)*
        auxiliaryKernel j.q.geometry j.A j.n (3*delta j.q) j.y j.z) := mul_le_mul_right hi _
    _ = _ := by rw [ell, ENNReal.ofReal_mul hf]; ac_rfl

theorem markedKernel_from_supplies (s : Spatial) (k : KernelConstants)
    (hC : 0 < k.C) (hw : MarkWeightSupplyStatement s k)
    (hi : LocalizedKernelSupplyStatement s k) : MarkedKernelStatement s k := by
  intro j hj
  have hwj := hw j hj
  have hij := hi j hj
  rcases hj with ⟨hq, ha, hs, hf, hA, hl, hL⟩
  exact markedKernel_assembly s k j hC.le hL.le hwj hij

end SFLean.Full.Thermal.Slab
