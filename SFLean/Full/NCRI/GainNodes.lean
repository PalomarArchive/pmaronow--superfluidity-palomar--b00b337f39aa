module

public import SFLean.Full.NCRI.AreaInputs

@[expose] public section

/-! Exact conditional-area and finite labeled-route gain contracts, P:4207–4305. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
namespace SFLean.Full.NCRI

def normalize {X : Type*} [MeasurableSpace X] (ν : Measure X) : Measure X :=
  (ν univ)⁻¹ • ν
def ConditionalAreaStatement : Prop :=
  ∀ (δ : Duration) (y z : R3) (zminus : ℝ) (ν : Measure Path),
    0 < zminus → dist y z ≤ 40 → ν ≤ bridgeMeasure δ y z →
    ν univ ≠ ⊤ → zminus/2 ≤ (ν univ).toReal →
    IsProbabilityMeasure (normalize ν) ∧
    Integrable (fun w => |bridgeArea y w|) (normalize ν) ∧
    (∫ w, |bridgeArea y w| ∂normalize ν) ≤ conditionalAreaConstant δ.val zminus

def polygonArea (m : ℕ) (v : ℕ → R3) : R3 :=
  (1/2 : ℝ) • ∑ k ∈ Finset.range m,
    SFLean.Full.Defs.Paths.cross3 (v k) (v ((k+1)%m))
def ChordIdentityStatement : Prop :=
  ∀ (m : ℕ) (Y Z : ℕ → R3) (x₀ : R3), 2 ≤ m →
    (1/2 : ℝ) • (∑ k ∈ Finset.range m, SFLean.Full.Defs.Paths.cross3 (Y k-x₀)
      (Z ((k+1)%m)-Z k)) = polygonArea m Y +
      (1/2 : ℝ) • ∑ k ∈ Finset.range m, SFLean.Full.Defs.Paths.cross3
        (Y ((k+m-1)%m)-Y k) (Z k-Y k)
def PolygonPerturbationStatement : Prop :=
  ∀ (m : ℕ) (V e : ℕ → R3), 2 ≤ m →
    polygonArea m (fun k => V k+e k) - polygonArea m V =
      (1/2 : ℝ) • ∑ k ∈ Finset.range m,
        (SFLean.Full.Defs.Paths.cross3 (e k) (V ((k+1)%m)-V ((k+m-1)%m)) +
          SFLean.Full.Defs.Paths.cross3 (e k) (e ((k+1)%m)))

abbrev Move (N : ℕ) := (ConfigurationPath N × ConfigurationPath N) ×
  (ℕ × (ℕ → Cell) × (ℕ → Fin N))
def source {N : ℕ} (r : Move N) := r.1.1
def destination {N : ℕ} (r : Move N) := r.1.2
def routeLength {N : ℕ} (r : Move N) : ℕ := r.2.1
def routeVertex {N : ℕ} (r : Move N) : ℕ → Cell := r.2.2.1
def routeLabel {N : ℕ} (r : Move N) : ℕ → Fin N := r.2.2.2
def routeArea {N : ℕ} (r : Move N) : ℝ :=
  (polygonArea (routeLength r) (fun k => center (routeVertex r k))) 2
def lengthReal {N : ℕ} (r : Move N) : ℝ := routeLength r
def increment {N : ℕ} (r : Move N) : ℝ := slabArea (destination r)-slabArea (source r)
def sourceAreaCost {N : ℕ} (r : Move N) : ℝ :=
  ∑ k ∈ Finset.range (routeLength r),
    |bridgeArea (source r 0 (routeLabel r k)) (particle (source r) (routeLabel r k))|
def targetAreaCost {N : ℕ} (r : Move N) : ℝ :=
  ∑ k ∈ Finset.range (routeLength r),
    |bridgeArea (source r 0 (routeLabel r k)) (particle (destination r) (routeLabel r k))|
def hasArea {N : ℕ} (x : ConfigurationPath N) : Prop :=
  ∀ i : Fin N, ∃ A : R3, Tendsto (fun m =>
    SFLean.Full.Defs.Paths.singleLeftSum m 0 (particle x i)) atTop (𝓝 A)
def validMove {N : ℕ} (r : Move N) : Prop :=
  2 ≤ routeLength r ∧ Set.InjOn (routeLabel r) (Iio (routeLength r)) ∧
  (∀ k < routeLength r,
    source r 0 (routeLabel r k) ∈ cell (routeVertex r k) ∧
    dist (center (routeVertex r k)) (center (routeVertex r ((k+1)%routeLength r))) = 1 ∧
    dist (source r 0 (routeLabel r k)) (source r 1 (routeLabel r k)) ≤ 40 ∧
    destination r 1 (routeLabel r k) = source r 1 (routeLabel r ((k+1)%routeLength r))) ∧
  (∀ i : Fin N, destination r 0 i = source r 0 i) ∧
  (∀ i : Fin N, (∀ k < routeLength r, routeLabel r k ≠ i) →
    particle (destination r) i = particle (source r) i)

def MovePointwiseStatement : Prop :=
  ∀ (N : ℕ) (r : Move N), validMove r → hasArea (source r) → hasArea (destination r) →
    routeArea r - 57*lengthReal r-sourceAreaCost r-targetAreaCost r ≤ increment r

/-- Integrability is required separately for every signed term before integration. -/
def MoveGainStatement : Prop :=
  MovePointwiseStatement → ∀ (N : ℕ) (M : Measure (Move N)) (CB : ℝ),
    (∀ᵐ r ∂M, validMove r ∧ hasArea (source r) ∧ hasArea (destination r)) →
    Integrable increment M → Integrable routeArea M → Integrable lengthReal M →
    Integrable sourceAreaCost M → Integrable targetAreaCost M →
    (∫ r, sourceAreaCost r ∂M) ≤ CB*(∫ r, lengthReal r ∂M) →
    (∫ r, targetAreaCost r ∂M) ≤ CB*(∫ r, lengthReal r ∂M) →
    (∫ r, routeArea r-(57+2*CB)*lengthReal r ∂M) ≤ ∫ r, increment r ∂M

/-- Exact mixture identity: the outer rate measure does not depend on the resampled path. -/
def ConditionalMixtureStatement : Prop :=
  ∀ {E : Type} [MeasurableSpace E] (η : Measure E) (κ : ProbabilityTheory.Kernel E Path)
    (y : E → R3) (CB : ℝ), IsFiniteMeasure η → ProbabilityTheory.IsMarkovKernel κ → 0 ≤ CB →
    Measurable (fun p : E × Path => |bridgeArea (y p.1) p.2|) →
    (∀ᵐ e ∂η, Integrable (fun w => |bridgeArea (y e) w|) (κ e) ∧
      (∫ w, |bridgeArea (y e) w| ∂κ e) ≤ CB) →
    Integrable (fun p : E × Path => |bridgeArea (y p.1) p.2|) (η.compProd κ) ∧
    (∫ p, |bridgeArea (y p.1) p.2| ∂η.compProd κ) ≤ CB*(η univ).toReal

theorem move_gain : MoveGainStatement := by
  intro hpoint N M CB hvalid hi ha hl hs ht hsb htb
  have hb : Integrable (fun r : Move N =>
      routeArea r-57*lengthReal r-sourceAreaCost r-targetAreaCost r) M :=
    ((ha.sub (hl.const_mul 57)).sub hs).sub ht
  have hmono : (∫ r, routeArea r-57*lengthReal r-sourceAreaCost r-targetAreaCost r ∂M) ≤
      ∫ r, increment r ∂M := by
    apply integral_mono_ae hb hi
    filter_upwards [hvalid] with r hr
    exact hpoint N r hr.1 hr.2.1 hr.2.2
  have hs₂ : (∫ r : Move N, routeArea r-57*lengthReal r-sourceAreaCost r ∂M) =
      (∫ r, routeArea r-57*lengthReal r ∂M)-(∫ r, sourceAreaCost r ∂M) :=
    integral_sub (ha.sub (hl.const_mul 57)) hs
  have hs₃ : (∫ r : Move N, routeArea r-57*lengthReal r ∂M) =
      (∫ r, routeArea r ∂M)-(∫ r, 57*lengthReal r ∂M) :=
    integral_sub ha (hl.const_mul 57)
  have hsplit : (∫ r, routeArea r-57*lengthReal r-sourceAreaCost r-targetAreaCost r ∂M) =
      (∫ r, routeArea r ∂M)-57*(∫ r, lengthReal r ∂M)-
        (∫ r, sourceAreaCost r ∂M)-(∫ r, targetAreaCost r ∂M) := by
    calc
      _ = (∫ r, routeArea r-57*lengthReal r-sourceAreaCost r ∂M)-
          (∫ r, targetAreaCost r ∂M) := integral_sub ((ha.sub (hl.const_mul 57)).sub hs) ht
      _ = ((∫ r, routeArea r-57*lengthReal r ∂M)-(∫ r, sourceAreaCost r ∂M))-
          (∫ r, targetAreaCost r ∂M) := by rw [hs₂]
      _ = _ := by rw [hs₃, integral_const_mul]
  rw [hsplit] at hmono
  have hsplit' : (∫ r, routeArea r-(57+2*CB)*lengthReal r ∂M) =
      (∫ r, routeArea r ∂M)-(57+2*CB)*(∫ r, lengthReal r ∂M) := by
    calc
      _ = (∫ r, routeArea r ∂M)-(∫ r, (57+2*CB)*lengthReal r ∂M) :=
        integral_sub ha (hl.const_mul _)
      _ = _ := by rw [integral_const_mul]
  rw [hsplit']
  linarith

end SFLean.Full.NCRI
