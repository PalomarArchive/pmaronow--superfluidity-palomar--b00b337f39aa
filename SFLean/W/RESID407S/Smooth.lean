module

public import SFLean.W.RESID323.TestSlices
public import SFLean.W.THW003.Smooth
public import SFLean.W.THW045.Periodic

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID407S
open SFLean.Full.Thermal.Energy

def compactGuard (g : Geometry) {j : ℕ} (f : Config j → ℂ) : Prop :=
  match g with
  | .torus _ => True
  | .container _ => HasCompactSupport f

theorem smooth_memLp {g : Geometry} {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : periodic g j f) (hc : compactGuard g f) :
    MemLp f 2 (configLaw g j) := by
  cases g with
  | container U => exact RESID323.compact_memLp U hf hc
  | torus L =>
    let : IsFiniteMeasure (THW003.quotientLaw j L) := by
      dsimp [THW003.quotientLaw]
      infer_instance
    let F := f ∘ OAI.HardSphere.representative j L
    have he : F ∘ OAI.HardSphere.project j L = f :=
      funext (THW003.periodic_descent hp)
    have hF : Continuous F := OAI.HardSphere.continuous_of_continuous_lift
      (by rw [← he] at hf; exact hf.continuous)
    have hm : MemLp F 2 (THW003.quotientLaw j L) :=
      hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
    simpa only [he] using hm.comp_measurePreserving (THW003.project_preserving j L)

theorem smooth_derivative_memLp {g : Geometry} {j : ℕ} {f : Config j → ℂ}
    (hf : ContDiff ℝ ∞ f) (hp : periodic g j f) (hc : compactGuard g f)
    (p : Direction j) : MemLp (derivative j f p) 2 (configLaw g j) := by
  apply smooth_memLp
  · exact hf.fderiv_right (by simp) |>.clm_apply contDiff_const
  · cases g with
    | container U => trivial
    | torus L => exact THW045.periodic_derivative L hp p
  · cases g with
    | torus L => trivial
    | container U => exact hc.fderiv_apply (𝕜 := ℝ) _

def testJet {g : Geometry} {j : ℕ} (f : Config j → ℂ)
    (hf : ContDiff ℝ ∞ f) (hp : periodic g j f) (hc : compactGuard g f) : Jet g j :=
  ((smooth_memLp hf hp hc).toLp f,
    fun p => (smooth_derivative_memLp hf hp hc p).toLp _)

theorem testJet_mem {g : Geometry} {j : ℕ} {O : Set Point} {r : ℝ}
    (f : Config j → ℂ) (hf : ContDiff ℝ ∞ f) (hp : periodic g j f)
    (hc : compactGuard g f) (hs : tsupport f ⊆ allowed g r j O) :
    testJet f hf hp hc ∈ smoothCore g r j O false := by
  refine ⟨f, hf, hp, ?_, hs, by simp, _, _, rfl⟩
  cases g <;> exact hc

theorem periodic_append_right {g : Geometry} {n k : ℕ} {f : Config (n+k) → ℂ}
    (hp : periodic g (n+k) f) (X : Config n) :
    periodic g k (fun Y => f (Fin.append X Y)) := by
  cases g with
  | container U => trivial
  | torus L =>
    intro z Y
    have h := hp (Fin.append 0 z) (Fin.append X Y)
    have heq : Fin.append X (fun q c => Y q c + L.val * (z q c : ℝ)) =
        (fun q c => Fin.append X Y q c + L.val * (Fin.append 0 z q c : ℝ)) := by
      ext q c
      induction q using Fin.addCases <;> simp
    exact (congrArg f heq).trans h

theorem compact_append_left {g : Geometry} {n k : ℕ} {f : Config (n+k) → ℂ}
    (hc : compactGuard g f) (Y : Config k) :
    compactGuard g (fun X => f (Fin.append X Y)) := by
  cases g with
  | torus L => trivial
  | container U =>
    exact hc.comp_isClosedEmbedding (THW008.isClosedEmbedding_append_left n k Y)

theorem compact_append_right {g : Geometry} {n k : ℕ} {f : Config (n+k) → ℂ}
    (hc : compactGuard g f) (X : Config n) :
    compactGuard g (fun Y => f (Fin.append X Y)) := by
  cases g with
  | torus L => trivial
  | container U =>
    exact hc.comp_isClosedEmbedding (RESID323.isClosedEmbedding_append_right n k X)

def leftJet {g : Geometry} {n k : ℕ} (f : Config (n+k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hp : periodic g (n+k) f) (hc : compactGuard g f)
    (Y : Config k) : Jet g n :=
  testJet (fun X => f (Fin.append X Y))
    (hf.comp (THW008.contDiff_append_left n k Y)) (THW008.periodic_append hp Y)
    (compact_append_left hc Y)

def rightJet {g : Geometry} {n k : ℕ} (f : Config (n+k) → ℂ)
    (hf : ContDiff ℝ ∞ f) (hp : periodic g (n+k) f) (hc : compactGuard g f)
    (X : Config n) : Jet g k :=
  testJet (fun Y => f (Fin.append X Y))
    (hf.comp (RESID323.contDiff_append_right n k X)) (periodic_append_right hp X)
    (compact_append_right hc X)

theorem leftJet_mem {g : Geometry} {n k : ℕ} {O : Set Point} {r : ℝ}
    (f : Config (n+k) → ℂ) (hf : ContDiff ℝ ∞ f) (hp : periodic g (n+k) f)
    (hc : compactGuard g f) (hs : tsupport f ⊆ allowed g r (n+k) O) (Y : Config k) :
    leftJet f hf hp hc Y ∈ smoothCore g r n O false := by
  apply testJet_mem
  intro X hX
  have h := hs (tsupport_comp_subset_preimage f
    (Fin.continuous_append n k |>.comp (continuous_id.prodMk continuous_const)) hX)
  constructor
  · intro q
    simpa using h.1 (Fin.castAdd k q)
  · intro i j hij
    simpa using h.2 (Fin.castAdd k i) (Fin.castAdd k j) (by simpa using hij)

theorem rightJet_mem {g : Geometry} {n k : ℕ} {O : Set Point} {r : ℝ}
    (f : Config (n+k) → ℂ) (hf : ContDiff ℝ ∞ f) (hp : periodic g (n+k) f)
    (hc : compactGuard g f) (hs : tsupport f ⊆ allowed g r (n+k) O) (X : Config n) :
    rightJet f hf hp hc X ∈ smoothCore g r k O false := by
  apply testJet_mem
  intro Y hY
  have h := hs (tsupport_comp_subset_preimage f
    (Fin.continuous_append n k |>.comp (continuous_const.prodMk continuous_id)) hY)
  constructor
  · intro q
    simpa using h.1 (Fin.natAdd n q)
  · intro i j hij
    simpa using h.2 (Fin.natAdd n i) (Fin.natAdd n j) (by simpa using hij)

end SFLean.Full.W.RESID407S
