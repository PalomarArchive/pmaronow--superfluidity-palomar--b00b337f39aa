module

public import SFLean.Full.Slabs.Basic

@[expose] public section

/-! Total concatenation with a fixed value on incompatible tuples.
The defining equations use π_j ∘ ... ∘ π_1, in the manuscript's order.
No continuity or measurability claim is built into the data.
-/
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace SFLean.Full.Slabs
open SFLean.Full.Defs.Paths
variable {N : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] {β δ : Duration}

def prefixPermutation {J : ℕ} (p : Fin J → Slab N X) (m : ℕ) : Equiv.Perm (Fin N) :=
  (List.range m).foldl (fun σ k =>
    if hk : k < J then codeEquiv (p ⟨k, hk⟩).1 * σ else σ) 1
def prefixDuration (β δ : Duration) (j : Fin (slabCount β δ)) : ℝ :=
  ∑ k : Fin (slabCount β δ), if k.val < j.val then (slabDuration β δ k).val else 0
def clampTime (t : ℝ) : Time :=
  ⟨max 0 (min 1 t), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
def globalTime (β δ : Duration) (j : Fin (slabCount β δ)) (u : Time) : Time :=
  clampTime ((prefixDuration β δ j + (slabDuration β δ j).val * u.val) / β.val)
def Joins (β δ : Duration) (p : Pieces N X β δ) (x : SlabPath N X) : Prop :=
  ∀ (j : Fin (slabCount β δ)) (u : Time) (i : Fin N),
    x (globalTime β δ j u) i = (p j).2 u (prefixPermutation p j.val i)
def Compatible (β δ : Duration) (w : Decomposed N X β δ) : Prop :=
  ∀ j : Fin (slabCount β δ),
    (w.2 j).2 zeroTime = w.1 j ∧
    (w.2 j).2 oneTime = fun i => w.1 (nextIndex j) ((w.2 j).1.val i)

def catPath (G : Gas N X) (β δ : Duration) (w : Decomposed N X β δ) : SlabPath N X := by
  classical
  exact if h : ∃ x, Joins β δ w.2 x then h.choose
    else ContinuousMap.const Time (fun _ => G.point)
def Cat (G : Gas N X) (β δ : Duration) (w : Decomposed N X β δ) : Slab N X :=
  (⟨prefixPermutation w.2 (slabCount β δ), (prefixPermutation w.2 (slabCount β δ)).bijective⟩,
    catPath G β δ w)

/-- Sum.inl () represents the absent remainder, including when β/δ is integral. -/
def remainderPiece (β δ : Duration) (w : Decomposed N X β δ) : (Unit ⊕ Slab N X) :=
  if hr : 0 < remainder β δ then
    Sum.inr (w.2 ⟨fullCount β δ, by simp [slabCount, hr]⟩) else Sum.inl ()
def scalarPiece (G : Gas N X) (v : R3) (d : Slab N X) : ℝ := inner ℝ v (G.piece d)
def scalarRemainder (G : Gas N X) (v : R3) (z : Cuts N X β δ × (Unit ⊕ Slab N X)) : ℝ :=
  match z.2 with
  | .inl _ => 0
  | .inr d => scalarPiece G v d

def ScheduleStatement : Prop :=
  ∀ (β δ : Duration), δ.val ≤ β.val →
    1 ≤ fullCount β δ ∧ 0 ≤ remainder β δ ∧ remainder β δ < δ.val ∧
    (∑ j : Fin (slabCount β δ), (slabDuration β δ j).val) = β.val ∧
    (∀ j : Fin (fullCount β δ), slabDuration β δ (fullIndex β δ j) = δ) ∧
    (remainder β δ = 0 → slabCount β δ = fullCount β δ)

def EndpointSupportStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val →
    ∀ᵐ w ∂decomposedLaw G β δ, Compatible β δ w
def CatGluingStatement : Prop :=
  ∀ (N : ℕ) (X : Type) [TopologicalSpace X] [MeasurableSpace X] [T2Space X]
    (G : Gas N X) (β δ : Duration), δ.val ≤ β.val →
    ScheduleStatement → ∀ w : Decomposed N X β δ, Compatible β δ w →
    Joins β δ w.2 (catPath G β δ w)
def CatMeasurableStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val → Measurable (Cat G β δ)
def CatLawStatement : Prop := Physical fun _ _ _ _ G =>
  ∀ (β δ : Duration), δ.val ≤ β.val →
    (decomposedLaw G β δ).map (Cat G β δ) = G.law β

theorem remainderPiece_eq_empty (β δ : Duration) (h : remainder β δ = 0)
    (w : Decomposed N X β δ) : remainderPiece β δ w = Sum.inl () := by
  simp [remainderPiece, h]

theorem scalarRemainder_empty (G : Gas N X) (v : R3) (c : Cuts N X β δ) :
    scalarRemainder G v (c, Sum.inl ()) = 0 := rfl

end SFLean.Full.Slabs
