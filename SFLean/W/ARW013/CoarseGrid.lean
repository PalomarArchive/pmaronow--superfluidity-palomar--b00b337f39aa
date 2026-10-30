module

public import SFLean.Full.Area.AlgebraProofs
public import SFLean.Full.Area.MomentNodes

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ARW013
open SFLean.Full.Defs.Paths SFLean.Full.Area

theorem meshTime_refine (n m k : ℕ) (h : n ≤ m) :
    meshTime n k = meshTime m (k * 2^(m-n)) := by
  apply Subtype.ext
  simp only [meshTime, Nat.cast_mul, Nat.cast_pow]
  have hp : (2 : ℝ)^m = 2^n * 2^(m-n) := by
    rw [← pow_add, show n + (m-n) = m by omega]
  rw [hp]
  congr 1
  field_simp
  norm_num

def coarseVertices (n m : ℕ) (h : n ≤ m) (v : Fin (2^m+1) → R3) :
    Fin (2^n+1) → R3 :=
  fun k => v ⟨k.val * 2^(m-n), by
    have hk : k.val ≤ 2^n := Nat.le_of_lt_succ k.isLt
    have hp : 2^n * 2^(m-n) = 2^m := by
      rw [← pow_add, show n + (m-n) = m by omega]
    exact Nat.lt_succ_of_le (hp ▸ Nat.mul_le_mul_right _ hk)⟩

theorem coarseVertices_dyadic (n m : ℕ) (h : n ≤ m) (x : Path) :
    coarseVertices n m h (dyadicVertices m x) = dyadicVertices n x := by
  funext k
  exact congrArg x (meshTime_refine n m k.val h).symm

def coarseLeftSum (n m : ℕ) (h : n ≤ m) (a : R3) (v : Fin (2^m+1) → R3) : R3 :=
  polygonSum (coarseVertices n m h v) a

theorem coarseLeftSum_dyadic (n m : ℕ) (h : n ≤ m) (a : R3) (x : Path) :
    coarseLeftSum n m h a (dyadicVertices m x) = singleLeftSum n a x := by
  rw [coarseLeftSum, coarseVertices_dyadic, dyadic_polygon]
  rfl

def coarseIncrement (l m : ℕ) (h : l < m) (a : R3) (v : Fin (2^m+1) → R3) : R3 :=
  coarseLeftSum (l+1) m h a v - coarseLeftSum l m (Nat.le_of_lt h) a v

theorem coarseIncrement_dyadic (l m : ℕ) (h : l < m) (a : R3) (x : Path) :
    coarseIncrement l m h a (dyadicVertices m x) = areaIncrement l a x := by
  simp only [coarseIncrement, coarseLeftSum_dyadic, areaIncrement]

def detailIncrement (m : ℕ) (v : Fin (2^m+1) → R3) (r : Fin (2^m) → R3) : R3 :=
  (1/2 : ℝ) • ∑ k : Fin (2^m), cross3 (r k) (v k.succ - v k.castSucc)

theorem detailIncrement_dyadic (h : AreaIncrementIdentityStatement)
    (m : ℕ) (a : R3) (x : Path) :
    detailIncrement m (dyadicVertices m x) (midpointResidual m x) =
      areaIncrement m a x := by
  exact (h m a x).symm

theorem cross3_neg_left (r v : R3) : cross3 (-r) v = -cross3 r v := by
  ext i
  fin_cases i <;> simp [cross3, crossProduct]

theorem detailIncrement_neg (m : ℕ) (v : Fin (2^m+1) → R3) (r : Fin (2^m) → R3) :
    detailIncrement m v (-r) = -detailIncrement m v r := by
  simp only [detailIncrement, Pi.neg_apply, cross3_neg_left, Finset.sum_neg_distrib,
    smul_neg]

theorem continuous_cross3 : Continuous (fun p : R3 × R3 => cross3 p.1 p.2) := by
  unfold cross3 crossProduct
  fun_prop

theorem continuous_coarseIncrement (l m : ℕ) (h : l < m) (a : R3) :
    Continuous (coarseIncrement l m h a) := by
  unfold coarseIncrement coarseLeftSum polygonSum coarseVertices cross3 crossProduct
  fun_prop

theorem continuous_detailIncrement (m : ℕ) :
    Continuous (fun p : (Fin (2^m+1) → R3) × (Fin (2^m) → R3) =>
      detailIncrement m p.1 p.2) := by
  unfold detailIncrement cross3 crossProduct
  fun_prop

theorem continuous_dyadicVertices (m : ℕ) : Continuous (dyadicVertices m) := by
  unfold dyadicVertices
  fun_prop

theorem continuous_midpointResidual (m : ℕ) : Continuous (midpointResidual m) := by
  unfold midpointResidual
  fun_prop

end SFLean.Full.W.ARW013
