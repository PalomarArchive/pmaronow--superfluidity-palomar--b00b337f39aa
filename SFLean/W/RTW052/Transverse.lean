module

public import SFLean.W.RTW052.Kernel
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

noncomputable section
open scoped BigOperators Classical
open SFLean.Full.Routes
namespace SFLean.Full.W.RTW052

def plane {K : ℕ} (t : ZMod K) (w : Fin 2 → ZMod K) : Cell K :=
  ⟨![t, w 0, w 1]⟩

def coordinateWeight {K : ℕ} (a : ℝ) (t : ZMod K) (P : List (Cell K)) : ℝ :=
  (P.map fun z => lineKernel a t (z.coord 0)).sum

lemma coordinateWeight_nonneg {K : ℕ} (a : ℝ) (t : ZMod K)
    (P : List (Cell K)) : 0 ≤ coordinateWeight a t P := by
  exact List.sum_nonneg (fun z hz => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hz
    exact lineKernel_nonneg _ _ _)

lemma coordGap_le {K : ℕ} (x y : Cell K) (i : Fin 3) :
    gap K (x.coord i) (y.coord i) ≤ Routes.dist x y := by
  have h : coordDist x y i ≤ Routes.dist x y :=
    Finset.le_sup (f := coordDist x y) (Finset.mem_univ i)
  convert h using 1
  cases K <;> rfl

lemma kernel_dist_le {K : ℕ} {a : ℝ} (ha : 0 < a) (x y : Cell K) :
    kernel (a/3) (Routes.dist x y) ≤
      lineKernel a (x.coord 0) (y.coord 0) *
      lineKernel a (x.coord 1) (y.coord 1) *
      lineKernel a (x.coord 2) (y.coord 2) := by
  unfold lineKernel kernel
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h0 : (gap K (x.coord 0) (y.coord 0) : ℝ) ≤ Routes.dist x y :=
    Nat.cast_le.mpr (coordGap_le x y 0)
  have h1 : (gap K (x.coord 1) (y.coord 1) : ℝ) ≤ Routes.dist x y :=
    Nat.cast_le.mpr (coordGap_le x y 1)
  have h2 : (gap K (x.coord 2) (y.coord 2) : ℝ) ≤ Routes.dist x y :=
    Nat.cast_le.mpr (coordGap_le x y 2)
  calc
    _ = -(3 * (Routes.dist x y : ℝ)) / a := by ring
    _ ≤ (-((gap K (x.coord 0) (y.coord 0) : ℝ)) -
      (gap K (x.coord 1) (y.coord 1) : ℝ) -
      (gap K (x.coord 2) (y.coord 2) : ℝ)) / a :=
        div_le_div_of_nonneg_right (by linarith) ha.le
    _ = _ := by ring

lemma sum_two_coordinates_le {K : ℕ} {a : ℝ} (ha : 0 < a)
    (F : Finset (Fin 2 → ZMod K)) (y z : ZMod K) :
    (∑ w ∈ F, lineKernel a (w 0) y * lineKernel a (w 1) z) ≤ (lineMass a)^2 := by
  let A := F.image (fun w => w 0)
  let B := F.image (fun w => w 1)
  have hinj : Set.InjOn (fun w : Fin 2 → ZMod K => (w 0, w 1)) F := by
    intro u hu v hv h
    funext i
    fin_cases i
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have hsub : F.image (fun w => (w 0, w 1)) ⊆ A ×ˢ B := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨w, hw, rfl⟩,
      Finset.mem_image.mpr ⟨w, hw, rfl⟩⟩
  have hsum := Finset.sum_le_sum_of_injOn (fun w : Fin 2 → ZMod K => (w 0, w 1))
    hinj hsub (fun _ _ => le_rfl)
    (fun p _ _ => mul_nonneg (lineKernel_nonneg a p.1 y) (lineKernel_nonneg a p.2 z))
  calc
    _ ≤ ∑ p ∈ A ×ˢ B, lineKernel a p.1 y * lineKernel a p.2 z := hsum
    _ = (∑ u ∈ A, lineKernel a u y) * (∑ v ∈ B, lineKernel a v z) := by
      rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ lineMass a * lineMass a := mul_le_mul
      (sum_lineKernel_le ha A y) (sum_lineKernel_le ha B z)
      (Finset.sum_nonneg fun _ _ => lineKernel_nonneg _ _ _) (lineMass_nonneg a)
    _ = _ := (pow_two _).symm

lemma sum_plane_kernel_le {K : ℕ} {a : ℝ} (ha : 0 < a)
    (F : Finset (Fin 2 → ZMod K)) (t : ZMod K) (y : Cell K) :
    (∑ w ∈ F, kernel (a/3) (Routes.dist (plane t w) y)) ≤
      (lineMass a)^2 * lineKernel a t (y.coord 0) := by
  calc
    _ ≤ ∑ w ∈ F, lineKernel a t (y.coord 0) *
        lineKernel a (w 0) (y.coord 1) * lineKernel a (w 1) (y.coord 2) :=
      Finset.sum_le_sum (fun w _ => kernel_dist_le ha (plane t w) y)
    _ = lineKernel a t (y.coord 0) *
        ∑ w ∈ F, lineKernel a (w 0) (y.coord 1) * lineKernel a (w 1) (y.coord 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      ring
    _ ≤ lineKernel a t (y.coord 0) * (lineMass a)^2 :=
      mul_le_mul_of_nonneg_left (sum_two_coordinates_le ha F _ _) (lineKernel_nonneg _ _ _)
    _ = _ := mul_comm _ _

lemma sum_softTest_le {K : ℕ} (Rc : ℕ) (hRc : 1 ≤ Rc)
    (F : Finset (Fin 2 → ZMod K)) (t : ZMod K) (P : List (Cell K)) :
    (∑ w ∈ F, softTest Rc P (plane t w)) ≤
      (lineMass (3*Rc))^2 * coordinateWeight (3*Rc) t P := by
  have ha : 0 < (3 : ℝ) * Rc := by positivity
  have he (n : ℕ) : kernel (((3 : ℝ)*Rc)/3) n =
      Real.exp (-(n : ℝ)/Rc) := by simp [kernel]
  induction P with
  | nil => simp [softTest, coordinateWeight]
  | cons y P ih =>
    simp only [softTest, List.map_cons, List.sum_cons, Finset.sum_add_distrib] at *
    have hy := sum_plane_kernel_le ha F t y
    simp only [he] at hy
    simpa only [coordinateWeight, List.map_cons, List.sum_cons, mul_add] using add_le_add hy ih

end SFLean.Full.W.RTW052
