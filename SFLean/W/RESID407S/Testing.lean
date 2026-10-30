module

public import SFLean.W.RESID407S.Pairing
public import SFLean.Full.Contrib.RESID407.Tensor
public import SFLean.W.DEDUP02.Comparison

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID407S
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219
open SFLean.Full.Contrib.RESID407
open SFLean.Full.Contrib.RESID202
open SFLean.Full.W.RESID323
open SFLean.Full.Contrib.RESID323

theorem tensor_testing {g : Geometry} {O : Set Point} {n k : ℕ}
    (v : Jet g n) (w : Jet g k) (a b : ℝ)
    (hv : ∀ u ∈ smoothCore g (-1) n O false,
      formPair (fun _ => 0) u v = (a : ℂ) * inner ℂ u.1 v.1)
    (hw : ∀ u ∈ smoothCore g (-1) k O false,
      formPair (fun _ => 0) u w = (b : ℂ) * inner ℂ u.1 w.1)
    (u : Jet g (n + k))
    (hu : u ∈ smoothCore g (-1) (n + k) O false) :
    formPair (fun _ => 0) u (THW079.tensorJet g n k v w) =
      ((a + b : ℝ) : ℂ) * inner ℂ u.1
        (THW079.tensorJet g n k v w).1 := by
  obtain ⟨f, hf, hp, hc, hs, _, hLp, hd, rfl⟩ := hu
  have hc : compactGuard g f := by cases g <;> exact hc
  change formPair (fun _ => 0) (testJet f hf hp hc)
    (THW079.tensorJet g n k v w) = _
  have hleft : (∑ p : Direction n,
      inner ℂ ((testJet f hf hp hc).2 (Fin.castAdd k p.1, p.2))
        (THW079.tensorConfig g n k w.1 (v.2 p))) =
      ∫ Y, formPair (fun _ => 0) (leftJet f hf hp hc Y) v * w.1 Y
        ∂configLaw g k := by
    simp only [formPair_zero, Finset.sum_mul]
    rw [integral_finsetSum _ (fun p _ => (left_gradient_pair f hf hp hc p (v.2 p) w.1).1)]
    exact Finset.sum_congr rfl fun p _ => (left_gradient_pair f hf hp hc p (v.2 p) w.1).2
  have hright : (∑ p : Direction k,
      inner ℂ ((testJet f hf hp hc).2 (Fin.natAdd n p.1, p.2))
        (THW079.tensorConfig g n k (w.2 p) v.1)) =
      ∫ X, formPair (fun _ => 0) (rightJet f hf hp hc X) w * v.1 X
        ∂configLaw g n := by
    simp only [formPair_zero, Finset.sum_mul]
    rw [integral_finsetSum _ (fun p _ => (right_gradient_pair f hf hp hc p v.1 (w.2 p)).1)]
    exact Finset.sum_congr rfl fun p _ => (right_gradient_pair f hf hp hc p v.1 (w.2 p)).2
  have hsplit : formPair (fun _ => 0) (testJet f hf hp hc)
      (THW079.tensorJet g n k v w) =
      (∑ p : Direction n, inner ℂ ((testJet f hf hp hc).2 (Fin.castAdd k p.1,p.2))
        (THW079.tensorConfig g n k w.1 (v.2 p))) +
      ∑ p : Direction k, inner ℂ ((testJet f hf hp hc).2 (Fin.natAdd n p.1,p.2))
        (THW079.tensorConfig g n k (w.2 p) v.1) := by
    simp only [formPair_zero, THW079.tensorJet, Fintype.sum_prod_type,
      Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  rw [hsplit, hleft, hright]
  simp_rw [hv _ (leftJet_mem f hf hp hc hs _),
    hw _ (rightJet_mem f hf hp hc hs _), mul_assoc]
  rw [integral_const_mul, integral_const_mul,
    ← (left_scalar_pair f hf hp hc v.1 w.1).2,
    ← (right_scalar_pair f hf hp hc v.1 w.1).2]
  change (a : ℂ) * inner ℂ (testJet f hf hp hc).1
      (THW079.tensorConfig g n k w.1 v.1) +
    (b : ℂ) * inner ℂ (testJet f hf hp hc).1
      (THW079.tensorConfig g n k w.1 v.1) =
    ((a + b : ℝ) : ℂ) * inner ℂ (testJet f hf hp hc).1
      (THW079.tensorConfig g n k w.1 v.1)
  push_cast
  ring

theorem LocalTensorCoreTestingStatement_holds : LocalTensorCoreTestingStatement := by
  intro g hg O hO a v he n
  have hbase (k : ℕ) (u : Jet g 1)
      (hu : u ∈ smoothCore g (-1) 1 O false) :
      formPair (fun _ => 0) u (v k) = (a k : ℂ) * inner ℂ u.1 (v k).1 := by
    rw [formPair_zero]
    apply (he.2.2 k).2
    have h : u ∈ formDomain g (-1) 1 O false := subset_closure hu
    rw [DEDUP02.oneParticle_formDomain_eq] at h
    exact h
  suffices hh : ∀ m, ∀ u ∈ smoothCore g (-1) (n+1) O false,
      formPair (fun _ => 0) u (productJet v n m) =
        (productEnergy a m : ℂ) * inner ℂ u.1 (productJet v n m).1 by
    simpa only [formPair_zero, productEnergy] using hh
  induction n with
  | zero =>
    intro m u hu
    simpa [productJet, productEnergy] using hbase (m 0) u hu
  | succ n ih =>
    intro m u hu
    have h := tensor_testing (productJet v n (Fin.init m))
      (v (m (Fin.last (n + 1)))) (productEnergy a (Fin.init m))
      (a (m (Fin.last (n + 1)))) (ih (Fin.init m))
      (hbase (m (Fin.last (n + 1)))) u hu
    have henergy : productEnergy a m = productEnergy a (Fin.init m) +
        a (m (Fin.last (n + 1))) := by
      exact Fin.sum_univ_castSucc (fun i => a (m i))
    simpa only [productJet, henergy] using h

end SFLean.Full.W.RESID407S
