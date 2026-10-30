module

public import SFLean.W.RESID323.ConfigPairing

@[expose] public section

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology BigOperators ContDiff

namespace SFLean.Full.W.RESID323
open SFLean.Full.Thermal.Energy
open SFLean.Full.Contrib.RESID219
open SFLean.Full.Contrib.RESID323

theorem tensor_testing (U : Set Point) {n k : ℕ}
    (v : Jet (.container U) n) (w : Jet (.container U) k) (a b : ℝ)
    (hv : ∀ u ∈ smoothCore (.container U) (-1) n univ false,
      formPair (fun _ => 0) u v = (a : ℂ) * inner ℂ u.1 v.1)
    (hw : ∀ u ∈ smoothCore (.container U) (-1) k univ false,
      formPair (fun _ => 0) u w = (b : ℂ) * inner ℂ u.1 w.1)
    (u : Jet (.container U) (n + k))
    (hu : u ∈ smoothCore (.container U) (-1) (n + k) univ false) :
    formPair (fun _ => 0) u (THW079.tensorJet (.container U) n k v w) =
      ((a + b : ℝ) : ℂ) * inner ℂ u.1
        (THW079.tensorJet (.container U) n k v w).1 := by
  obtain ⟨f, hf, _, hc, hs, _, hLp, hd, rfl⟩ := hu
  change formPair (fun _ => 0) (compactJet U f hf hc)
    (THW079.tensorJet (.container U) n k v w) = _
  have hleft : (∑ p : Direction n,
      inner ℂ ((compactJet U f hf hc).2 (Fin.castAdd k p.1, p.2))
        (THW079.tensorConfig (.container U) n k w.1 (v.2 p))) =
      ∫ Y, formPair (fun _ => 0) (leftTestJet U f hf hc Y) v * w.1 Y
        ∂configLaw (.container U) k := by
    simp only [formPair_zero, Finset.sum_mul]
    rw [integral_finsetSum _ (fun p _ => (left_gradient_pair U f hf hc p (v.2 p) w.1).1)]
    exact Finset.sum_congr rfl fun p _ => (left_gradient_pair U f hf hc p (v.2 p) w.1).2
  have hright : (∑ p : Direction k,
      inner ℂ ((compactJet U f hf hc).2 (Fin.natAdd n p.1, p.2))
        (THW079.tensorConfig (.container U) n k (w.2 p) v.1)) =
      ∫ X, formPair (fun _ => 0) (rightTestJet U f hf hc X) w * v.1 X
        ∂configLaw (.container U) n := by
    simp only [formPair_zero, Finset.sum_mul]
    rw [integral_finsetSum _ (fun p _ => (right_gradient_pair U f hf hc p v.1 (w.2 p)).1)]
    exact Finset.sum_congr rfl fun p _ => (right_gradient_pair U f hf hc p v.1 (w.2 p)).2
  have hsplit : formPair (fun _ => 0) (compactJet U f hf hc)
      (THW079.tensorJet (.container U) n k v w) =
      (∑ p : Direction n, inner ℂ ((compactJet U f hf hc).2 (Fin.castAdd k p.1,p.2))
        (THW079.tensorConfig (.container U) n k w.1 (v.2 p))) +
      ∑ p : Direction k, inner ℂ ((compactJet U f hf hc).2 (Fin.natAdd n p.1,p.2))
        (THW079.tensorConfig (.container U) n k (w.2 p) v.1) := by
    simp only [formPair_zero, THW079.tensorJet, Fintype.sum_prod_type,
      Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right]
  rw [hsplit, hleft, hright]
  simp_rw [hv _ (leftTestJet_mem U f hf hc hs _),
    hw _ (rightTestJet_mem U f hf hc hs _), mul_assoc]
  rw [integral_const_mul, integral_const_mul,
    ← (left_scalar_pair U f hf hc v.1 w.1).2,
    ← (right_scalar_pair U f hf hc v.1 w.1).2]
  change (a : ℂ) * inner ℂ (compactJet U f hf hc).1
      (THW079.tensorConfig (.container U) n k w.1 v.1) +
    (b : ℂ) * inner ℂ (compactJet U f hf hc).1
      (THW079.tensorConfig (.container U) n k w.1 v.1) =
    ((a + b : ℝ) : ℂ) * inner ℂ (compactJet U f hf hc).1
      (THW079.tensorConfig (.container U) n k w.1 v.1)
  push_cast
  ring

theorem CoreTensorTestingStatement_holds : CoreTensorTestingStatement := by
  intro U _ a v he n
  have hbase (k : ℕ) (u : Jet (.container U) 1)
      (hu : u ∈ smoothCore (.container U) (-1) 1 univ false) :
      formPair (fun _ => 0) u (v k) = (a k : ℂ) * inner ℂ u.1 (v k).1 := by
    apply (he k).2
    have h : u ∈ formDomain (.container U) (-1) 1 univ false := subset_closure hu
    rw [DEDUP02.oneParticle_formDomain_eq] at h ⊢
    exact h
  induction n with
  | zero =>
    intro m u hu
    simpa [productJet, productEnergy] using hbase (m 0) u hu
  | succ n ih =>
    intro m u hu
    have h := tensor_testing U (productJet v n (Fin.init m))
      (v (m (Fin.last (n + 1)))) (productEnergy a (Fin.init m))
      (a (m (Fin.last (n + 1)))) (ih (Fin.init m))
      (hbase (m (Fin.last (n + 1)))) u hu
    have henergy : productEnergy a m = productEnergy a (Fin.init m) +
        a (m (Fin.last (n + 1))) := by
      exact Fin.sum_univ_castSucc (fun i => a (m i))
    simpa only [productJet, henergy] using h

end SFLean.Full.W.RESID323
