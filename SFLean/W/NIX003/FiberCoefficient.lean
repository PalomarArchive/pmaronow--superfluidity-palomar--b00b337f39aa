module

public import SFLean.W.NIX003.Carrier
public import SFLean.W.NIX003.Pairing

@[expose] public section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.NIX003
open SFLean.Full.Operators SFLean.Full.Normal

theorem oldPermute_insert {n : ℕ} {L : Length} (σ : Equiv.Perm (Fin n))
    (X : Configuration n L) (y : Torus L) :
    oldPermute σ (insert X y) = insert (torusPermute σ X) y := by
  rfl

theorem tail_insert {n : ℕ} {L : Length} (X : Configuration n L) (y : Torus L) :
    tailConfiguration (insert X y) = X := by
  rfl

theorem trialFunction_insert (n : ℕ) (L : Length) (a : ℝ) (k : ℕ) (p : Fin 3 → ℤ)
    (X : Configuration n L) (y : Torus L) :
    trialFunction n L a k p (insert X y) =
      scalar (eigenJet n L a k) X * insertionWeight n L a p (X, y) := by
  unfold trialFunction orbitalFunction insertionWeight
  rw [tail_insert]
  simp only [SFLean.Full.Normal.insert, Fin.cons_zero, mul_assoc]

theorem coefficient_mem_physical (n : ℕ) (L : Length) (a : ℝ) (p : Fin 3 → ℤ)
    (u : physicalSpace (distinguishedDomain n L a)) :
    asL2 (torusLaw n L) (coefficient n L a p (u : TorusL2 (n + 1) L)) ∈
      physicalSpace (torusFormDomain n L a) := by
  letI := singleLaw_finite L
  letI := SFLean.Full.W.OPW009.torusLaw_finite n L
  have hu := (mem_distinguishedPhysicalModule (u : TorusL2 (n + 1) L)).mp
    (distinguishedSpace_subset u.property)
  have hc := coefficient_memLp n L a p (u : TorusL2 (n + 1) L)
  rw [asL2_eq_toLp hc]
  change hc.toLp _ ∈ (torusSpace n L a : Set (TorusL2 n L))
  rw [SFLean.Full.W.OPW009.TorusCarrierDensityStatement_holds n L a (allowed_isOpen _ _ _)]
  constructor
  · have hs := Measure.ae_ae_of_ae_prod
      ((insert_measurePreserving n L).quasiMeasurePreserving.ae hu.1)
    filter_upwards [hc.coeFn_toLp, hs] with X hX hsupport
    intro hout
    rw [hX]
    apply integral_eq_zero_of_ae
    filter_upwards [hsupport] with y hy
    have hout' : insert X y ∉ torusAllowed (n + 1) L a := by
      intro hallowed
      apply hout
      intro i j hij
      exact hallowed i.succ j.succ (by simpa only [ne_eq, Fin.succ_inj] using hij)
    simp only [hy hout', mul_zero, Pi.zero_apply]
  · intro σ
    have hs := Measure.ae_ae_of_ae_prod
      ((insert_measurePreserving n L).quasiMeasurePreserving.ae_eq_comp (hu.2 σ))
    filter_upwards [hc.coeFn_toLp,
      (SFLean.Full.W.OPW009.torusPermute_measurePreserving σ).quasiMeasurePreserving.ae_eq_comp
        hc.coeFn_toLp, hs] with X hX hperm hsym
    dsimp only [Function.comp_apply] at hperm hsym
    rw [hperm, hX]
    apply integral_congr_ae
    filter_upwards [hsym] with y hy
    rw [orbital_permute]
    rw [oldPermute_insert] at hy
    rw [hy]

theorem coefficient_inner (n : ℕ) (L : Length) (a : ℝ) (k : ℕ) (p : Fin 3 → ℤ)
    (u : TorusL2 (n + 1) L) :
    inner ℂ (scalar (trialJet n L a k p)) u =
      inner ℂ (scalar (eigenJet n L a k))
        (asL2 (torusLaw n L) (coefficient n L a p u)) :=
  insertion_inner n L a p (scalar (eigenJet n L a k)) u

theorem FiberCoefficientStatement_holds : SFLean.Full.Normal.FiberCoefficientStatement := by
  intro n _ L a _ _ _ u p
  exact ⟨coefficient_memLp n L a p (u : TorusL2 (n + 1) L),
    coefficient_mem_physical n L a p u, fun k => coefficient_inner n L a k p u⟩

end SFLean.Full.W.NIX003
