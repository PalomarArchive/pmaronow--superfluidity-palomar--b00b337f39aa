module

public import SFLean.W.WRX012.Enumeration
public import SFLean.W.WRX012.Eigenvectors
public import SFLean.Full.Operators.Fix.Reuse.OPW005.TorusTestLinearity
public import SFLean.Full.Operators.Easy

@[expose] public section

noncomputable section
set_option autoImplicit false

open Set
open scoped BigOperators
open SFLean.Full.Operators SFLean.Full.Response
open SFLean.Full.Operators.Fix.Reuse.OPW064

namespace SFLean.Full.W.WRX012

theorem GroupedSpectralEnumerationStatement_holds :
    SFLean.Full.Response.GroupedSpectralEnumerationStatement := by
  classical
  intro hspec hmult hheat N hN L a ha hne
  obtain ⟨u, hu⟩ := hspec N hN L a ha hne 0
  have hu' : IsMinmaxEigenfamily (torusFormDomain N L a) kinetic kineticPair u := by
    simpa only [twisted_zero, twistedPair_zero] using hu
  let D := torusFormDomain N L a
  let e (n : ℕ) := (minmax scalar D kinetic n).toReal
  have hfam : IsEigenfamily D kineticPair e u := hu'.2
  obtain ⟨E, hE, d, hd, q, hq, heq⟩ :=
    finite_fiber_enumeration e hfam.2.2.2.1 (hmult hspec hheat N hN L a ha hne)
  let B : EnergyBlocks N L a :=
    { energy := E
      size := d
      vector := fun k j => u (q k j)
      momentum := fun _ _ => 0 }
  have hqi (k : ℕ) : Function.Injective (q k) := by
    intro i j hij
    have hh : (⟨k, i⟩ : Σ k, Fin (d k)) = ⟨k, j⟩ := hq.1 hij
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  have hcover (k n : ℕ) (hn : e n = E k) : ∃ j, q k j = n := by
    obtain ⟨⟨l, j⟩, hj⟩ := hq.2 n
    change q l j = n at hj
    have hl : l = k := hE.injective (by rw [← heq l j, hj, hn])
    subst l
    exact ⟨j, hj⟩
  have hnonneg : ∀ n, 0 ≤ e n :=
    eigenfamily_lowerBound D kinetic kineticPair e u 0 (kineticPairLaws D) hfam
      (fun w _ => by simpa using kinetic_nonnegative w)
  let Q := (SFLean.Full.Operators.Fix.Reuse.OPW005.torusSmoothSubmodule N L a).topologicalClosure
  have hQ : (Q : Set (TorusJet N L)) = D := rfl
  have hmemQ (k : ℕ) (j : Fin (d k)) : u (q k j) ∈ Q := by
    change u (q k j) ∈ D
    exact hfam.1 _
  have hblockmem (k : ℕ) (c : Fin (B.size k) → ℂ) : blockJet B k c ∈ D := by
    change (∑ j, c j • u (q k j)) ∈ D
    rw [← hQ]
    exact Q.sum_mem fun j _ => Q.smul_mem _ (hmemQ k j)
  have hblockweak (k : ℕ) (c : Fin (B.size k) → ℂ) (v : TorusJet N L) (hv : v ∈ D) :
      kineticPair v (blockJet B k c) =
        (E k : ℂ) * inner ℂ (scalar v) (blockScalar B k c) := by
    let z (j : Fin (d k)) : Q := ⟨u (q k j), hmemQ k j⟩
    have hz : ∀ j (w : Q), kineticPair (w : TorusJet N L) (z j : TorusJet N L) =
        (E k : ℂ) * inner ℂ (scalar (w : TorusJet N L)) (scalar (z j : TorusJet N L)) := by
      intro j w
      have hw : (w : TorusJet N L) ∈ D := hQ ▸ w.property
      exact (hfam.2.2.2.2 (q k j) w hw).trans (by rw [heq k j])
    have hvQ : v ∈ Q := by
      change v ∈ D
      exact hv
    have hh := constant_energy_combination Q z (E k) hz c ⟨v, hvQ⟩
    simpa only [blockJet, blockScalar, B, Submodule.coe_sum, Submodule.coe_smul, z] using hh
  refine ⟨B, hE, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨?_, hd k⟩
    change 0 ≤ E k
    rw [← heq k ⟨0, hd k⟩]
    exact hnonneg _
  · intro k j
    exact hfam.1 (q k j)
  · exact hfam.2.1.comp (fun i : Σ k, Fin (d k) => q i.1 i.2) hq.1
  · have hr : Set.range (fun i : Σ k, Fin (d k) => scalar (u (q i.1 i.2))) =
        Set.range (fun n => scalar (u n)) :=
      hq.2.range_comp (fun n => scalar (u n))
    change (Submodule.span ℂ (Set.range
      (fun i : Σ k, Fin (d k) => scalar (u (q i.1 i.2))))).topologicalClosure = physicalSpace D
    rw [hr]
    exact hfam.2.2.1
  · intro k
    ext f
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨blockJet B k c, hblockmem k c, rfl, hblockweak k c⟩
    · rintro ⟨w, hw, hs, he⟩
      have hw' : ∀ v ∈ D, kineticPair v w =
          (E k : ℂ) * inner ℂ (scalar v) (scalar w) := by
        simpa only [hs] using he
      refine ⟨fun j => inner ℂ (scalar (u (q k j))) (scalar w), ?_⟩
      have hh := finite_energy_expansion D e u hfam (E k) (q k) (hqi k)
        (heq k) (hcover k) w hw hw'
      calc
        _ = ∑ j, inner ℂ (scalar (u (q k j))) (scalar w) • scalar (u (q k j)) := by
          simp only [blockScalar, blockJet, B, scalar_sum, scalar_smul]
        _ = scalar w := hh.symm
        _ = f := hs
  · rintro x f ⟨w, hw, hs, he⟩ hf
    have hw' : ∀ v ∈ D, kineticPair v w = (x : ℂ) * inner ℂ (scalar v) (scalar w) := by
      simpa only [hs] using he
    obtain ⟨n, hn⟩ := weak_energy_covered D e u hfam w hw x hw'
      (by simpa only [hs] using hf)
    obtain ⟨⟨k, j⟩, hj⟩ := hq.2 n
    change q k j = n at hj
    refine ⟨k, ?_⟩
    change E k = x
    rw [← heq k j, hj, hn]

end SFLean.Full.W.WRX012
