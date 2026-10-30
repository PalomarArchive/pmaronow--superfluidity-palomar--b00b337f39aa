module

public import SFLean.Full.Contrib.ACAL21.Coordinates
public import SFLean.W.THW079.Configuration

@[expose] public section

noncomputable section
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal Topology BigOperators

namespace SFLean.Full.W.ACAL21
open Thermal.Energy Contrib.ACAL21

theorem productRule_ae {g : Geometry} {i k : ℕ} {I J : Type}
    {a : HilbertBasis I ℂ (Scalar g i)} {b : HilbertBasis J ℂ (Scalar g k)}
    {c : HilbertBasis (I × J) ℂ (Scalar g (i+k))}
    (h : ProductRule a b c) (q : I × J) :
    ∀ᵐ X ∂configLaw g (i+k), c q X =
      a q.1 ((THW079.splitConfig i k X).1) * b q.2 ((THW079.splitConfig i k X).2) := by
  have hh := (THW079.splitConfig_preserving g i k).quasiMeasurePreserving.tendsto_ae.eventually
    (h q)
  filter_upwards [hh] with X hX
  have he : Fin.append (THW079.splitConfig i k X).1 (THW079.splitConfig i k X).2 = X :=
    (THW079.splitConfig i k).symm_apply_apply X
  change c q (Fin.append _ _) = _ at hX
  rwa [he] at hX

def firstBlock (n : ℕ) (X : Config ((n+1)+1)) : Config n :=
  fun i => X ⟨i.val, by omega⟩

def penultimateBlock (n : ℕ) (X : Config ((n+1)+1)) : Config 1 :=
  fun _ => X ⟨n, by omega⟩

def lastBlock (n : ℕ) (X : Config ((n+1)+1)) : Config 1 :=
  fun _ => X ⟨n+1, by omega⟩

theorem full_product_ae {g : Geometry} {n : ℕ}
    (one : HilbertBasis ℕ ℂ (Scalar g 1))
    (middle : HilbertBasis (MiddleIndex n) ℂ (Scalar g n))
    (left : HilbertBasis (ℕ × MiddleIndex n) ℂ (Scalar g (n+1)))
    (full : HilbertBasis ((ℕ × MiddleIndex n) × ℕ) ℂ (Scalar g ((n+1)+1)))
    (h₀ : ProductRule middle one (reindexBasis left (Equiv.prodComm _ _)))
    (h₁ : ProductRule left one full) (a : ℕ) (b : MiddleIndex n) (c : ℕ) :
    ∀ᵐ X ∂configLaw g ((n+1)+1), full ((a,b),c) X =
      middle b (firstBlock n X) * one a (penultimateBlock n X) * one c (lastBlock n X) := by
  let := THW079.configLaw_sigmaFinite g (n+1)
  let := THW079.configLaw_sigmaFinite g 1
  have hsmall : ∀ᵐ Y ∂configLaw g (n+1), left (a,b) Y =
      middle b (THW079.splitConfig n 1 Y).1 * one a (THW079.splitConfig n 1 Y).2 := by
    simpa using productRule_ae h₀ (b,a)
  have hp : QuasiMeasurePreserving
      (fun X : Config ((n+1)+1) => (THW079.splitConfig (n+1) 1 X).1)
      (configLaw g ((n+1)+1)) (configLaw g (n+1)) :=
    quasiMeasurePreserving_fst.comp (THW079.splitConfig_preserving g (n+1) 1).quasiMeasurePreserving
  have hs := hp.tendsto_ae.eventually hsmall
  filter_upwards [productRule_ae h₁ ((a,b),c), hs] with X hX hY
  rw [hX, hY]
  congr 2
  · congr 1
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  · funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rfl

theorem firstBlock_swap (n : ℕ) (X : Config ((n+1)+1)) :
    firstBlock n (fun i => X (lastSwap n i)) = firstBlock n X := by
  funext i
  change X (lastSwap n ⟨i.val, by omega⟩) = X ⟨i.val, by omega⟩
  apply congrArg X
  apply Equiv.swap_apply_of_ne_of_ne <;>
    intro he <;> have hh := congrArg Fin.val he <;> simp only at hh <;> omega

theorem penultimateBlock_swap (n : ℕ) (X : Config ((n+1)+1)) :
    penultimateBlock n (fun i => X (lastSwap n i)) = lastBlock n X := by
  funext i
  simp [penultimateBlock, lastBlock, lastSwap]

theorem lastBlock_swap (n : ℕ) (X : Config ((n+1)+1)) :
    lastBlock n (fun i => X (lastSwap n i)) = penultimateBlock n X := by
  funext i
  simp [penultimateBlock, lastBlock, lastSwap]

theorem tensorBases_swap {g : Geometry} {n : ℕ}
    (one : HilbertBasis ℕ ℂ (Scalar g 1))
    (middle : HilbertBasis (MiddleIndex n) ℂ (Scalar g n))
    (left : HilbertBasis (ℕ × MiddleIndex n) ℂ (Scalar g (n+1)))
    (full : HilbertBasis ((ℕ × MiddleIndex n) × ℕ) ℂ (Scalar g ((n+1)+1)))
    (h₀ : ProductRule middle one (reindexBasis left (Equiv.prodComm _ _)))
    (h₁ : ProductRule left one full) (a : ℕ) (b : MiddleIndex n) (c : ℕ) :
    THW018.reindexScalar g ((n+1)+1) (lastSwap n) (full ((a,b),c)) = full ((c,b),a) := by
  have hperm := (THW018.reindex_measurePreserving g ((n+1)+1) (lastSwap n)).quasiMeasurePreserving
    |>.tendsto_ae.eventually (full_product_ae one middle left full h₀ h₁ a b c)
  apply Lp.ext
  filter_upwards [THW018.reindexScalar_ae g ((n+1)+1) (lastSwap n) (full ((a,b),c)),
    hperm, full_product_ae one middle left full h₀ h₁ c b a] with X hX hY hZ
  rw [hX, hY, hZ, firstBlock_swap, penultimateBlock_swap, lastBlock_swap]
  ring

end SFLean.Full.W.ACAL21
