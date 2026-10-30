module

public import SFLean.Full.Entropy.SSA
public import SFLean.Full.Entropy.Mixture

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SFLean.Full.Contrib.BHYP

/-- H-SSA: Lieb--Ruskai, J. Math. Phys. 14 (1973), Theorem 2(i), with
the separable extension in Section IV and Simon's appendix of the long author text
https://www.numdam.org/item/RCP25_1973__19__A5_0.pdf .
The countable coordinate Hilbert spaces realize the three separable factors.
`Compatible` is the ordinary partial trace in matrix coefficients; `TripleDensity`
requires positive trace-one states; `TripleFinite` makes all four entropy sums finite.
`entropyOp` is continuous functional calculus of -x log x, with value zero at zero.
The inequality is S(ABC)+S(B) <= S(AB)+S(BC). No bosonic projection occurs here:
physical states must first be embedded in the full labelled tensor space. -/
def StrongSubadditivityStatement : Prop :=
  ∀ (A B C : Type) [Countable A] [Countable B] [Countable C],
    Entropy.StrongSubadditivityStatement A B C

/-- H-DPI, restricted to the finite preparation channel needed by the thermal proof.
Muller-Hermes--Reeb, Ann. Henri Poincare 18 (2017), Theorem 1,
https://arxiv.org/html/1512.06117v3#S2 (extending Lindblad, CMP 40 (1975)).
The channel sends a classical diagonal vector w to sum_i w_i T_i, with the same
positive trace-one T_i for both inputs. A Hilbert basis indexed by Nat gives a
separable output. `RelativePair.Valid` supplies both actual density operators and
their complete eigenbases. Its `value` is the spectral Umegaki formula: overlap
squares multiply p log(p/q)+q-p; zero support is treated in ENNReal. The correction
cancels for trace-one inputs. `CompatibleWeights` enforces p_i>0 implies q_i>0,
so the finite classical bound is finite. No finite output-entropy premise is needed
for this extended-valued inequality. -/
def CommonMixtureDataProcessingStatement : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (a : HilbertBasis ℕ ℂ E), Entropy.CommonMixtureStatement a

end SFLean.Full.Contrib.BHYP
