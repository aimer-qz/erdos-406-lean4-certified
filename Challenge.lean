module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.Divisors
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.LiminfLimsup

/-!
# Advertised Statements for Five Research-Level Erdős Problems

This file is the small, human-auditable statement surface for our Lean 4
formalizations of five classical research-level theorems from the Erdős
problem collection (aligned with Google DeepMind's `formal-conjectures`):

1. **Erdős #1**: Erdős–Moser (1956) exact variance lower bound
   `4^|A| - 1 ≤ 3 * |A| * N^2` and its asymptotic lower bound
   `(1/4 - o(1)) * 2^|A| / √|A| ≤ N`.
2. **Erdős #30**: Lindström (1969) upper bound `h(N) ≤ √N + N^(1/4) + 1`
   on the maximum size of a Sidon subset of `{1, ..., N}`.
3. **Erdős #329**: Erdős–Turán (1941) upper bound `sidonUpperDensity A ≤ 1`
   and Erdős's lower bound `∃ A, IsSidon A ∧ 1/2 ≤ sidonUpperDensity A`.
4. **Erdős #350**: Ryavec (1970) reciprocal sum bound `∑ 1/n < 2` and the
   Hanson–Steele–Stenger (1977) strengthening `∑ (1/n)^s < 1 / (1 - 2^(-s))`
   for every `s > 0`.
5. **Erdős #470**: If no odd weird number exists, then every weird number has
   abundancy index strictly less than `4`.

All definitions below use only standard Mathlib primitives.
-/

public section

open Filter Finset

namespace PalomarErdos

/-! ## Definitions -/

/-- A finite set `A ⊆ {1, ..., N}` whose subset sums are all distinct. -/
@[expose] def IsSumDistinctSet (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (A.powerset : Set (Finset ℕ)).InjOn (fun S => ∑ a ∈ S, a)

/-- A finite set `A ⊆ ℕ` whose subset sums are all distinct. -/
@[expose] def DistinctSubsetSums (A : Finset ℕ) : Prop :=
  (A.powerset : Set (Finset ℕ)).InjOn (fun s => ∑ x ∈ s, x)

/-- A set `A ⊆ ℕ` is a Sidon set if all pairwise sums `a + b` uniquely determine `{a, b}`. -/
@[expose] def IsSidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- The maximum cardinality `h(N)` of a Sidon subset of `{1, ..., N}`. -/
@[expose] noncomputable def sidonMaxCard (N : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = c}

/-- The partial density of a Sidon set `A` up to `N`, normalized by `√N`. -/
@[expose] noncomputable def sqrtPartialDensity (A : Set ℕ) (N : ℕ) : ℝ :=
  ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ).sqrt

/-- The upper density of a Sidon set `A`, normalized by `√N`. -/
@[expose] noncomputable def sidonUpperDensity (A : Set ℕ) : ℝ :=
  limsup (fun N => sqrtPartialDensity A N) atTop

/-- A natural number `n` is abundant if the sum of its proper divisors exceeds `n`. -/
@[expose] def Abundant (n : ℕ) : Prop :=
  n < ∑ d ∈ n.properDivisors, d

/-- A natural number `n` is pseudoperfect if `0 < n` and some subset of its proper
divisors sums to `n`. -/
@[expose] def Pseudoperfect (n : ℕ) : Prop :=
  0 < n ∧ ∃ s ⊆ n.properDivisors, ∑ d ∈ s, d = n

/-- A natural number `n` is weird if it is abundant and not pseudoperfect. -/
@[expose] def Weird (n : ℕ) : Prop :=
  Abundant n ∧ ¬ Pseudoperfect n

/-- The abundancy index `σ(n) / n` of a natural number `n`. -/
@[expose] def AbundancyIndex (n : ℕ) : ℚ :=
  (∑ d ∈ n.divisors, d : ℚ) / (n : ℚ)

/-! ## Headline Theorems -/

/-- **Erdős #1 (exact)**: Erdős–Moser (1956) variance lower bound for sum-distinct sets. -/
theorem erdos_1_moser_1956 (N : ℕ) (A : Finset ℕ) (h : IsSumDistinctSet A N) :
    4 ^ A.card - 1 ≤ 3 * A.card * N ^ 2 := by
  sorry

/-- **Erdős #1 (asymptotic)**: Erdős–Moser asymptotic lower bound matching `formal-conjectures`. -/
theorem erdos_1_lb :
    ∃ (o : ℕ → ℝ) (_ : o =o[Filter.atTop] (fun _ => (1 : ℝ))),
      ∀ (N : ℕ) (A : Finset ℕ), IsSumDistinctSet A N →
        (1 / 4 - o A.card) * (2 : ℝ) ^ A.card / Real.sqrt A.card ≤ N := by
  sorry

/-- **Erdős #30**: Lindström (1969) upper bound `h(N) ≤ √N + N^(1/4) + 1`. -/
theorem erdos_30_lindstrom (N : ℕ) :
    (sidonMaxCard N : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  sorry

/-- **Erdős #329 (upper bound)**: Erdős–Turán (1941) upper bound `sidonUpperDensity A ≤ 1`. -/
theorem erdos_329_turan_1941 (A : Set ℕ) (hA : IsSidon A) :
    sidonUpperDensity A ≤ 1 := by
  sorry

/-- **Erdős #329 (lower bound)**: Existence of an infinite Sidon set with upper density `≥ 1/2`. -/
theorem erdos_329_lower_bound :
    ∃ (A : Set ℕ), IsSidon A ∧ (1 / 2 : ℝ) ≤ sidonUpperDensity A := by
  sorry

/-- **Erdős #350**: Ryavec (1970) bound `∑ n ∈ A, 1 / n < 2` for distinct subset sums. -/
theorem erdos_350 (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hA : DistinctSubsetSums A) :
    ∑ n ∈ A, (1 / (n : ℝ)) < 2 := by
  sorry

/-- **Erdős #350 (strengthening)**: Hanson–Steele–Stenger (1977) bound for every `s > 0`. -/
theorem erdos_350_strengthening (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hA : DistinctSubsetSums A) (s : ℝ) (hs : 0 < s) :
    ∑ n ∈ A, (1 / (n : ℝ)) ^ s < 1 / (1 - (2 : ℝ) ^ (-s)) := by
  sorry

/-- **Erdős #470**: If no odd weird number exists, every weird number has abundancy index `< 4`. -/
theorem erdos_470_abundancy_index :
    (∀ n : ℕ, Weird n → ¬ Odd n) → ∀ n : ℕ, Weird n → AbundancyIndex n < 4 := by
  sorry

end PalomarErdos

end
