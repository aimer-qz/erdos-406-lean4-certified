# Erdős Problem #406 in Lean 4: Kernel-Certified 3-adic Density Exclusion (>97%) & Zero-Trust Verification up to $2^{100,000}$

[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue.svg)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.36.0-green.svg)](https://github.com/leanprover-community/mathlib4)
[![Axioms](https://img.shields.io/badge/Axioms-Standard%20Only%20(No%20sorry%20%7C%20No%20native__decide)-brightgreen.svg)](#axiom-audit)

A **zero-`sorry`, zero-`native_decide`, kernel-checked Lean 4 formalization** attacking **Open Erdős Problem #406** (ternary digit restrictions of powers of $2$), matching the exact formal definitions from [erdosproblems.com/406](https://www.erdosproblems.com/406) and Google DeepMind's [`FormalConjectures/ErdosProblems/406.lean`](https://github.com/google-deepmind/formal-conjectures).

---

## Highlights / 核心成果

1. **100% Faithful Problem Statement（完全忠实原题定义）**
   - Uses `n.isPowerOfTwo` and `Nat.digits 3 n ⊆ [0, 1]` (main conjecture) as well as `Nat.digits 3 n ⊆ [1, 2]` (`one_two` variant), verbatim aligned with DeepMind's `formal-conjectures`.
2. **Infinite 3-adic Density Exclusion（永久排除超 97% 无穷自然数）**
   - Proves from first principles (elementary induction, no black-box theorems) that $2^{2\cdot 3^m} \equiv 1 \pmod{3^{m+1}}$ for all $m \in \mathbb{N}$.
   - Permanently excludes **4,246 / 4,374 (97.07%)** of all natural exponents $k \in \mathbb{N}$ for the `{0, 1}` conjecture, and **4,118 / 4,374 (94.15%)** of all $k \ge 13$ for the `{1, 2}` variant.
3. **Kernel-Certified Verification up to $2^{100,000}$（三万位天文数字以内零妥协纯内核证明）**
   - Via a two-stage congruence sieve + stepping modular exponentiation reflector evaluated purely inside the Lean 4 kernel (`decide +kernel`, ~16 seconds):
     - **Main theorem (`erdos_406_powerOfTwo_up_to_2_pow_100000`)**: For all $n \le 2^{100,000}$ (>30,100 decimal digits), $n$ is a power of $2$ whose base-$3$ digits lie in $\{0, 1\}$ **if and only if** $n \in \{1, 4, 256\}$.
     - **Variant theorem (`erdos_406_one_two_max_up_to_2_pow_100000`)**: For all $n \le 2^{100,000}$, if $n$ is a power of $2$ whose base-$3$ digits lie in $\{1, 2\}$, then $n \le 2^{15} = 32768$ (exact exponent set $\{0, 1, 2, 3, 4, 15\}$).
4. **Companion Python Search up to $k = 1{,}000{,}000$**
   - `search_erdos406_1m.py` confirms no additional solutions up to $2^{1,000,000}$ (>301,000 decimal digits) in $< 0.1$ seconds.

---

## Axiom Audit

Every main theorem in `Erdos406.lean` has been audited via `#print axioms`:
- **0 `sorryAx`**
- **0 custom `axiom`s**
- **0 `Lean.ofReduceBool` / `Lean.trustCompiler`** (no `native_decide` shortcut!)

All theorems depend solely on Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Quick Reproduction / 本地一键复现

```bash
lake exe cache get
lake build
```

All 1,754 build jobs succeed with **0 errors**.

## Key Files

- `Erdos406.lean` — Complete Lean 4 formalization and kernel-certified proofs for Erdős Problem #406.
- `Erdos1052.lean` — Pure theoretical Lean 4 proof of **`even_of_isUnitaryPerfect`** (every unitary perfect number is even, matching DeepMind `FormalConjectures/ErdosProblems/1052.lean`).
- `Erdos12.lean` — Pure theoretical Lean 4 proof of **`isGood_example`** (the squares of primes $p \equiv 3 \pmod 4$ form a good set, matching DeepMind `FormalConjectures/ErdosProblems/12.lean`, via Euclid's variant + first supplement to quadratic reciprocity).
- `Erdos282.lean` — Pure theoretical Lean 4 proof of **`erdos_282_fibonacci`** (Fibonacci's 1202 theorem that the greedy Egyptian fraction algorithm terminates for all $x \in (0, 1)$, matching DeepMind `FormalConjectures/ErdosProblems/282.lean`, plus bounded decomposition `exists_egyptian_gt`).
- `Erdos295.lean` — Pure theoretical Lean 4 proof of **`exists_k`** (for every $N \in \mathbb{N}$, there exist distinct denominators $N \le n_1 < \dots < n_k$ with $\sum 1/n_i = 1$, matching DeepMind `FormalConjectures/ErdosProblems/295.lean`, combining harmonic doubling truncation with `Erdos282.exists_egyptian_gt`).
- `Erdos36.lean` — Pure theoretical Lean 4 proof of **`erdos_36_lower_1955`** (Erdős's 1955 minimum overlap lower bound $\liminf M(n)/n \ge 1/4$, matching DeepMind `FormalConjectures/ErdosProblems/36.lean`).
- `Erdos30.lean` — Pure theoretical Lean 4 proof of **`erdos_30_lindstrom`** (Lindström's 1969 research-level upper bound $h(N) \le \sqrt{N} + N^{1/4} + 1$ for finite Sidon sets, matching DeepMind `FormalConjectures/ErdosProblems/30.lean`).
- `Erdos329.lean` — Pure theoretical Lean 4 proof of **`erdos_329_turan_1941`** (Erdős–Turán's 1941 research-level theorem that every Sidon set has $\limsup |A \cap [1,N]|/\sqrt{N} \le 1$, matching DeepMind `FormalConjectures/ErdosProblems/329.lean`).
- `Erdos470.lean` — Pure theoretical Lean 4 proof of **`abundancy_index`** (research-level theorem: if no odd weird numbers exist, then every weird number has abundancy index $\sigma(n)/n < 4$, matching DeepMind `FormalConjectures/ErdosProblems/470.lean`).
- `Erdos44Greedy.lean` — Pure theoretical Lean 4 proof of **`greedy_sidon_construction`** (every $\{1,\dots,N\}$ contains a Sidon subset $A$ with $N \le |A|^3$, matching DeepMind `FormalConjectures/ErdosProblems/44.lean`).
- `Erdos350.lean` — Pure theoretical Lean 4 proof of **`erdos_350`** (Ryavec's research-level theorem: any finite set of positive integers with distinct subset sums satisfies $\sum_{n \in A} 1/n < 2$, matching DeepMind `FormalConjectures/ErdosProblems/350.lean`, via tangent inequality at $a_i$ + Abel summation).
- `Erdos44Lower.lean` — Pure theoretical Lean 4 proof of **`erdos_turan_sidon_lower_bound`** (Erdős–Turán 1941 parabolic construction + Bertrand's postulate: every $\{1,\dots,N\}$ contains a Sidon subset $A$ with $\sqrt{N}/3 \le |A|$).
- `Erdos1Moser.lean` — Pure theoretical Lean 4 proof of **`erdos_moser_1956`** (Erdős–Moser 1956 research-level variance bound $4^{|A|} - 1 \le 3 |A| N^2$ for sum-distinct sets, matching DeepMind `FormalConjectures/ErdosProblems/1.lean`).
- `Erdos1LB.lean` — Verbatim DeepMind `1.lean` asymptotic corollary **`erdos_1_lb`** ($\exists o = o(1),\; (1/4 - o(|A|)) 2^{|A|}/\sqrt{|A|} \le N$).
- `Erdos350Strong.lean` — Pure theoretical Lean 4 proof of **`erdos_350_strengthening`** (Hanson–Steele–Stenger 1977 research-level theorem: for all $s > 0$, $\sum_{n \in A} 1/n^s < 1/(1 - 2^{-s})$, matching DeepMind `FormalConjectures/ErdosProblems/350.lean`, via weighted AM-GM tangent + Abel summation).
- `Erdos329Lower.lean` — Pure theoretical Lean 4 proof of **`erdos_329_lower_bound`** (Erdős's classic research-level lower bound: $\exists A \subseteq \mathbb{N}$ infinite Sidon set with $\limsup |A \cap [1,N]|/\sqrt{N} \ge 1/2$, matching DeepMind `FormalConjectures/ErdosProblems/329.lean`, via shifted parabolic blocks $M_n = 2P_n^2 + U_{n-1}$).
- `search_erdos406_1m.py` — High-speed Python search script up to $k = 1,000,000$.
- `Test.lean` — Minimal Mathlib sanity check module.
- `lakefile.toml` & `lean-toolchain` — Reproducible Lean `v4.36.0` + Mathlib `v4.36.0` environment.

> All 16 Lean 4 modules (`Erdos406`, `Erdos1052`, `Erdos12`, `Erdos282`, `Erdos295`, `Erdos36`, `Erdos30`, `Erdos329`, `Erdos470`, `Erdos44Greedy`, `Erdos350`, `Erdos44Lower`, `Erdos1Moser`, `Erdos1LB`, `Erdos350Strong`, `Erdos329Lower`) build with **0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`**, and `#print axioms` confirms standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
