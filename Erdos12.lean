module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Erdős Problem #12 核心纯理论定理形式化证明

与 Google DeepMind `FormalConjectures/ErdosProblems/12.lean` 的定义逐字一致：
- `IsGood A`：集合 `A ⊆ ℕ` 无穷大，且不存在互异的 `a, b, c ∈ A` 满足 `a ∣ b + c` 且 `a < b`、`a < c`。

本文件在**零 `sorry`、零 `native_decide`、零自定义公理**的前提下，纯理论证明：
- **`isGood_example`**：满足 `p ≡ 3 (mod 4)` 的素数平方集合 `{p^2 | p 素数且 p ≡ 3 [MOD 4]}`
  是一个好集合（`IsGood`）。

证明核心思想（初等数论两步击穿）：
1. **无穷性（欧几里得变体）**：对任意 `N`，考察 `M = 4 * N! - 1 ≡ 3 (mod 4)`，它必含至少一个模 4 余 3 的素因子 `p`；
   若 `p ≤ N` 则 `p ∣ N!` 从而 `p ∣ 1` 矛盾，故 `p > N`，从而 `p^2 > N`。因此集合无穷大。
2. **整除禁区（二次互反律第一补充）**：假设存在 `p^2 ∣ q^2 + r^2` 且 `p^2 < q^2, p^2 < r^2`。
   则 `p ∣ q^2 + r^2` 且素数 `p ≠ r`，在有限域 `ZMod p` 中可除以 `r`，得到 `(q * r⁻¹)^2 = -1`，
   即 `-1` 是模 `p` 的二次剩余；但二次互反律第一补充指出 `-1` 是模素数 `p` 的平方当且仅当 `p % 4 ≠ 3`，
   与 `p ≡ 3 (mod 4)` 直接矛盾！
-/

public section

namespace Erdos12

/-- A set `A` is "good" if it is infinite and there are no distinct `a, b, c ∈ A`
such that `a ∣ b + c` and `a < b`, `a < c`. -/
abbrev IsGood (A : Set ℕ) : Prop := A.Infinite ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a ∣ b + c → a < b → a < c → b = c

/-- 任意满足 `m % 4 = 3` 的自然数必有模 4 余 3 的素因子。 -/
private lemma exists_prime_mod4_eq_3_dvd :
    ∀ m : ℕ, m % 4 = 3 → ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hm1 : 1 < m := by omega
    let q := m.minFac
    have hq_prime : q.Prime := Nat.minFac_prime (by omega)
    have hq_dvd : q ∣ m := Nat.minFac_dvd m
    have hq_ne2 : q ≠ 2 := by
      intro h2
      rw [h2] at hq_dvd
      omega
    have hq_odd : q % 2 = 1 := by
      rcases hq_prime.eq_two_or_odd with h2 | hodd
      · exact absurd h2 hq_ne2
      · exact hodd
    have hq_mod4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hq_mod4 with hq1 | hq3
    · have hlt : m / q < m := Nat.div_lt_self (by omega) hq_prime.one_lt
      have hmul : q * (m / q) = m := Nat.mul_div_cancel' hq_dvd
      have hdiv_mod4 : (m / q) % 4 = 3 := by
        have h1 : (q * (m / q)) % 4 = 3 := by rw [hmul]; exact hm
        rw [Nat.mul_mod, hq1, one_mul, Nat.mod_mod] at h1
        exact h1
      obtain ⟨p, hp_prime, hp_mod4, hp_dvd⟩ := ih (m / q) hlt hdiv_mod4
      exact ⟨p, hp_prime, hp_mod4, dvd_trans hp_dvd (Nat.div_dvd_of_dvd hq_dvd)⟩
    · exact ⟨q, hq_prime, hq3, hq_dvd⟩

/-- 存在任意大的模 4 余 3 素数。 -/
private lemma exists_prime_mod4_eq_3_gt (N : ℕ) :
    ∃ p : ℕ, N < p ∧ p.Prime ∧ p ≡ 3 [MOD 4] := by
  let M := 4 * (N + 1).factorial - 1
  have hfac_pos : 1 ≤ (N + 1).factorial := Nat.factorial_pos (N + 1)
  have hM_mod4 : M % 4 = 3 := by
    have h1 : 4 * (N + 1).factorial = M + 1 := by omega
    omega
  obtain ⟨p, hp_prime, hp_mod4, hp_dvd⟩ := exists_prime_mod4_eq_3_dvd M hM_mod4
  have hp_gt : N < p := by
    by_contra hle
    push Not at hle
    have hp_dvd_fac : p ∣ (N + 1).factorial :=
      Nat.dvd_factorial hp_prime.pos (by omega)
    have hp_dvd_4fac : p ∣ 4 * (N + 1).factorial := dvd_mul_of_dvd_right hp_dvd_fac 4
    have hM_add : M + 1 = 4 * (N + 1).factorial := by omega
    have hp_dvd_1 : p ∣ 1 := by
      have := (Nat.dvd_add_right hp_dvd).mp (hM_add ▸ hp_dvd_4fac)
      exact this
    exact hp_prime.not_dvd_one hp_dvd_1
  exact ⟨p, hp_gt, hp_prime, hp_mod4⟩

/-- The set of `p ^ 2` where `p ≡ 3 [MOD 4]` is prime is an example of a good set. -/
theorem isGood_example :
    IsGood {p ^ 2 | (p : ℕ) (_ : p ≡ 3 [MOD 4]) (_ : p.Prime)} := by
  constructor
  · -- 第一部分：证明集合无穷大
    refine Set.infinite_of_forall_exists_gt fun N => ?_
    obtain ⟨p, hp_gt, hp_prime, hp_mod4⟩ := exists_prime_mod4_eq_3_gt N
    refine ⟨p ^ 2, ⟨p, hp_mod4, hp_prime, rfl⟩, ?_⟩
    have hp1 : 1 ≤ p := hp_prime.pos
    nlinarith
  · -- 第二部分：利用二次互反律第一补充证明不可能有 `p^2 ∣ q^2 + r^2`
    rintro a ⟨p, hp_mod4, hp_prime, rfl⟩ b ⟨q, _, hq_prime, rfl⟩
      c ⟨r, _, hr_prime, rfl⟩ hdvd hlt1 hlt2
    exfalso
    have hp_lt_r : p < r := by nlinarith
    have hp_ne_r : p ≠ r := Nat.ne_of_lt hp_lt_r
    have hpr_not_dvd : ¬ (p ∣ r) := by
      intro h
      exact hp_ne_r ((Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp h)
    have hp_dvd_sum : p ∣ q ^ 2 + r ^ 2 := dvd_trans (dvd_pow_self p (by norm_num)) hdvd
    have : Fact p.Prime := ⟨hp_prime⟩
    have hzero : ((q : ZMod p) ^ 2 + (r : ZMod p) ^ 2) = 0 := by
      have hcast : ((q ^ 2 + r ^ 2 : ℕ) : ZMod p) = 0 :=
        (ZMod.natCast_eq_zero_iff (q ^ 2 + r ^ 2) p).mpr hp_dvd_sum
      simpa using hcast
    have hr_ne0 : (r : ZMod p) ≠ 0 := by
      intro h0
      exact hpr_not_dvd ((ZMod.natCast_eq_zero_iff r p).mp h0)
    have hsq_neg_one : IsSquare (-1 : ZMod p) := by
      refine ⟨(q : ZMod p) * (r : ZMod p)⁻¹, ?_⟩
      have h1 : (q : ZMod p) ^ 2 = -(r : ZMod p) ^ 2 := eq_neg_of_add_eq_zero_left hzero
      calc (-1 : ZMod p)
          = -(r : ZMod p) ^ 2 * ((r : ZMod p)⁻¹) ^ 2 := by
            rw [neg_mul, ← mul_pow, mul_inv_cancel₀ hr_ne0, one_pow]
        _ = (q : ZMod p) ^ 2 * ((r : ZMod p)⁻¹) ^ 2 := by rw [h1]
        _ = ((q : ZMod p) * (r : ZMod p)⁻¹) * ((q : ZMod p) * (r : ZMod p)⁻¹) := by ring
    have hmod_ne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq_neg_one
    exact hmod_ne3 hp_mod4

end Erdos12

#print axioms Erdos12.isGood_example
