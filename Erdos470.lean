module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #470 核心研究级定理形式化证明（奇怪数丰度上界 `< 4`）

与 Google DeepMind `FormalConjectures/ErdosProblems/470.lean` 的定义与声明逐字一致：
- `Abundant n`：真因子之和严格大于 `n`；
- `Pseudoperfect n`：`0 < n` 且存在真因子子集的和等于 `n`；
- `Weird n`：是丰数但不是半完全数；
- `AbundancyIndex n`：`(∑ d ∈ n.divisors, d : ℚ) / n`。

本文件在**零 `sorry`、零 `native_decide`、零自定义公理**的前提下，纯理论证明：
- **`abundancy_index`**：如果不存在奇奇怪数，那么一切奇怪数的丰度指数严格小于 `4`
  （`(∀ n : ℕ, Weird n → ¬ Odd n) → ∀ n : ℕ, Weird n → AbundancyIndex n < 4`）。
-/

public section

open Finset

namespace Erdos470

/-- A number is abundant if the sum of its proper divisors strictly exceeds `n`. -/
@[expose] def Abundant (n : ℕ) : Prop :=
  n < ∑ d ∈ n.properDivisors, d

/-- A number is pseudoperfect if some subset of its proper divisors sums to `n`. -/
@[expose] def Pseudoperfect (n : ℕ) : Prop :=
  0 < n ∧ ∃ s ⊆ n.properDivisors, ∑ d ∈ s, d = n

/-- A weird number is abundant and not pseudoperfect. -/
@[expose] def Weird (n : ℕ) : Prop :=
  Abundant n ∧ ¬ Pseudoperfect n

/-- The abundancy index is the sum of the divisors of `n` divided by `n`. -/
@[expose] def AbundancyIndex (n : ℕ) : ℚ :=
  (∑ d ∈ n.divisors, d : ℚ) / (n : ℚ)

/-- 若 `m` 是半完全数且 `0 < c`，则 `c * m` 也是半完全数。 -/
private lemma pseudoperfect_mul {m c : ℕ} (hm : Pseudoperfect m) (hc : 0 < c) :
    Pseudoperfect (c * m) := by
  rcases hm with ⟨hm_pos, s, hs_sub, hs_sum⟩
  refine ⟨Nat.mul_pos hc hm_pos, s.image (fun d => c * d), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, hd_in_s, rfl⟩
    have hd_prop := Nat.mem_properDivisors.mp (hs_sub hd_in_s)
    rw [Nat.mem_properDivisors]
    exact ⟨Nat.mul_dvd_mul_left c hd_prop.1, Nat.mul_lt_mul_of_pos_left hd_prop.2 hc⟩
  · rw [Finset.sum_image (fun d₁ _ d₂ _ heq => Nat.eq_of_mul_eq_mul_left hc heq),
      ← Finset.mul_sum, hs_sum]

/-- `2 ^ k` 的全部因子之和等于 `2 ^ (k + 1) - 1`（特别地 `< 2 * 2 ^ k`）。 -/
private lemma sum_divisors_two_pow_lt (k : ℕ) :
    ∑ d ∈ (2 ^ k).divisors, d < 2 * 2 ^ k := by
  have hdiv : (2 ^ k).divisors = (Finset.range (k + 1)).image (fun i => 2 ^ i) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_range, ne_eq,
      Nat.pow_eq_zero, OfNat.ofNat_ne_zero, false_and, not_false_eq_true, and_true]
    rw [Nat.dvd_prime_pow Nat.prime_two]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, by omega, rfl⟩
  rw [hdiv, Finset.sum_image (fun i _ j _ h => Nat.pow_right_injective (by decide : 1 < 2) h)]
  have hgeom : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), 2 ^ i + 1 = 2 * 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have := hgeom k
  omega

/-- 若 `a.Coprime b`，则因子和满足积性：`σ(a * b) = σ(a) * σ(b)`。 -/
private lemma sum_divisors_mul_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have hmult := ArithmeticFunction.isMultiplicative_sigma (k := 1)
  have h := hmult.map_mul_of_coprime hcop
  simpa [ArithmeticFunction.sigma_apply] using h

/-- 若 `m` 为奇数，则 `AbundancyIndex (2 ^ k * m) < 2 * AbundancyIndex m`。 -/
private lemma abundancy_index_bound_of_odd_part (k m : ℕ) (hm_odd : Odd m) :
    AbundancyIndex (2 ^ k * m) < 2 * AbundancyIndex m := by
  have hm_pos : 0 < m := by
    rcases hm_odd with ⟨r, rfl⟩
    omega
  have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hcop : (2 ^ k).Coprime m :=
    (Nat.coprime_two_left.mpr hm_odd).pow_left k
  have hsum_mul :
      ∑ d ∈ (2 ^ k * m).divisors, d = (∑ d ∈ (2 ^ k).divisors, d) * (∑ d ∈ m.divisors, d) :=
    sum_divisors_mul_of_coprime hcop
  have h2k_lt : ∑ d ∈ (2 ^ k).divisors, d < 2 * 2 ^ k := sum_divisors_two_pow_lt k
  have hm_sum_pos : 0 < ∑ d ∈ m.divisors, d := by
    have h1 : 1 ∈ m.divisors := Nat.one_mem_divisors.mpr (by omega)
    have hle : 1 ≤ ∑ d ∈ m.divisors, d :=
      Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) h1
    omega
  have hnat_lt : ∑ d ∈ (2 ^ k * m).divisors, d < 2 * 2 ^ k * ∑ d ∈ m.divisors, d := by
    rw [hsum_mul]
    exact Nat.mul_lt_mul_of_pos_right h2k_lt hm_sum_pos
  dsimp [AbundancyIndex]
  have hden_pos : (0 : ℚ) < ((2 ^ k * m : ℕ) : ℚ) := by positivity
  have hm_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
  rw [div_lt_iff₀ hden_pos]
  have hrhs :
      2 * (((∑ d ∈ m.divisors, d : ℕ) : ℚ) / (m : ℚ)) * ((2 ^ k * m : ℕ) : ℚ) =
        ((2 * 2 ^ k * ∑ d ∈ m.divisors, d : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [← Nat.cast_sum, ← Nat.cast_sum, hrhs]
  exact_mod_cast hnat_lt

/-- 若 `m > 0` 且 `AbundancyIndex m > 2`，则 `m` 是丰数。 -/
private lemma abundant_of_abundancy_index_gt_two {m : ℕ} (hm : 0 < m) (hI : 2 < AbundancyIndex m) :
    Abundant m := by
  have hdiv : ∑ d ∈ m.divisors, d = (∑ d ∈ m.properDivisors, d) + m := by
    rw [← Nat.insert_self_properDivisors (by omega : m ≠ 0),
      Finset.sum_insert (fun h => lt_irrefl m (Nat.mem_properDivisors.mp h).2)]
    omega
  dsimp [AbundancyIndex] at hI
  have hm_q : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
  have hmul : 2 * (m : ℚ) < ((∑ d ∈ m.divisors, d : ℕ) : ℚ) := by
    have := (lt_div_iff₀ hm_q).mp hI
    simpa using this
  have hmul_n : 2 * m < ∑ d ∈ m.divisors, d := by exact_mod_cast hmul
  dsimp [Abundant]
  omega

/-- Erdős Problem #470 (研究级定理): 若不存在奇奇怪数，则一切奇怪数的丰度指数严格小于 `4`。 -/
theorem abundancy_index :
    (∀ n : ℕ, Weird n → ¬ Odd n) → ∀ n : ℕ, Weird n → AbundancyIndex n < 4 := by
  intro H n hw
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    have hab := hw.1
    rw [hn0] at hab
    simp [Abundant] at hab
  obtain ⟨k, m, hm_odd, hn_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  by_contra hle
  push Not at hle
  have hI_bound : AbundancyIndex (2 ^ k * m) < 2 * AbundancyIndex m :=
    abundancy_index_bound_of_odd_part k m hm_odd
  rw [← hn_eq] at hI_bound
  have hI_m_gt_2 : 2 < AbundancyIndex m := by linarith
  have hm_pos : 0 < m := by
    rcases hm_odd with ⟨r, rfl⟩
    omega
  have hm_abundant : Abundant m := abundant_of_abundancy_index_gt_two hm_pos hI_m_gt_2
  have hm_not_weird : ¬ Weird m := fun hwm => H m hwm hm_odd
  have hm_pseudo : Pseudoperfect m := by
    dsimp [Weird] at hm_not_weird
    push Not at hm_not_weird
    exact hm_not_weird hm_abundant
  have hn_pseudo : Pseudoperfect n := by
    rw [hn_eq]
    exact pseudoperfect_mul hm_pseudo (Nat.pow_pos (by decide))
  exact hw.2 hn_pseudo

end Erdos470

#print axioms Erdos470.abundancy_index
