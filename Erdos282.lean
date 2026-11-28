module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #282 经典纯理论定理形式化证明（斐波那契 1202 年定理）

与 Google DeepMind `FormalConjectures/ErdosProblems/282.lean` 的定义逐字一致：
- `greedyUnitFractionRem A x t`：从集合 `A ⊆ ℕ` 中反复贪心减去不超过当前余数 `x` 的最大单位分数 `1 / n`
  （即取最小的 `n ∈ A` 满足 `n ≥ 1 / x`），返回第 `t + 1` 步之后的余数。

本文件在**零 `sorry`、零 `native_decide`、零自定义公理**的前提下，纯理论证明：
1. **`erdos_282_fibonacci`**：对任意有理数 `x ∈ (0, 1)`，当 `A = ℕ` 时，斐波那契贪心算法必在有限步内终止于 `0`
   （即 `greedyUnitFractionRem .univ x =ᶠ[Filter.atTop] 0`）。
2. **`exists_egyptian_gt`**：对任意 `x ∈ (0, 1)` 与任意下界 `M`，若 `x < 1 / (M + 1)`，则存在有限互异分母集合
   `s : Finset ℕ`，其中每个分母都严格大于 `M`，且其倒数和精确等于 `x`（供 `Erdos295.lean` 复用）。

证明核心思想（斐波那契《算盘书》分子严格递减法）：
- 设 `x = a / b ∈ (0, 1)`（最简分数，`0 < a < b`）。
- 贪心选最小整数 `n ≥ b / a`，故 `n - 1 < b / a ≤ n`，从而 `n ≥ 2` 且 `a * (n - 1) < b ≤ a * n`。
- 减一步后的余数 `rem = x - 1 / n = (a * n - b) / (b * n)`：
  1. 新分子 `rem.num ≤ a * n - b < a = x.num`（严格递减！）；
  2. 且 `rem = x - 1 / n < 1 / (n - 1) - 1 / n ≤ 1 / n`，故下一步选出的分母必严格大于 `n`，永不与已用分母冲突。
- 正整数分子不可能无限严格下降，因此至多 `x.num` 步必然归零！
-/

public section

open Filter

namespace Erdos282

/-- 贪心单位分数余数函数（与 DeepMind `FormalConjectures/ErdosProblems/282.lean` 完全一致）。 -/
noncomputable def greedyUnitFractionRem (A : Set ℕ) (x : ℚ) (t : ℕ) : ℚ :=
  if x ≤ 0 then 0 else
    let n := sInf { n | n ∈ A ∧ 1 / x ≤ n }
    let rem := x - 1 / n
    match t with
    | 0 => rem
    | t + 1 => greedyUnitFractionRem (A \ {n}) rem t

/-- 若 `x ≤ 0`，则任意步数余数均为 `0`。 -/
lemma greedyUnitFractionRem_of_nonpos {A : Set ℕ} {x : ℚ} (hx : x ≤ 0) (t : ℕ) :
    greedyUnitFractionRem A x t = 0 := by
  simp [greedyUnitFractionRem, hx]

/-- 若正有理数 `r = p / q`（`p > 0, q > 0`），则最简分子 `r.num ≤ p`。 -/
private lemma rat_num_le_of_eq_div {r : ℚ} {p : ℤ} {q : ℕ}
    (hp : 0 < p) (hq : 0 < q) (hr : r = (p : ℚ) / (q : ℚ)) : r.num ≤ p := by
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.pos
  have hq_pos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have heq_q : (r.num : ℚ) / (r.den : ℚ) = (p : ℚ) / (q : ℚ) := by
    rw [Rat.num_div_den, hr]
  have hmul_q : (r.num : ℚ) * (q : ℚ) = (p : ℚ) * (r.den : ℚ) := by
    field_simp at heq_q
    linarith
  have hmul_z : r.num * (q : ℤ) = p * (r.den : ℤ) := by
    exact_mod_cast hmul_q
  have hr_pos : 0 < r := by
    rw [hr]
    exact div_pos (Int.cast_pos.mpr hp) hq_pos
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_pos
  have hmul_n : r.num.natAbs * q = p.natAbs * r.den := by
    have h1 : ((r.num.natAbs * q : ℕ) : ℤ) = ((p.natAbs * r.den : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_pos hnum_pos, abs_of_pos hp]
      exact hmul_z
    exact_mod_cast h1
  have hdvd : r.den ∣ q := by
    have h1 : r.den ∣ r.num.natAbs * q := ⟨p.natAbs, by linarith⟩
    exact (r.reduced.symm.dvd_of_dvd_mul_left h1)
  have hden_le : r.den ≤ q := Nat.le_of_dvd hq hdvd
  have hle_z : r.num * (q : ℤ) ≤ p * (q : ℤ) := by
    rw [hmul_z]
    exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hden_le) (le_of_lt hp)
  exact le_of_mul_le_mul_right hle_z (by omega)

/-- 贪心单步核心性质：对 `x ∈ (0, 1)`，取最小整数 `n ≥ 1 / x`，则 `n ≥ 2`、`0 ≤ x - 1/n < 1/n`、
且若 `x - 1/n > 0` 则其最简分子严格小于 `x.num`。 -/
private lemma greedy_step_props {x : ℚ} (hx0 : 0 < x) (hx1 : x < 1) {n : ℕ}
    (hn_ge : 1 / x ≤ (n : ℚ)) (hn_min : ∀ m : ℕ, m < n → (m : ℚ) < 1 / x) :
    2 ≤ n ∧
    0 ≤ x - 1 / (n : ℚ) ∧
    x - 1 / (n : ℚ) < 1 / (n : ℚ) ∧
    (0 < x - 1 / (n : ℚ) → (x - 1 / (n : ℚ)).num < x.num) := by
  have h1x_gt1 : (1 : ℚ) < 1 / x := by
    rw [lt_div_iff₀ hx0]
    linarith
  have hn_gt1 : 1 < n := by
    by_contra hle
    push Not at hle
    have hnq : (n : ℚ) ≤ 1 := by exact_mod_cast hle
    linarith
  have hn2 : 2 ≤ n := hn_gt1
  have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
  have hrem_nonneg : 0 ≤ x - 1 / (n : ℚ) := by
    have hle : 1 / (n : ℚ) ≤ x := by
      rw [div_le_iff₀ hn_pos]
      have := (div_le_iff₀ hx0).mp hn_ge
      linarith
    linarith
  have hn1_lt : ((n - 1 : ℕ) : ℚ) < 1 / x := hn_min (n - 1) (by omega)
  have hn1_cast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hn1_cast] at hn1_lt
  have hxn1 : x * ((n : ℚ) - 1) < 1 := by
    have := (lt_div_iff₀ hx0).mp hn1_lt
    linarith
  have hrem_lt : x - 1 / (n : ℚ) < 1 / (n : ℚ) := by
    have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
    have hstep : (x - 1 / (n : ℚ)) * (n : ℚ) < 1 := by
      have h1 : (x - 1 / (n : ℚ)) * (n : ℚ) = x * (n : ℚ) - 1 := by
        field_simp
      rw [h1]
      -- 由 `x * (n - 1) < 1` 及 `x < 1` 得 `x * n - 1 < x < 1`
      linarith
    rw [lt_div_iff₀ hn_pos]
    exact hstep
  refine ⟨hn2, hrem_nonneg, hrem_lt, ?_⟩
  intro hrem_pos
  have hden_pos : (0 : ℚ) < (x.den : ℚ) := Nat.cast_pos.mpr x.pos
  have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx0
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  let p : ℤ := x.num * (n : ℤ) - (x.den : ℤ)
  let q : ℕ := x.den * n
  have hq_pos : 0 < q := Nat.mul_pos x.pos (by omega)
  have hrem_eq : x - 1 / (n : ℚ) = (p : ℚ) / (q : ℚ) := by
    rw [hx_eq]
    simp only [p, q, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    field_simp
  have hp_pos : 0 < p := by
    have hdiv_pos : (0 : ℚ) < (p : ℚ) / (q : ℚ) := hrem_eq ▸ hrem_pos
    have hpq : (0 : ℚ) < (p : ℚ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hq_pos)).mp hdiv_pos
    exact_mod_cast hpq
  have hnum_le : (x - 1 / (n : ℚ)).num ≤ p := rat_num_le_of_eq_div hp_pos hq_pos hrem_eq
  have hp_lt : p < x.num := by
    have hmul : (x.num : ℚ) * ((n : ℚ) - 1) < (x.den : ℚ) := by
      rw [hx_eq] at hxn1
      have := (div_mul_eq_mul_div (x.num : ℚ) (x.den : ℚ) ((n : ℚ) - 1)) ▸ hxn1
      exact (div_lt_one hden_pos).mp this
    have hmul_q : (p : ℚ) < (x.num : ℚ) := by
      simp only [p, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      linarith
    exact_mod_cast hmul_q
  omega

/-- 加强版终止定理：只要 `A` 包含所有 `≥ 1 / x` 的整数，至多 `x.num.toNat` 步后余数恒为 `0`。 -/
private lemma greedyUnitFractionRem_eq_zero_of_ge :
    ∀ k : ℕ, ∀ (A : Set ℕ) (x : ℚ),
      x ∈ Set.Ioo 0 1 →
      x.num.toNat ≤ k →
      (∀ m : ℕ, 1 / x ≤ (m : ℚ) → m ∈ A) →
      ∀ t : ℕ, k ≤ t → greedyUnitFractionRem A x t = 0 := by
  intro k
  induction k with
  | zero =>
    intro A x hx hle
    have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx.1
    omega
  | succ k ih =>
    intro A x hx hle hA t ht
    have hx_not_nonpos : ¬ (x ≤ 0) := not_le.mpr hx.1
    let S : Set ℕ := { n | n ∈ A ∧ 1 / x ≤ (n : ℚ) }
    have hS_ne : S.Nonempty := by
      obtain ⟨m, hm⟩ := exists_nat_ge (1 / x)
      exact ⟨m, hA m hm, hm⟩
    let n : ℕ := sInf S
    have hn_mem : n ∈ S := Nat.sInf_mem hS_ne
    have hn_ge : 1 / x ≤ (n : ℚ) := hn_mem.2
    have hn_min : ∀ m : ℕ, m < n → (m : ℚ) < 1 / x := by
      intro m hmlt
      by_contra hge
      push Not at hge
      have hmS : m ∈ S := ⟨hA m hge, hge⟩
      have hle' : n ≤ m := Nat.sInf_le hmS
      omega
    obtain ⟨hn2, hrem_nonneg, hrem_lt_inv, hnum_dec⟩ :=
      greedy_step_props hx.1 hx.2 hn_ge hn_min
    let rem : ℚ := x - 1 / (n : ℚ)
    rcases eq_or_lt_of_le hrem_nonneg with hrem0 | hrem_pos
    · have hrem_zero : rem = 0 := hrem0.symm
      cases t with
      | zero => omega
      | succ t' =>
        rw [greedyUnitFractionRem]
        simp only [hx_not_nonpos, ↓reduceIte]
        change greedyUnitFractionRem (A \ {n}) rem t' = 0
        rw [hrem_zero]
        exact greedyUnitFractionRem_of_nonpos (le_refl 0) t'
    · have hrem_lt1 : rem < 1 := by
        have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
        have hinv : 1 / (n : ℚ) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        exact lt_trans hrem_lt_inv hinv
      have hnum_lt : rem.num < x.num := hnum_dec hrem_pos
      have hrem_num_pos : 0 < rem.num := Rat.num_pos.mpr hrem_pos
      have hrem_toNat : rem.num.toNat ≤ k := by omega
      have hA' : ∀ m : ℕ, 1 / rem ≤ (m : ℚ) → m ∈ A \ {n} := by
        intro m hm
        have hn_lt_inv_rem : (n : ℚ) < 1 / rem := by
          rw [lt_div_iff₀ hrem_pos]
          have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
          have := (lt_div_iff₀ hn_pos).mp hrem_lt_inv
          linarith
        have hn_lt_m : (n : ℚ) < (m : ℚ) := lt_of_lt_of_le hn_lt_inv_rem hm
        have hm_ne_n : m ≠ n := by
          intro heq
          rw [heq] at hn_lt_m
          exact lt_irrefl _ hn_lt_m
        have hm_ge_1x : 1 / x ≤ (m : ℚ) := le_trans hn_ge (le_of_lt hn_lt_m)
        exact ⟨hA m hm_ge_1x, hm_ne_n⟩
      cases t with
      | zero => omega
      | succ t' =>
        rw [greedyUnitFractionRem]
        simp only [hx_not_nonpos, ↓reduceIte]
        change greedyUnitFractionRem (A \ {n}) rem t' = 0
        exact ih (A \ {n}) rem ⟨hrem_pos, hrem_lt1⟩ hrem_toNat hA' t' (by omega)

/-- In 1202 Fibonacci observed that this process terminates for any `x ∈ (0, 1)` when `A = ℕ`. -/
theorem erdos_282_fibonacci {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    greedyUnitFractionRem .univ x =ᶠ[atTop] 0 := by
  rw [Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨x.num.toNat, fun t ht => ?_⟩
  exact greedyUnitFractionRem_eq_zero_of_ge x.num.toNat .univ x hx (le_refl _)
    (fun _ _ => Set.mem_univ _) t ht

/-- 显式有限埃及分数分解（带下界控制）：
若 `1 ≤ M`、`x ∈ (0, 1)` 且 `x < 1 / M`，则存在有限集合 `s : Finset ℕ`，
其中每个分母都严格大于 `M`，且 `∑ d ∈ s, (1 / d : ℚ) = x`。 -/
theorem exists_egyptian_gt :
    ∀ k : ℕ, ∀ (x : ℚ) (M : ℕ),
      1 ≤ M → 0 < x → x < 1 → x < 1 / (M : ℚ) → x.num.toNat ≤ k →
      ∃ s : Finset ℕ, (∀ d ∈ s, M < d) ∧ ∑ d ∈ s, (1 / (d : ℚ)) = x := by
  intro k
  induction k with
  | zero =>
    intro x _ _ hx0 _ _ hle
    have hnum_pos : 0 < x.num := Rat.num_pos.mpr hx0
    omega
  | succ k ih =>
    intro x M hM1 hx0 hx1 hxM hle
    let S : Set ℕ := { n : ℕ | 1 / x ≤ (n : ℚ) }
    have hS_ne : S.Nonempty := exists_nat_ge (1 / x)
    let n : ℕ := sInf S
    have hn_ge : 1 / x ≤ (n : ℚ) := Nat.sInf_mem hS_ne
    have hn_min : ∀ m : ℕ, m < n → (m : ℚ) < 1 / x := by
      intro m hmlt
      by_contra hge
      push Not at hge
      exact absurd (Nat.sInf_le hge) (not_le.mpr hmlt)
    obtain ⟨hn2, hrem_nonneg, hrem_lt_inv, hnum_dec⟩ :=
      greedy_step_props hx0 hx1 hn_ge hn_min
    have hM_lt_n : M < n := by
      have hM_pos : (0 : ℚ) < (M : ℚ) := by positivity
      have hM_lt : (M : ℚ) < 1 / x := by
        rw [lt_div_iff₀ hx0]
        have := (lt_div_iff₀ hM_pos).mp hxM
        linarith
      have hM_lt_n_q : (M : ℚ) < (n : ℚ) := lt_of_lt_of_le hM_lt hn_ge
      exact_mod_cast hM_lt_n_q
    let rem : ℚ := x - 1 / (n : ℚ)
    rcases eq_or_lt_of_le hrem_nonneg with hrem0 | hrem_pos
    · refine ⟨{n}, ?_, ?_⟩
      · intro d hd
        rw [Finset.mem_singleton.mp hd]
        exact hM_lt_n
      · rw [Finset.sum_singleton]
        linarith
    · have hrem_lt1 : rem < 1 := by
        have hn_ge2 : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
        have hinv : 1 / (n : ℚ) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        exact lt_trans hrem_lt_inv hinv
      have hnum_lt : rem.num < x.num := hnum_dec hrem_pos
      have hrem_num_pos : 0 < rem.num := Rat.num_pos.mpr hrem_pos
      have hrem_toNat : rem.num.toNat ≤ k := by omega
      obtain ⟨s', hs'_gt, hs'_sum⟩ :=
        ih rem n (by omega) hrem_pos hrem_lt1 hrem_lt_inv hrem_toNat
      have hn_not_mem : n ∉ s' := fun hmem => lt_irrefl n (hs'_gt n hmem)
      refine ⟨insert n s', ?_, ?_⟩
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl | hd'
        · exact hM_lt_n
        · exact lt_trans hM_lt_n (hs'_gt d hd')
      · rw [Finset.sum_insert hn_not_mem, hs'_sum]
        dsimp [rem]
        ring

end Erdos282

#print axioms Erdos282.erdos_282_fibonacci
#print axioms Erdos282.exists_egyptian_gt
