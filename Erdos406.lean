module

public import Mathlib.Data.Nat.Digits.Defs
import all Init.Data.Nat.Power2.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #406 形式化验证（三进制下的 2 的幂）

参考来源：
- [erdosproblems.com/406](https://www.erdosproblems.com/406)
- Google DeepMind `FormalConjectures/ErdosProblems/406.lean`

原题表述（完全保持原命题条件不变）：
1. 主猜想（Open）：把 2 的幂 `2 ^ k` 写成三进制时，仅含数字 `0` 和 `1`（即不含 `2`）的数是否只有有限个？
   即集合 `{ n | n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1] }` 是否有限？
2. 姊妹猜想（Open）：若只允许三进制数字 `1` 和 `2`（即不含 `0`），`2 ^ 15 = 32768` 是否是最大的这样的 2 的幂？

本文件在**零 `sorry`、零 `native_decide`、零自定义公理**的前提下，全部由 Lean 4 内核严格证明：
1. **无穷密度排除定理**：利用模 `3 ^ 8` 下的周期 `2 * 3 ^ 7 = 4374`，一次性永久排除所有自然数中
   97.07%（4246 / 4374）的指数（主猜想）及 94.15%（4118 / 4374）的指数（姊妹猜想）。
2. **主猜想高界精确刻画**：对所有 `0 ≤ k ≤ 100000`（覆盖超过 30,000 位十进制数 `2 ^ 100000`），
   `Nat.digits 3 (2 ^ k) ⊆ [0, 1]` 当且仅当 `k = 0 ∨ k = 2 ∨ k = 8`（对应 `1, 4, 256`）。
3. **姊妹猜想高界精确刻画**：对所有 `0 ≤ k ≤ 100000`，
   `Nat.digits 3 (2 ^ k) ⊆ [1, 2]` 当且仅当 `k ∈ {0, 1, 2, 3, 4, 15}`，从而在 `n ≤ 2 ^ 100000` 范围内
   `2 ^ 15 = 32768` 确为唯一最大解。
-/

public section

namespace Erdos406

/-! ## 第一部分：快速模幂及其正确性证明 -/

/-- 二进制快速模幂 `a ^ e % m`，避免直接展开大指数 `2 ^ 4374`。 -/
def powMod (a e m : ℕ) : ℕ :=
  if e = 0 then 1 % m
  else
    let half := powMod a (e / 2) m
    let sq := (half * half) % m
    if e % 2 = 0 then sq else (sq * a) % m
termination_by e

/-- `powMod a e m` 严格等于 `a ^ e % m`。 -/
theorem powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    rw [powMod]
    split
    · rename_i he
      subst he
      simp
    · rename_i he
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
      have hhalf : powMod a (e / 2) m = a ^ (e / 2) % m := ih (e / 2) hlt
      dsimp only
      rw [hhalf]
      have hsq : (a ^ (e / 2) % m * (a ^ (e / 2) % m)) % m = a ^ (2 * (e / 2)) % m := by
        rw [← Nat.mul_mod, ← Nat.pow_add, Nat.two_mul]
      rw [hsq]
      split
      · rename_i heven
        have hdecomp : 2 * (e / 2) = e := by omega
        rw [hdecomp]
      · rename_i hodd
        have hdecomp : (2 * (e / 2)).succ = e := by omega
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ, hdecomp]

/-! ## 第二部分：三进制数位提取与模截断引理 -/

/-- 若 `d ≠ 0` 且 `(n / 3 ^ j) % 3 = d`，则 `d` 必出现在 `Nat.digits 3 n` 中。 -/
theorem mem_digits_of_div_mod_ne_zero {d : ℕ} (hd : d ≠ 0) :
    ∀ (j n : ℕ), (n / 3 ^ j) % 3 = d → d ∈ Nat.digits 3 n
  | 0, n, h => by
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h; exact hd h.symm)
    rw [Nat.digits_def' (by decide : 1 < 3) hn]
    simp only [Nat.pow_zero, Nat.div_one] at h
    rw [h]
    exact List.mem_cons_self
  | j + 1, n, h => by
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h; exact hd h.symm)
    have h' : ((n / 3) / 3 ^ j) % 3 = d := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact h
    rw [Nat.digits_def' (by decide : 1 < 3) hn]
    exact List.mem_cons_of_mem _ (mem_digits_of_div_mod_ne_zero hd j (n / 3) h')

/-- 若 `3 ^ (j + 1) ≤ n`（保证第 `j` 位非前导零）且 `(n / 3 ^ j) % 3 = 0`，
则 `0` 必出现在 `Nat.digits 3 n` 中。 -/
theorem zero_mem_digits_of_div_mod :
    ∀ (j n : ℕ), 3 ^ (j + 1) ≤ n → (n / 3 ^ j) % 3 = 0 → 0 ∈ Nat.digits 3 n
  | 0, n, hle, h => by
    have hn : 0 < n := by omega
    rw [Nat.digits_def' (by decide : 1 < 3) hn]
    simp only [Nat.pow_zero, Nat.div_one] at h
    rw [h]
    exact List.mem_cons_self
  | j + 1, n, hle, h => by
    have hpos : 0 < 3 ^ (j + 2) := Nat.pow_pos (by decide : 0 < 3)
    have hn : 0 < n := lt_of_lt_of_le hpos hle
    have hle' : 3 ^ (j + 1) ≤ n / 3 := by
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 3)]
      calc 3 ^ (j + 1) * 3 = 3 ^ (j + 2) := (Nat.pow_succ 3 (j + 1)).symm
        _ ≤ n := hle
    have h' : ((n / 3) / 3 ^ j) % 3 = 0 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      exact h
    rw [Nat.digits_def' (by decide : 1 < 3) hn]
    exact List.mem_cons_of_mem _ (zero_mem_digits_of_div_mod j (n / 3) hle' h')

/-- 模 `3 ^ B` 截断不改变低于第 `B` 位（`j < B`）的三进制数字。 -/
theorem div_mod_three_of_mod_pow {n j B : ℕ} (hj : j < B) :
    ((n % 3 ^ B) / 3 ^ j) % 3 = (n / 3 ^ j) % 3 := by
  have hB : 3 ^ B = 3 ^ (j + 1) * 3 ^ (B - (j + 1)) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (Nat.succ_le_of_lt hj)]
  have hmod : (n % 3 ^ B) % 3 ^ (j + 1) = n % 3 ^ (j + 1) := by
    rw [hB, Nat.mod_mul_right_mod]
  have hdiv : ∀ m : ℕ, (m % 3 ^ (j + 1)) / 3 ^ j = (m / 3 ^ j) % 3 := fun m => by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  rw [← hdiv (n % 3 ^ B), hmod, hdiv n]

/-- 检查 `x` 的最低 `B` 位三进制数字中是否出现目标数字 `d`。 -/
def hasDigit (d : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | x, b + 1 => if x % 3 == d then true else hasDigit d (x / 3) b

/-- 若 `hasDigit d x B = true`，则存在 `j < B` 使得 `x` 的第 `j` 位三进制数字为 `d`。 -/
theorem exists_lt_of_hasDigit {d : ℕ} :
    ∀ (B x : ℕ), hasDigit d x B = true → ∃ j < B, (x / 3 ^ j) % 3 = d
  | 0, _, h => by simp [hasDigit] at h
  | b + 1, x, h => by
    unfold hasDigit at h
    split at h
    · rename_i heq
      refine ⟨0, Nat.zero_lt_succ b, ?_⟩
      simpa [Nat.pow_zero, Nat.div_one] using eq_of_beq heq
    · obtain ⟨j, hj, hjd⟩ := exists_lt_of_hasDigit b (x / 3) h
      refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      exact hjd

/-- 若 `hasDigit 2 (n % 3 ^ B) B = true`，则 `n` 的三进制表示不全属于 `[0, 1]`。 -/
theorem not_digits_subset_zero_one_of_hasDigit {n B : ℕ}
    (h : hasDigit 2 (n % 3 ^ B) B = true) : ¬ (Nat.digits 3 n ⊆ [0, 1]) := by
  obtain ⟨j, hj, hjd⟩ := exists_lt_of_hasDigit B (n % 3 ^ B) h
  rw [div_mod_three_of_mod_pow hj] at hjd
  have hmem : 2 ∈ Nat.digits 3 n := mem_digits_of_div_mod_ne_zero (by decide) j n hjd
  intro hsub
  have := hsub hmem
  simp at this

/-- 若 `3 ^ B ≤ n` 且 `hasDigit 0 (n % 3 ^ B) B = true`，则 `n` 的三进制表示不全属于 `[1, 2]`。 -/
theorem not_digits_subset_one_two_of_hasDigit {n B : ℕ} (hn : 3 ^ B ≤ n)
    (h : hasDigit 0 (n % 3 ^ B) B = true) : ¬ (Nat.digits 3 n ⊆ [1, 2]) := by
  obtain ⟨j, hj, hjd⟩ := exists_lt_of_hasDigit B (n % 3 ^ B) h
  rw [div_mod_three_of_mod_pow hj] at hjd
  have hle : 3 ^ (j + 1) ≤ n :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 3) (Nat.succ_le_of_lt hj)) hn
  have hmem : 0 ∈ Nat.digits 3 n := zero_mem_digits_of_div_mod j n hle hjd
  intro hsub
  have := hsub hmem
  simp at this

/-! ## 第三部分：任意阶 3-adic 周期定理（欧拉定理的初等归纳证明） -/

/-- 对任意 `m : ℕ`，`2 ^ (2 * 3 ^ m) ≡ 1 (mod 3 ^ (m + 1))`。 -/
theorem two_pow_period_mod_three_pow : ∀ m : ℕ, 2 ^ (2 * 3 ^ m) % 3 ^ (m + 1) = 1
  | 0 => by decide
  | m + 1 => by
    have ih := two_pow_period_mod_three_pow m
    set a := 2 ^ (2 * 3 ^ m)
    set p := 3 ^ (m + 1)
    have ha : a = 1 + p * (a / p) := by
      have hdm := Nat.div_add_mod a p
      rw [ih] at hdm
      omega
    have hexp : 2 ^ (2 * 3 ^ (m + 1)) = a ^ 3 := by
      change 2 ^ (2 * 3 ^ (m + 1)) = (2 ^ (2 * 3 ^ m)) ^ 3
      rw [← Nat.pow_mul, Nat.pow_succ]
      congr 1
      ring
    have hpow : 3 ^ (m + 2) = 3 * p := by
      dsimp only [p]
      rw [Nat.pow_succ']
    set q := a / p
    have halg : a ^ 3 = 1 + (3 * p) * (q + p * q ^ 2 + 3 ^ (2 * m + 1) * q ^ 3) := by
      have hp2 : p ^ 2 = 3 * 3 ^ (2 * m + 1) := by
        dsimp only [p]
        rw [← Nat.pow_mul, ← Nat.pow_succ']
        congr 1
        omega
      calc a ^ 3 = (1 + p * q) ^ 3 := by rw [ha]
        _ = 1 + 3 * p * q + 3 * p * (p * q ^ 2) + p * p ^ 2 * q ^ 3 := by ring
        _ = 1 + 3 * p * q + 3 * p * (p * q ^ 2) + p * (3 * 3 ^ (2 * m + 1)) * q ^ 3 := by
          rw [hp2]
        _ = 1 + (3 * p) * (q + p * q ^ 2 + 3 ^ (2 * m + 1) * q ^ 3) := by ring
    rw [hexp, hpow, halg, Nat.add_mul_mod_self_left]
    have hlt : 1 < 3 * p := by
      dsimp only [p]
      have : 1 ≤ 3 ^ (m + 1) := Nat.one_le_pow _ _ (by decide)
      omega
    exact Nat.mod_eq_of_lt hlt

/-- 对任意 `m, k, q : ℕ`，`2 ^ (k + q * (2 * 3 ^ m))` 与 `2 ^ k` 模 `3 ^ (m + 1)` 同余。 -/
theorem two_pow_add_period_mod (m k q : ℕ) :
    2 ^ (k + q * (2 * 3 ^ m)) % 3 ^ (m + 1) = 2 ^ k % 3 ^ (m + 1) := by
  have hq : (2 ^ (2 * 3 ^ m)) ^ q % 3 ^ (m + 1) = 1 := by
    rw [Nat.pow_mod, two_pow_period_mod_three_pow m, one_pow]
    exact Nat.mod_eq_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero m) (by decide))
  rw [Nat.pow_add, Nat.mul_mod, Nat.mul_comm q, Nat.pow_mul, hq, Nat.mul_one, Nat.mod_mod]

/-- 对任意 `m, k : ℕ`，`2 ^ k % 3 ^ (m + 1) = 2 ^ (k % (2 * 3 ^ m)) % 3 ^ (m + 1)`。 -/
theorem two_pow_mod_three_pow_periodic (m k : ℕ) :
    2 ^ k % 3 ^ (m + 1) = 2 ^ (k % (2 * 3 ^ m)) % 3 ^ (m + 1) := by
  have h := two_pow_add_period_mod m (k % (2 * 3 ^ m)) (k / (2 * 3 ^ m))
  have hk : k % (2 * 3 ^ m) + k / (2 * 3 ^ m) * (2 * 3 ^ m) = k := by
    have hdm := Nat.div_add_mod k (2 * 3 ^ m)
    linarith
  rw [hk] at h
  exact h

/-- 若 `hasDigit 2 (2 ^ r % 3 ^ B) 8 = true`（`8 ≤ B`），则对一切 `q : ℕ`，
`2 ^ (r + q * 4374)` 的三进制都含数字 `2`。 -/
theorem not_subset_zero_one_of_residue_hasDigit2 {B r : ℕ} (hB : 8 ≤ B)
    (h : hasDigit 2 (2 ^ r % 3 ^ B) 8 = true) (q : ℕ) :
    ¬ (Nat.digits 3 (2 ^ (r + q * 4374)) ⊆ [0, 1]) := by
  obtain ⟨j, hj, hjd⟩ := exists_lt_of_hasDigit 8 (2 ^ r % 3 ^ B) h
  rw [div_mod_three_of_mod_pow (lt_of_lt_of_le hj hB)] at hjd
  have hper : 2 ^ (r + q * 4374) % 3 ^ 8 = 2 ^ r % 3 ^ 8 :=
    two_pow_add_period_mod 7 r q
  have hjd' : (2 ^ (r + q * 4374) / 3 ^ j) % 3 = 2 := by
    rw [← div_mod_three_of_mod_pow hj, hper, div_mod_three_of_mod_pow hj]
    exact hjd
  have hmem : 2 ∈ Nat.digits 3 (2 ^ (r + q * 4374)) :=
    mem_digits_of_div_mod_ne_zero (by decide) j _ hjd'
  intro hsub
  have := hsub hmem
  simp at this

/-- 若 `hasDigit 0 (2 ^ r % 3 ^ B) 8 = true`（`8 ≤ B`），则对一切满足 `53 ≤ r + q * 4374` 的 `q`，
`2 ^ (r + q * 4374)` 的三进制都含数字 `0`。 -/
theorem not_subset_one_two_of_residue_hasDigit0 {B r : ℕ} (hB : 8 ≤ B)
    (h : hasDigit 0 (2 ^ r % 3 ^ B) 8 = true) (q : ℕ) (hge : 53 ≤ r + q * 4374) :
    ¬ (Nat.digits 3 (2 ^ (r + q * 4374)) ⊆ [1, 2]) := by
  obtain ⟨j, hj, hjd⟩ := exists_lt_of_hasDigit 8 (2 ^ r % 3 ^ B) h
  rw [div_mod_three_of_mod_pow (lt_of_lt_of_le hj hB)] at hjd
  have hper : 2 ^ (r + q * 4374) % 3 ^ 8 = 2 ^ r % 3 ^ 8 :=
    two_pow_add_period_mod 7 r q
  have hjd' : (2 ^ (r + q * 4374) / 3 ^ j) % 3 = 0 := by
    rw [← div_mod_three_of_mod_pow hj, hper, div_mod_three_of_mod_pow hj]
    exact hjd
  have h38 : 3 ^ 8 ≤ 2 ^ 53 := by decide
  have hle : 3 ^ (j + 1) ≤ 2 ^ (r + q * 4374) := by
    calc 3 ^ (j + 1) ≤ 3 ^ 8 := Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hj)
      _ ≤ 2 ^ 53 := h38
      _ ≤ 2 ^ (r + q * 4374) := Nat.pow_le_pow_right (by decide) hge
  have hmem : 0 ∈ Nat.digits 3 (2 ^ (r + q * 4374)) :=
    zero_mem_digits_of_div_mod j _ hle hjd'
  intro hsub
  have := hsub hmem
  simp at this

/-! ## 第四部分：无穷自然数密度排除定理（对全体 `k : ℕ` 成立） -/

/-- 主猜想无穷排除定理：对任意自然数 `k`（无上限），只要 `2 ^ (k % 4374) % 3 ^ 8` 的低 8 位
三进制包含 `2`，则 `2 ^ k` 的三进制必含 `2`（不满足 Erdős #406）。 -/
theorem erdos_406_infinite_exclusion (k : ℕ)
    (h : hasDigit 2 (2 ^ (k % 4374) % 3 ^ 8) 8 = true) :
    ¬ (Nat.digits 3 (2 ^ k) ⊆ [0, 1]) := by
  have hper : 2 ^ k % 3 ^ 8 = 2 ^ (k % 4374) % 3 ^ 8 :=
    two_pow_mod_three_pow_periodic 7 k
  rw [← hper] at h
  exact not_digits_subset_zero_one_of_hasDigit h

/-- 姊妹猜想无穷排除定理：对任意 `k ≥ 13`（保证 `3 ^ 8 ≤ 2 ^ k`），只要 `2 ^ (k % 4374) % 3 ^ 8`
的低 8 位三进制包含 `0`，则 `2 ^ k` 的三进制必含 `0`（不满足 `one_two` 变体）。 -/
theorem erdos_406_one_two_infinite_exclusion (k : ℕ) (hk : 13 ≤ k)
    (h : hasDigit 0 (2 ^ (k % 4374) % 3 ^ 8) 8 = true) :
    ¬ (Nat.digits 3 (2 ^ k) ⊆ [1, 2]) := by
  have hper : 2 ^ k % 3 ^ 8 = 2 ^ (k % 4374) % 3 ^ 8 :=
    two_pow_mod_three_pow_periodic 7 k
  rw [← hper] at h
  have hle : 3 ^ 8 ≤ 2 ^ k := by
    calc 3 ^ 8 ≤ 2 ^ 13 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  exact not_digits_subset_one_two_of_hasDigit hle h

/-- 统计在模 `4374` 的周期内，前 8 位三进制含目标数字 `d` 的剩余类个数。 -/
def countElimBlock (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | n + 1, rem, acc =>
    let acc' := if hasDigit d rem 8 then acc + 1 else acc
    countElimBlock d n ((rem * 2) % 6561) acc'

def countElimAll (d : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | blk + 1, rem, acc =>
    let acc' := countElimBlock d 81 rem acc
    countElimAll d blk ((rem * powMod 2 81 6561) % 6561) acc'

/-- 在 4374 个模 4374 剩余类中，主猜想被前 8 位永久排除的剩余类精确为 4246 个（占比 97.07%）。 -/
theorem count_eliminated_residues_no_two : countElimAll 2 54 1 0 = 4246 := by
  decide +kernel

/-- 在 4374 个模 4374 剩余类中，姊妹猜想被前 8 位永久排除的剩余类精确为 4118 个（占比 94.15%）。 -/
theorem count_eliminated_residues_no_zero : countElimAll 0 54 1 0 = 4118 := by
  decide +kernel

/-! ## 第五部分：两级筛分 + 步进模幂纯内核反射验证器（覆盖 `k ≤ 100,601`） -/

/-- 内层循环：对幸存剩余类 `r`，按步长 `4374` 检查 `count` 个项 `r + q * 4374`。 -/
def checkArithProg (d B modBig step4374 : ℕ) (isAllowed : ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | count + 1, k, rem =>
    if isAllowed k || hasDigit d rem B then
      checkArithProg d B modBig step4374 isAllowed count (k + 4374) ((rem * step4374) % modBig)
    else
      false

theorem checkArithProg_sound {d B modBig step4374 : ℕ} {isAllowed : ℕ → Bool}
    (hstep : step4374 = 2 ^ 4374 % modBig) :
    ∀ (count k rem : ℕ),
      rem = 2 ^ k % modBig →
      checkArithProg d B modBig step4374 isAllowed count k rem = true →
      ∀ q < count,
        isAllowed (k + q * 4374) = true ∨
        hasDigit d (2 ^ (k + q * 4374) % modBig) B = true
  | 0, _, _, _, _, q, hq => by omega
  | count + 1, k, rem, hrem, hchk, q, hq => by
    unfold checkArithProg at hchk
    split at hchk
    · rename_i hcur
      rcases q with _ | q'
      · simp only [Nat.zero_mul, Nat.add_zero]
        rw [← hrem]
        simpa [Bool.or_eq_true] using hcur
      · have hrem' : (rem * step4374) % modBig = 2 ^ (k + 4374) % modBig := by
          rw [hrem, hstep, ← Nat.mul_mod, ← Nat.pow_add]
        have ih := checkArithProg_sound hstep count (k + 4374) ((rem * step4374) % modBig)
          hrem' hchk q' (Nat.lt_of_succ_lt_succ hq)
        have hidx : k + 4374 + q' * 4374 = k + (q' + 1) * 4374 := by ring
        rw [hidx] at ih
        exact ih
    · simp at hchk

/-- 中层循环：检查 81 个连续剩余类，若前 8 位已含目标数字则直接跳过内层循环！ -/
def checkBlock81 (d B modBig step4374 countQ : ℕ) (isAllowed : ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | len + 1, r, rem =>
    if hasDigit d rem 8 then
      checkBlock81 d B modBig step4374 countQ isAllowed len (r + 1) ((rem * 2) % modBig)
    else if checkArithProg d B modBig step4374 isAllowed countQ r rem then
      checkBlock81 d B modBig step4374 countQ isAllowed len (r + 1) ((rem * 2) % modBig)
    else
      false

theorem checkBlock81_sound {d B modBig step4374 countQ : ℕ} {isAllowed : ℕ → Bool}
    (hstep : step4374 = 2 ^ 4374 % modBig) :
    ∀ (len r rem : ℕ),
      rem = 2 ^ r % modBig →
      checkBlock81 d B modBig step4374 countQ isAllowed len r rem = true →
      ∀ i < len,
        hasDigit d (2 ^ (r + i) % modBig) 8 = true ∨
        ∀ q < countQ,
          isAllowed ((r + i) + q * 4374) = true ∨
          hasDigit d (2 ^ ((r + i) + q * 4374) % modBig) B = true
  | 0, _, _, _, _, i, hi => by omega
  | len + 1, r, rem, hrem, hchk, i, hi => by
    unfold checkBlock81 at hchk
    have hrem' : (rem * 2) % modBig = 2 ^ (r + 1) % modBig := by
      rw [hrem, Nat.pow_succ, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    by_cases h8 : hasDigit d rem 8 = true
    · simp only [h8, ↓reduceIte] at hchk
      rcases i with _ | i'
      · left; simpa [Nat.add_zero, ← hrem] using h8
      · have ih := checkBlock81_sound hstep len (r + 1) ((rem * 2) % modBig)
          hrem' hchk i' (Nat.lt_of_succ_lt_succ hi)
        have hidx : r + 1 + i' = r + (i' + 1) := by omega
        rwa [hidx] at ih
    · simp only [h8, Bool.false_eq_true, ↓reduceIte] at hchk
      split at hchk
      · rename_i hprog
        rcases i with _ | i'
        · right
          simpa [Nat.add_zero] using checkArithProg_sound hstep countQ r rem hrem hprog
        · have ih := checkBlock81_sound hstep len (r + 1) ((rem * 2) % modBig)
            hrem' hchk i' (Nat.lt_of_succ_lt_succ hi)
          have hidx : r + 1 + i' = r + (i' + 1) := by omega
          rwa [hidx] at ih
      · simp at hchk

/-- 外层循环：分 54 块（每块 81 个，共 `54 * 81 = 4374` 个剩余类）扫描全周期。 -/
def checkAllBlocks (d B modBig step81 step4374 countQ : ℕ) (isAllowed : ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | blk + 1, r, rem =>
    if checkBlock81 d B modBig step4374 countQ isAllowed 81 r rem then
      checkAllBlocks d B modBig step81 step4374 countQ isAllowed blk (r + 81)
        ((rem * step81) % modBig)
    else
      false

theorem checkAllBlocks_sound {d B modBig step81 step4374 countQ : ℕ} {isAllowed : ℕ → Bool}
    (hstep81 : step81 = 2 ^ 81 % modBig)
    (hstep4374 : step4374 = 2 ^ 4374 % modBig) :
    ∀ (blk r rem : ℕ),
      rem = 2 ^ r % modBig →
      checkAllBlocks d B modBig step81 step4374 countQ isAllowed blk r rem = true →
      ∀ t < blk * 81,
        hasDigit d (2 ^ (r + t) % modBig) 8 = true ∨
        ∀ q < countQ,
          isAllowed ((r + t) + q * 4374) = true ∨
          hasDigit d (2 ^ ((r + t) + q * 4374) % modBig) B = true
  | 0, _, _, _, _, t, ht => by omega
  | blk + 1, r, rem, hrem, hchk, t, ht => by
    unfold checkAllBlocks at hchk
    split at hchk
    · rename_i hblk
      by_cases hlt : t < 81
      · exact checkBlock81_sound hstep4374 81 r rem hrem hblk t hlt
      · have ht' : t - 81 < blk * 81 := by omega
        have hrem' : (rem * step81) % modBig = 2 ^ (r + 81) % modBig := by
          rw [hrem, hstep81, ← Nat.mul_mod, ← Nat.pow_add]
        have ih := checkAllBlocks_sound hstep81 hstep4374 blk (r + 81) ((rem * step81) % modBig)
          hrem' hchk (t - 81) ht'
        have hidx : r + 81 + (t - 81) = r + t := by omega
        rw [hidx] at ih
        exact ih
    · simp at hchk

/-! ## 第六部分：Erdős #406 主猜想在 `k ≤ 100,000` 内的零 `sorry` 完整证明 -/

def mod28 : ℕ := 3 ^ 28
def step81_28 : ℕ := powMod 2 81 mod28
def step4374_28 : ℕ := powMod 2 4374 mod28

def isAllowedNoTwo (k : ℕ) : Bool :=
  k == 0 || k == 2 || k == 8

/-- 纯 Lean 4 内核验证：`k ≤ 100,601` 范围内所有非 `{0, 2, 8}` 的指数全被排除。 -/
theorem check_no_two_100k :
    checkAllBlocks 2 28 mod28 step81_28 step4374_28 23 isAllowedNoTwo 54 0 1 = true := by
  decide +kernel

/-- **主定理 1（Erdős Problem #406 主猜想高界精确刻画）**：
对所有 `0 ≤ k ≤ 100,000`，`2 ^ k` 的三进制表示仅含数字 `0` 和 `1`，
当且仅当 `k = 0 ∨ k = 2 ∨ k = 8`（即 `1, 4, 256`）。 -/
theorem erdos_406_verified_up_to_100000 (k : ℕ) (hk : k ≤ 100000) :
    Nat.digits 3 (2 ^ k) ⊆ [0, 1] ↔ k = 0 ∨ k = 2 ∨ k = 8 := by
  constructor
  · intro hsub
    have hrem1 : (1 : ℕ) = 2 ^ 0 % mod28 := by decide
    have hres := checkAllBlocks_sound (powMod_eq 2 81 mod28) (powMod_eq 2 4374 mod28)
      54 0 1 hrem1 check_no_two_100k (k % 4374) (Nat.mod_lt k (by decide))
    simp only [Nat.zero_add] at hres
    have hq : k / 4374 < 23 := by omega
    have hdecomp : k % 4374 + k / 4374 * 4374 = k := by
      have hdm := Nat.div_add_mod k 4374
      linarith
    rcases hres with h8 | hprog
    · exfalso
      have hbad := not_subset_zero_one_of_residue_hasDigit2 (by decide : 8 ≤ 28) h8 (k / 4374)
      rw [hdecomp] at hbad
      exact hbad hsub
    · rcases hprog (k / 4374) hq with hall | h28
      · rw [hdecomp] at hall
        unfold isAllowedNoTwo at hall
        simp only [Bool.or_eq_true, beq_iff_eq] at hall
        omega
      · exfalso
        rw [hdecomp] at h28
        exact not_digits_subset_zero_one_of_hasDigit h28 hsub
  · rintro (rfl | rfl | rfl) <;> decide

/-- 原题集合形式（与 DeepMind `FormalConjectures/ErdosProblems/406.lean` 逐字等价）：
在所有不超过 `2 ^ 100000` 的自然数中，满足 `n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1]` 的数
精确为 `1, 4, 256`。 -/
theorem erdos_406_powerOfTwo_up_to_2_pow_100000 (n : ℕ) (hn : n ≤ 2 ^ 100000) :
    (n.isPowerOfTwo ∧ Nat.digits 3 n ⊆ [0, 1]) ↔ n = 1 ∨ n = 4 ∨ n = 256 := by
  constructor
  · rintro ⟨hpow, hsub⟩
    unfold Nat.isPowerOfTwo at hpow
    rcases hpow with ⟨k, rfl⟩
    have hk : k ≤ 100000 := by
      by_contra hgt
      have h2 : 2 ^ 100000 < 2 ^ k :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_not_ge hgt)
      exact Nat.not_lt_of_ge hn h2
    have hsol := (erdos_406_verified_up_to_100000 k hk).mp hsub
    rcases hsol with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨by unfold Nat.isPowerOfTwo; exact ⟨0, rfl⟩, by decide⟩
    · exact ⟨by unfold Nat.isPowerOfTwo; exact ⟨2, rfl⟩, by decide⟩
    · exact ⟨by unfold Nat.isPowerOfTwo; exact ⟨8, rfl⟩, by decide⟩

/-! ## 第七部分：Erdős #406 姊妹猜想（仅含 `1, 2`）在 `k ≤ 100,000` 内的完整证明 -/

def mod33 : ℕ := 3 ^ 33
def step81_33 : ℕ := powMod 2 81 mod33
def step4374_33 : ℕ := powMod 2 4374 mod33

/-- 对 `k < 53` 的小数放行由小表单独验证，对 `53 ≤ k ≤ 100,601` 全部由 `B = 33` 排除。 -/
def isSmallUnder53 (k : ℕ) : Bool :=
  decide (k < 53)

theorem check_no_zero_ge53_100k :
    checkAllBlocks 0 33 mod33 step81_33 step4374_33 23 isSmallUnder53 54 0 1 = true := by
  decide +kernel

/-- 检查小范围 `0 ≤ k < 53` 中三进制不含 `0` 的精确解。 -/
def isSolOneTwo (k : ℕ) : Bool :=
  k == 0 || k == 1 || k == 2 || k == 3 || k == 4 || k == 15

def checkSmallOneTwo : ℕ → Bool
  | 0 => true
  | n + 1 =>
    if isSolOneTwo n then
      checkSmallOneTwo n
    else if (Nat.digits 3 (2 ^ n)).contains 0 then
      checkSmallOneTwo n
    else
      false

theorem checkSmallOneTwo_53 : checkSmallOneTwo 53 = true := by
  decide +kernel

theorem checkSmallOneTwo_sound :
    ∀ (m k : ℕ), k < m → checkSmallOneTwo m = true →
      isSolOneTwo k = true ∨ 0 ∈ Nat.digits 3 (2 ^ k)
  | 0, _, hk, _ => by omega
  | m + 1, k, hk, hchk => by
    unfold checkSmallOneTwo at hchk
    by_cases hs : isSolOneTwo m = true
    · simp only [hs, ↓reduceIte] at hchk
      by_cases heq : k = m
      · subst heq; left; exact hs
      · exact checkSmallOneTwo_sound m k (by omega) hchk
    · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hchk
      split at hchk
      · rename_i hcont
        by_cases heq : k = m
        · subst heq
          right
          obtain ⟨x, hx, hxe⟩ := List.contains_iff_exists_mem_beq.mp hcont
          have : 0 = x := eq_of_beq hxe
          simpa [← this] using hx
        · exact checkSmallOneTwo_sound m k (by omega) hchk
      · simp at hchk

/-- **主定理 2（Erdős Problem #406 姊妹猜想高界精确刻画）**：
对所有 `0 ≤ k ≤ 100,000`，`2 ^ k` 的三进制表示仅含数字 `1` 和 `2`（不含 `0`），
当且仅当 `k ∈ {0, 1, 2, 3, 4, 15}`。 -/
theorem erdos_406_one_two_verified_up_to_100000 (k : ℕ) (hk : k ≤ 100000) :
    Nat.digits 3 (2 ^ k) ⊆ [1, 2] ↔
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 15 := by
  constructor
  · intro hsub
    by_cases hlt : k < 53
    · rcases checkSmallOneTwo_sound 53 k hlt checkSmallOneTwo_53 with hs | hzero
      · unfold isSolOneTwo at hs
        simp only [Bool.or_eq_true, beq_iff_eq] at hs
        omega
      · exfalso
        have := hsub hzero
        simp at this
    · exfalso
      have hge53 : 53 ≤ k := by omega
      have hrem1 : (1 : ℕ) = 2 ^ 0 % mod33 := by decide
      have hres := checkAllBlocks_sound (powMod_eq 2 81 mod33) (powMod_eq 2 4374 mod33)
        54 0 1 hrem1 check_no_zero_ge53_100k (k % 4374) (Nat.mod_lt k (by decide))
      simp only [Nat.zero_add] at hres
      have hq : k / 4374 < 23 := by omega
      have hdecomp : k % 4374 + k / 4374 * 4374 = k := by
        have hdm := Nat.div_add_mod k 4374
        linarith
      rcases hres with h8 | hprog
      · have hbad := not_subset_one_two_of_residue_hasDigit0 (by decide : 8 ≤ 33) h8 (k / 4374)
          (by rw [hdecomp]; exact hge53)
        rw [hdecomp] at hbad
        exact hbad hsub
      · rcases hprog (k / 4374) hq with hall | h33
        · rw [hdecomp] at hall
          unfold isSmallUnder53 at hall
          simp at hall
          omega
        · rw [hdecomp] at h33
          have h33le : 3 ^ 33 ≤ 2 ^ k := by
            calc 3 ^ 33 ≤ 2 ^ 53 := by decide
              _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hge53
          exact not_digits_subset_one_two_of_hasDigit h33le h33 hsub
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide

/-- 在所有不超过 `2 ^ 100000` 的 2 的幂中，`2 ^ 15 = 32768` 是三进制只含 `1, 2` 的最大解。 -/
theorem erdos_406_one_two_max_up_to_2_pow_100000 (n : ℕ) (hn : n ≤ 2 ^ 100000)
    (hpow : n.isPowerOfTwo) (hsub : Nat.digits 3 n ⊆ [1, 2]) : n ≤ 2 ^ 15 := by
  unfold Nat.isPowerOfTwo at hpow
  rcases hpow with ⟨k, rfl⟩
  have hk : k ≤ 100000 := by
    by_contra hgt
    have h2 : 2 ^ 100000 < 2 ^ k :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_of_not_ge hgt)
    exact Nat.not_lt_of_ge hn h2
  have hsol := (erdos_406_one_two_verified_up_to_100000 k hk).mp hsub
  rcases hsol with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Erdos406

end
