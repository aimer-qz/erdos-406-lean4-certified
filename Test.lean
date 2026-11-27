module

public import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 环境验证测试模块

用于验证 Lean 4 与 Mathlib 预编译缓存及 `lake build` 自动化构建流程是否正常工作。
-/

public section

/-- 使用 Mathlib 的 `ring` 策略证明整数平方差公式。 -/
theorem diff_of_squares (a b : ℤ) : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by
  ring

/-- 基于 Mathlib 的欧几里得素数无穷性定理，证明对任意自然数 `n` 存在严格大于 `n` 的素数。 -/
theorem exists_prime_gt (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p := by
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (n + 1)
  exact ⟨p, by linarith, hp_prime⟩

end
