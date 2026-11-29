module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #350 核心研究级定理形式化证明（Ryavec 定理）

与 Google DeepMind `FormalConjectures/ErdosProblems/350.lean` 的声明一致：
- `DistinctSubsetSums A`：有限集 `A ⊆ ℕ` 的所有子集之和互不相同。
- **`erdos_350`**：若正整数有限集 `A` 满足 `DistinctSubsetSums A`，则 `∑ n ∈ A, (1 / n : ℝ) < 2`。

证明核心思想（15 行纯初等代数，零微积分、零凸优化库）：
1. 将 `A` 按升序排为 `0 < a 0 < a 1 < ⋯ < a (k - 1)`。
2. 对每个 `m ≤ k`，前 `m` 个元素的所有 `2 ^ m` 个子集和互不相同且落在 `[0, ∑_{i<m} a i]`，
   故 `2 ^ m - 1 ≤ ∑_{i<m} a i`，即前缀和满足 `∑_{i<m} (a i - 2^i) ≥ 0`。
3. 在 `a i` 处做切线不等式：`1 / a i ≤ 1 / 2^i - (a i - 2^i) / (a i)^2`
   （化简后等价于 `(a i - 2^i)^2 ≥ 0`，恒成立！）。
4. 因 `a` 严格递增，权重 `w i = 1 / (a i)^2` 正且严格递减，由阿贝尔分部求和得
   `∑_{i<k} (a i - 2^i) / (a i)^2 ≥ 0`。
5. 合并得 `∑_{n ∈ A} 1 / n ≤ ∑_{i<k} 1 / 2^i = 2 - 2 / 2^k < 2`！
-/

public section

open Finset

namespace Erdos350

/-- 有限集 `A` 的所有子集之和互不相同。 -/
@[expose] def DistinctSubsetSums (A : Finset ℕ) : Prop :=
  (A.powerset : Set (Finset ℕ)).InjOn (fun s => ∑ x ∈ s, x)

/-- 核心代数引理 1：在 `a` 处画切线的严格不等式。 -/
private lemma tangent_ineq (a : ℝ) (ha : 0 < a) (i : ℕ) :
    1 / a ≤ 1 / (2 ^ i : ℝ) - (a - (2 ^ i : ℝ)) / a ^ 2 := by
  have h_sq : 0 ≤ (a - (2 ^ i : ℝ)) ^ 2 := sq_nonneg _
  have hden : 0 < a ^ 2 * (2 ^ i : ℝ) := by positivity
  have h_div : 0 ≤ (a - (2 ^ i : ℝ)) ^ 2 / (a ^ 2 * (2 ^ i : ℝ)) :=
    div_nonneg h_sq (le_of_lt hden)
  have h_eq :
      1 / (2 ^ i : ℝ) - (a - (2 ^ i : ℝ)) / a ^ 2 - 1 / a =
        (a - (2 ^ i : ℝ)) ^ 2 / (a ^ 2 * (2 ^ i : ℝ)) := by
    field_simp
    ring
  linarith

/-- 核心组合引理 2：子集和互异的有限集 `B` 必满足 `2 ^ |B| ≤ (∑ x ∈ B, x) + 1`。 -/
private lemma subset_sum_lower_bound (B : Finset ℕ) (hB : DistinctSubsetSums B) :
    2 ^ B.card ≤ (∑ x ∈ B, x) + 1 := by
  have h_card : (B.powerset.image (fun s => ∑ x ∈ s, x)).card = 2 ^ B.card := by
    rw [Finset.card_image_of_injOn hB, Finset.card_powerset]
  have h_subset : B.powerset.image (fun s => ∑ x ∈ s, x) ⊆ Finset.Iic (∑ x ∈ B, x) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    rw [Finset.mem_Iic]
    exact Finset.sum_le_sum_of_subset (Finset.mem_powerset.mp hs)
  have h_bound := Finset.card_le_card h_subset
  rw [h_card, Nat.card_Iic] at h_bound
  exact h_bound

/-- 阿贝尔分部求和下界：若前缀和恒非负且权重非负递减，则加权和恒非负。 -/
private lemma abel_sum_nonneg :
    ∀ k : ℕ, ∀ d w : ℕ → ℝ,
      (∀ m ≤ k, 0 ≤ ∑ i ∈ Finset.range m, d i) →
      (∀ i < k, 0 ≤ w i) →
      (∀ i j, i ≤ j → j < k → w j ≤ w i) →
      0 ≤ ∑ i ∈ Finset.range k, d i * w i := by
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ _
    simp
  | succ n ih =>
    intro d w hpref hw_nonneg hw_anti
    let w' : ℕ → ℝ := fun i => w i - w n
    have hsplit :
        ∑ i ∈ Finset.range (n + 1), d i * w i =
          (∑ i ∈ Finset.range n, d i * w' i) +
            w n * (∑ i ∈ Finset.range (n + 1), d i) := by
      have h1 : ∑ i ∈ Finset.range n, d i * w' i =
          (∑ i ∈ Finset.range n, d i * w i) - w n * (∑ i ∈ Finset.range n, d i) := by
        simp only [w', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    rw [hsplit]
    have hterm1 : 0 ≤ ∑ i ∈ Finset.range n, d i * w' i := by
      refine ih d w' (fun m hm => hpref m (by omega)) ?_ ?_
      · intro i hi
        dsimp [w']
        linarith [hw_anti i n (by omega) (by omega)]
      · intro i j hij hj
        dsimp [w']
        linarith [hw_anti i j hij (by omega)]
    have hterm2 : 0 ≤ w n * (∑ i ∈ Finset.range (n + 1), d i) :=
      mul_nonneg (hw_nonneg n (by omega)) (hpref (n + 1) (le_refl _))
    linarith

/-- 几何级数精确公式：`∑ i ∈ range k, 1 / 2^i = 2 - 2 / 2^k`。 -/
private lemma geom_two_inv_sum (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 / (2 ^ i : ℝ)) = 2 - 2 / (2 ^ k : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    field_simp
    ring

/-- 2 的幂次和：`∑ i ∈ range m, 2^i + 1 = 2^m`。 -/
private lemma sum_two_pow_add_one (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 : ℕ) ^ i + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Erdős Problem #350 (Ryavec 定理):
若正整数有限集 `A` 的所有子集和互不相同，则 `∑ n ∈ A, (1 / n : ℝ) < 2`。 -/
theorem erdos_350 (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) (hA : DistinctSubsetSums A) :
    ∑ n ∈ A, (1 / (n : ℝ)) < 2 := by
  let k : ℕ := A.card
  let e : Fin k ↪o ℕ := A.orderEmbOfFin rfl
  let a : ℕ → ℕ := fun i => if hi : i < k then e ⟨i, hi⟩ else 1
  have ha_mem : ∀ i (hi : i < k), a i ∈ A := fun i hi => by
    simp only [a, hi, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem A rfl ⟨i, hi⟩
  have ha_pos : ∀ i, 0 < a i := fun i => by
    by_cases hi : i < k
    · exact hpos (a i) (ha_mem i hi)
    · simp [a, hi]
  have ha_mono : ∀ i j, i ≤ j → j < k → a i ≤ a j := fun i j hij hjk => by
    have hik : i < k := lt_of_le_of_lt hij hjk
    simp only [a, hik, hjk, ↓reduceDIte]
    exact e.monotone (Fin.mk_le_mk.mpr hij)
  -- 将 `∑ n ∈ A, 1 / n` 转换为 `∑ i ∈ range k, 1 / a i`
  have hsum_eq : ∑ n ∈ A, (1 / (n : ℝ)) = ∑ i ∈ Finset.range k, (1 / (a i : ℝ)) := by
    symm
    refine Finset.sum_bij (fun i hi => a i)
      (fun i hi => ha_mem i (Finset.mem_range.mp hi))
      (fun i₁ hi₁ i₂ hi₂ heq => ?_)
      (fun n hn => ?_)
      (fun _ _ => rfl)
    · have h1 : i₁ < k := Finset.mem_range.mp hi₁
      have h2 : i₂ < k := Finset.mem_range.mp hi₂
      simp only [a, h1, h2, ↓reduceDIte] at heq
      have hfin := e.injective heq
      exact congrArg Fin.val hfin
    · have hmem : n ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hn
      obtain ⟨⟨i, hi⟩, rfl⟩ := hmem
      exact ⟨i, Finset.mem_range.mpr hi, by simp [a, hi]⟩
  rw [hsum_eq]
  -- 定义差值 `d i = a i - 2^i` 与递减权重 `w i = 1 / (a i)^2`
  let d : ℕ → ℝ := fun i => (a i : ℝ) - (2 ^ i : ℝ)
  let w : ℕ → ℝ := fun i => 1 / (a i : ℝ) ^ 2
  have hpref : ∀ m ≤ k, 0 ≤ ∑ i ∈ Finset.range m, d i := by
    intro m hm
    let B : Finset ℕ := (Finset.range m).image a
    have ha_inj_m : Set.InjOn a (Finset.range m : Set ℕ) := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁ < k := lt_of_lt_of_le (Finset.mem_range.mp hi₁) hm
      have h2 : i₂ < k := lt_of_lt_of_le (Finset.mem_range.mp hi₂) hm
      simp only [a, h1, h2, ↓reduceDIte] at heq
      exact congrArg Fin.val (e.injective heq)
    have hB_card : B.card = m := by
      rw [Finset.card_image_of_injOn ha_inj_m, Finset.card_range]
    have hB_sub : B ⊆ A := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact ha_mem i (lt_of_lt_of_le (Finset.mem_range.mp hi) hm)
    have hB_dss : DistinctSubsetSums B := by
      intro s₁ hs₁ s₂ hs₂ hsum
      exact hA (Finset.mem_powerset.mpr (Subset.trans (Finset.mem_powerset.mp hs₁) hB_sub))
        (Finset.mem_powerset.mpr (Subset.trans (Finset.mem_powerset.mp hs₂) hB_sub)) hsum
    have hB_sum : ∑ x ∈ B, x = ∑ i ∈ Finset.range m, a i :=
      Finset.sum_image ha_inj_m
    have hlb := subset_sum_lower_bound B hB_dss
    rw [hB_card, hB_sum] at hlb
    have hpow := sum_two_pow_add_one m
    have hnat : ∑ i ∈ Finset.range m, (2 : ℕ) ^ i ≤ ∑ i ∈ Finset.range m, a i := by omega
    have hreal : (∑ i ∈ Finset.range m, (2 ^ i : ℝ)) ≤ ∑ i ∈ Finset.range m, (a i : ℝ) := by
      have hcast : ((∑ i ∈ Finset.range m, (2 : ℕ) ^ i : ℕ) : ℝ) ≤
          ((∑ i ∈ Finset.range m, a i : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      push_cast at hcast
      exact hcast
    dsimp [d]
    rw [Finset.sum_sub_distrib]
    linarith
  have hw_nonneg : ∀ i < k, 0 ≤ w i := fun i _ => by dsimp [w]; positivity
  have hw_anti : ∀ i j, i ≤ j → j < k → w j ≤ w i := fun i j hij hjk => by
    dsimp [w]
    have hle : (a i : ℝ) ≤ (a j : ℝ) := Nat.cast_le.mpr (ha_mono i j hij hjk)
    have hai_pos : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (ha_pos i)
    have hsq_pos : (0 : ℝ) < (a i : ℝ) ^ 2 := by positivity
    have hsq_le : (a i : ℝ) ^ 2 ≤ (a j : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le hsq_pos hsq_le
  have habel : 0 ≤ ∑ i ∈ Finset.range k, d i * w i :=
    abel_sum_nonneg k d w hpref hw_nonneg hw_anti
  have hstep1 :
      ∑ i ∈ Finset.range k, (1 / (a i : ℝ)) ≤
        ∑ i ∈ Finset.range k, (1 / (2 ^ i : ℝ) - d i * w i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hai_pos : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (ha_pos i)
    have ht := tangent_ineq (a i : ℝ) hai_pos i
    dsimp [d, w]
    linarith [show ((a i : ℝ) - (2 ^ i : ℝ)) * (1 / (a i : ℝ) ^ 2) =
        ((a i : ℝ) - (2 ^ i : ℝ)) / (a i : ℝ) ^ 2 by ring]
  rw [Finset.sum_sub_distrib] at hstep1
  have hgeom := geom_two_inv_sum k
  have htail : (0 : ℝ) < 2 / (2 ^ k : ℝ) := by positivity
  linarith

end Erdos350

#print axioms Erdos350.erdos_350
