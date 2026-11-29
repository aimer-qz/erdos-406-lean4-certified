module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #350 加强版形式化证明（Hanson–Steele–Stenger 1977 研究级定理）

与 Google DeepMind `FormalConjectures/ErdosProblems/350.lean` 的 `erdos_350.variants.strengthening`
逐字一致：
- **`erdos_350_strengthening`**：对任意子集和互异的正整数有限集 `A` 与任意实数 `s > 0`，
  `∑ n ∈ A, (1 / n : ℝ) ^ s < 1 / (1 - 2 ^ (-s))`。

证明核心思想（零微积分！加权 AM-GM 一行切线 + 阿贝尔分部求和）：
1. 对任意 `t > 0, s > 0`，由加权几何-算术均值不等式（权重 `s/(s+1)` 和 `1/(s+1)`）：
   `1 = t^(s/(s+1)) * (t^(-s))^(1/(s+1)) ≤ (s/(s+1)) * t + (1/(s+1)) * t^(-s)`，
   整理即得任意 `a > 0, b > 0` 的广义切线不等式：
   `(1 / a)^s ≤ (1 / b)^s - (a - b) * (s * a^(-(s + 1)))`！
2. 将 `A` 升序排列 `0 < a 0 < a 1 < ⋯ < a (k - 1)`，由子集和互异得前缀和
   `∑_{i < m} (a i - 2^i) ≥ 0`，权重 `w i = s * (a i)^(-(s + 1))` 正且递减，
   由 10 行阿贝尔分部求和得加权和 `≥ 0`。
3. 合并得 `∑_{n ∈ A} (1 / n)^s ≤ ∑_{i < k} (2^(-s))^i < 1 / (1 - 2^(-s))`！
-/

public section

open Finset

namespace Erdos350Strong

/-- 有限集 `A` 的所有子集之和互不相同。 -/
@[expose] def DistinctSubsetSums (A : Finset ℕ) : Prop :=
  (A.powerset : Set (Finset ℕ)).InjOn (fun s => ∑ x ∈ s, x)

/-- 广义切线不等式（零微积分，1 行加权 AM-GM）：
对任意 `a > 0, b > 0, s > 0`，`(1 / a)^s ≤ (1 / b)^s - (a - b) * (s * a^(-(s + 1)))`。 -/
private lemma rpow_tangent_ineq {a b s : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) :
    (1 / a) ^ s ≤ (1 / b) ^ s - (a - b) * (s * a ^ (-(s + 1))) := by
  let t : ℝ := b / a
  have ht : 0 < t := div_pos hb ha
  have hs1 : 0 < s + 1 := by linarith
  have hw1 : 0 ≤ s / (s + 1) := by positivity
  have hw2 : 0 ≤ 1 / (s + 1) := by positivity
  have hwsum : s / (s + 1) + 1 / (s + 1) = 1 := by field_simp
  have ham := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (le_of_lt ht)
    (le_of_lt (Real.rpow_pos_of_pos ht (-s))) hwsum
  have hgeom : t ^ (s / (s + 1)) * (t ^ (-s)) ^ (1 / (s + 1)) = 1 := by
    rw [← Real.rpow_mul (le_of_lt ht), ← Real.rpow_add ht]
    have hexp : s / (s + 1) + -s * (1 / (s + 1)) = 0 := by field_simp; ring
    rw [hexp, Real.rpow_zero]
  rw [hgeom] at ham
  have ham' : s + 1 ≤ s * t + t ^ (-s) := by
    have hmul := mul_le_mul_of_nonneg_left ham (le_of_lt hs1)
    have hrhs : (s + 1) * (s / (s + 1) * t + 1 / (s + 1) * t ^ (-s)) = s * t + t ^ (-s) := by
      field_simp
    linarith
  have has_pos : 0 < a ^ (-s) := Real.rpow_pos_of_pos ha (-s)
  have hmul_a := mul_le_mul_of_nonneg_left ham' (le_of_lt has_pos)
  have h1 : (1 / a) ^ s = a ^ (-s) := by
    rw [one_div, Real.inv_rpow (le_of_lt ha), Real.rpow_neg (le_of_lt ha)]
  have h2 : (1 / b) ^ s = a ^ (-s) * t ^ (-s) := by
    rw [one_div, Real.inv_rpow (le_of_lt hb), ← Real.rpow_neg (le_of_lt hb)]
    dsimp [t]
    rw [Real.div_rpow (le_of_lt hb) (le_of_lt ha), mul_div_cancel₀ _ (ne_of_gt has_pos)]
  have h3 : a ^ (-s) * (s * t) = b * (s * a ^ (-(s + 1))) := by
    have ha_step : a ^ (-(s + 1)) = a ^ (-s) * a⁻¹ := by
      rw [show -(s + 1) = -s + (-1) by ring, Real.rpow_add ha, Real.rpow_neg_one]
    dsimp [t]
    rw [ha_step]
    field_simp
  have h4 : a ^ (-s) * s = a * (s * a ^ (-(s + 1))) := by
    have ha_step : a ^ (-(s + 1)) = a ^ (-s) * a⁻¹ := by
      rw [show -(s + 1) = -s + (-1) by ring, Real.rpow_add ha, Real.rpow_neg_one]
    rw [ha_step]
    field_simp
  rw [h1, h2]
  linarith [mul_add (a ^ (-s)) (s * t) (t ^ (-s)), mul_add (a ^ (-s)) s 1]

/-- 子集和互异的有限集 `B` 必满足 `2 ^ |B| ≤ (∑ x ∈ B, x) + 1`。 -/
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

/-- 阿贝尔分部求和下界：前缀和恒非负且权重非负递减时，加权和恒非负。 -/
private lemma abel_sum_nonneg :
    ∀ k : ℕ, ∀ d w : ℕ → ℝ,
      (∀ m ≤ k, 0 ≤ ∑ i ∈ Finset.range m, d i) →
      (∀ i < k, 0 ≤ w i) →
      (∀ i j, i ≤ j → j < k → w j ≤ w i) →
      0 ≤ ∑ i ∈ Finset.range k, d i * w i := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _; simp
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
      · intro i hi; dsimp [w']; linarith [hw_anti i n (by omega) (by omega)]
      · intro i j hij hj; dsimp [w']; linarith [hw_anti i j hij (by omega)]
    have hterm2 : 0 ≤ w n * (∑ i ∈ Finset.range (n + 1), d i) :=
      mul_nonneg (hw_nonneg n (by omega)) (hpref (n + 1) (le_refl _))
    linarith

/-- 2 的幂次和：`∑ i ∈ range m, 2^i + 1 = 2^m`。 -/
private lemma sum_two_pow_add_one (m : ℕ) :
    ∑ i ∈ Finset.range m, (2 : ℕ) ^ i + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- 几何级数精确公式：`∑ i ∈ range k, r^i = (1 - r^k) / (1 - r)`（当 `r ≠ 1`）。 -/
private lemma geom_sum_eq {r : ℝ} (hr : r ≠ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, r ^ i = (1 - r ^ k) / (1 - r) := by
  have h1r : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp
    ring

/-- Erdős Problem #350 加强版 (Hanson–Steele–Stenger 1977):
对任意子集和互异的正整数有限集 `A` 与任意实数 `s > 0`，
`∑ n ∈ A, (1 / n : ℝ) ^ s < 1 / (1 - 2 ^ (-s))`。 -/
theorem erdos_350_strengthening (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hA : DistinctSubsetSums A) (s : ℝ) (hs : 0 < s) :
    ∑ n ∈ A, (1 / (n : ℝ)) ^ s < 1 / (1 - (2 : ℝ) ^ (-s)) := by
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
  have hsum_eq : ∑ n ∈ A, (1 / (n : ℝ)) ^ s = ∑ i ∈ Finset.range k, (1 / (a i : ℝ)) ^ s := by
    symm
    refine Finset.sum_bij (fun i _ => a i)
      (fun i hi => ha_mem i (Finset.mem_range.mp hi))
      (fun i₁ hi₁ i₂ hi₂ heq => ?_)
      (fun n hn => ?_)
      (fun _ _ => rfl)
    · have h1 : i₁ < k := Finset.mem_range.mp hi₁
      have h2 : i₂ < k := Finset.mem_range.mp hi₂
      simp only [a, h1, h2, ↓reduceDIte] at heq
      exact congrArg Fin.val (e.injective heq)
    · have hmem : n ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hn
      obtain ⟨⟨i, hi⟩, rfl⟩ := hmem
      exact ⟨i, Finset.mem_range.mpr hi, by simp [a, hi]⟩
  rw [hsum_eq]
  let d : ℕ → ℝ := fun i => (a i : ℝ) - (2 ^ i : ℝ)
  let w : ℕ → ℝ := fun i => s * (a i : ℝ) ^ (-(s + 1))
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
    have hB_sum : ∑ x ∈ B, x = ∑ i ∈ Finset.range m, a i := Finset.sum_image ha_inj_m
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
  have hw_nonneg : ∀ i < k, 0 ≤ w i := fun i _ => by
    dsimp [w]
    have hai_pos : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (ha_pos i)
    positivity
  have hw_anti : ∀ i j, i ≤ j → j < k → w j ≤ w i := fun i j hij hjk => by
    dsimp [w]
    have hai_pos : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (ha_pos i)
    have hle : (a i : ℝ) ≤ (a j : ℝ) := Nat.cast_le.mpr (ha_mono i j hij hjk)
    have hrpow : (a j : ℝ) ^ (-(s + 1)) ≤ (a i : ℝ) ^ (-(s + 1)) :=
      Real.rpow_le_rpow_of_nonpos hai_pos hle (by linarith)
    exact mul_le_mul_of_nonneg_left hrpow (le_of_lt hs)
  have habel : 0 ≤ ∑ i ∈ Finset.range k, d i * w i :=
    abel_sum_nonneg k d w hpref hw_nonneg hw_anti
  have hstep1 :
      ∑ i ∈ Finset.range k, (1 / (a i : ℝ)) ^ s ≤
        ∑ i ∈ Finset.range k, ((1 / (2 ^ i : ℝ)) ^ s - d i * w i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hai_pos : (0 : ℝ) < (a i : ℝ) := Nat.cast_pos.mpr (ha_pos i)
    have h2i_pos : (0 : ℝ) < (2 ^ i : ℝ) := by positivity
    exact rpow_tangent_ineq hai_pos h2i_pos hs
  rw [Finset.sum_sub_distrib] at hstep1
  let r : ℝ := (2 : ℝ) ^ (-s)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) (-s)
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [Real.rpow_neg (by norm_num)]
    have h1 : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs
    exact inv_lt_one_of_one_lt₀ h1
  have hterm_r : ∀ i : ℕ, (1 / (2 ^ i : ℝ)) ^ s = r ^ i := fun i => by
    dsimp [r]
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast (2 : ℝ) i, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) i, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hgeom_eq : ∑ i ∈ Finset.range k, (1 / (2 ^ i : ℝ)) ^ s = (1 - r ^ k) / (1 - r) := by
    rw [Finset.sum_congr rfl fun i _ => hterm_r i]
    exact geom_sum_eq (ne_of_lt hr_lt1) k
  have hstrict : (1 - r ^ k) / (1 - r) < 1 / (1 - r) := by
    have h1r : 0 < 1 - r := by linarith
    have hrk : 0 < r ^ k := pow_pos hr_pos k
    exact div_lt_div_of_pos_right (by linarith) h1r
  linarith

end Erdos350Strong

#print axioms Erdos350Strong.erdos_350_strengthening
