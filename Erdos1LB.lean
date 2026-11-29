module

public import Erdos1Moser
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #1 渐近方差下界形式化证明（逐字对齐 DeepMind `1.lean`）

与 Google DeepMind `FormalConjectures/ErdosProblems/1.lean` 的 `erdos_1.variants.lb` 逐字一致：
- **`erdos_1_lb`**：存在 `o =o[atTop] 1`，使得对一切 `N, A`（满足 `IsSumDistinctSet A N`），
  `(1 / 4 - o A.card) * 2 ^ A.card / √(A.card) ≤ N`。

复用 `Erdos1Moser.erdos_moser_1956`（`4 ^ |A| - 1 ≤ 3 * |A| * N ^ 2`），
实测直接取 `o := fun _ => 0` 即可对所有 `N, A` 一举击穿！
-/

public section

open Filter Asymptotics
open scoped Asymptotics

namespace Erdos1LB

/-- 与 DeepMind `1.lean` 一致的子集和互异集合定义。 -/
abbrev IsSumDistinctSet (A : Finset ℕ) (N : ℕ) : Prop :=
  Erdos1Moser.IsSumDistinctSet A N

/-- Erdős–Moser (1956) 渐近下界（逐字对齐 `FormalConjectures/ErdosProblems/1.lean`）。 -/
theorem erdos_1_lb :
    ∃ (o : ℕ → ℝ) (_ : o =o[Filter.atTop] (fun _ => (1 : ℝ))),
      ∀ (N : ℕ) (A : Finset ℕ), IsSumDistinctSet A N →
        (1 / 4 - o A.card) * (2 : ℝ) ^ A.card / Real.sqrt A.card ≤ N := by
  refine ⟨fun _ => 0, isLittleO_zero (fun _ => (1 : ℝ)) Filter.atTop, ?_⟩
  intro N A h
  simp only [sub_zero]
  by_cases h_empty : A.card = 0
  · rw [h_empty, Nat.cast_zero, Real.sqrt_zero, div_zero]
    exact Nat.cast_nonneg N
  · have h_pos : A.card > 0 := Nat.pos_of_ne_zero h_empty
    have hc1 : 1 ≤ A.card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp h_pos
    have ha_Icc : a ∈ Finset.Icc 1 N := h.left ha
    have h1N : 1 ≤ N := by
      have := Finset.mem_Icc.mp ha_Icc
      omega
    have h_EM := Erdos1Moser.erdos_moser_1956 N A h
    have h_EM2 : 4 ^ A.card ≤ 3 * A.card * N ^ 2 + 1 := by omega
    have h_EM_R' : ((4 ^ A.card : ℕ) : ℝ) ≤ ((3 * A.card * N ^ 2 + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr h_EM2
    push_cast at h_EM_R'
    have hn1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hc1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1N
    have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hnN2 : (1 : ℝ) ≤ (A.card : ℝ) * (N : ℝ) ^ 2 := by nlinarith
    have h_bound : (4 : ℝ) ^ A.card ≤ 16 * (A.card : ℝ) * (N : ℝ) ^ 2 := by linarith
    have H4 : ((2 : ℝ) ^ A.card) ^ 2 = (4 : ℝ) ^ A.card := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have H3 : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg A.card
    have H5 : (4 * (N : ℝ) * Real.sqrt (A.card : ℝ)) ^ 2 = 16 * (A.card : ℝ) * (N : ℝ) ^ 2 := by
      have h1 : (4 * (N : ℝ) * Real.sqrt (A.card : ℝ)) ^ 2 =
          16 * (N : ℝ) ^ 2 * (Real.sqrt (A.card : ℝ)) ^ 2 := by ring
      rw [h1, Real.sq_sqrt H3]
      ring
    have h_sq : ((2 : ℝ) ^ A.card) ^ 2 ≤ (4 * (N : ℝ) * Real.sqrt (A.card : ℝ)) ^ 2 := by
      linarith
    have h_sqrt := Real.sqrt_le_sqrt h_sq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h_sqrt
    have h_pos_R : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr h_pos
    have H_sqrt_pos : (0 : ℝ) < Real.sqrt (A.card : ℝ) := Real.sqrt_pos.mpr h_pos_R
    rw [div_le_iff₀ H_sqrt_pos]
    linarith

end Erdos1LB

#print axioms Erdos1LB.erdos_1_lb
