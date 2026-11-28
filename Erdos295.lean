module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.Fin.Basic
public import Erdos282
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #295 经典纯理论引理形式化证明

与 Google DeepMind `FormalConjectures/ErdosProblems/295.lean` 的声明逐字一致：
- **`exists_k`**：对任意自然数 `N`，存在 `k : ℕ` 与严格递增序列 `n : Fin k → ℕ`，
  满足 `∀ i, N ≤ n i` 且 `∑ i, (1 / n i : ℝ) = 1`。

本文件在**零 `sorry`、零 `native_decide`、零自定义公理**的前提下，纯理论证明该定理。

证明核心思想（调和级数倍增截断 + 斐波那契贪心收尾）：
1. 取 `N₀ = max N 2`。利用调和级数倍增下界：对任意 `a ≥ 1`，
   `∑ d ∈ [a, 2a), 1/d ≥ a * (1 / (2a)) = 1/2`。
   于是从 `N₀` 加到 `8 * N₀ - 1` 包含 3 个倍增区间，倒数和至少为 `3/2 > 1`。
2. 取使 `H(m) = ∑_{d=N₀}^{N₀+m-1} 1/d > 1` 首次成立的最小 `m₀`，令 `m = m₀ - 1`，
   则 `H(m) ≤ 1 < H(m) + 1 / (N₀ + m)`。
3. 令残差 `r = 1 - H(m)`：
   - 若 `r = 0`，直接取 `[N₀, N₀ + m)` 即可；
   - 若 `r > 0`，则 `0 < r < 1 / (N₀ + m)` 且 `r < 1`。直接调用 `Erdos282.exists_egyptian_gt`
     对 `r` 运行斐波那契贪心分解，得到有限集合 `S₂`，其中所有分母都严格大于 `N₀ + m`
     （从而与 `S₁ = [N₀, N₀ + m)` 彻底不交）且倒数和精确等于 `r`。
4. 合并 `S = S₁ ∪ S₂` 并通过 `Finset.orderEmbOfFin` 按升序排列，即得严格递增的 `n : Fin S.card → ℕ`，
   其倒数和在 `ℚ` 上精确等于 `1`，投射到 `ℝ` 上亦然。
-/

public section

namespace Erdos295

/-- 调和级数倍增块下界：对任意 `a ≥ 1`，`∑ d ∈ [a, 2a), (1 / d : ℚ) ≥ 1 / 2`。 -/
private lemma harmonic_double_ge_half (a : ℕ) (ha : 1 ≤ a) :
    (1 / 2 : ℚ) ≤ ∑ d ∈ Finset.Ico a (2 * a), (1 / (d : ℚ)) := by
  have hle : ∑ _d ∈ Finset.Ico a (2 * a), (1 / ((2 * a : ℕ) : ℚ)) ≤
      ∑ d ∈ Finset.Ico a (2 * a), (1 / (d : ℚ)) := by
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_mem := Finset.mem_Ico.mp hd
    have hd_pos : (0 : ℚ) < (d : ℚ) := by
      have : 0 < d := by omega
      exact_mod_cast this
    have hd_le : (d : ℚ) ≤ ((2 * a : ℕ) : ℚ) := by exact_mod_cast le_of_lt hd_mem.2
    exact one_div_le_one_div_of_le hd_pos hd_le
  have hconst : ∑ _d ∈ Finset.Ico a (2 * a), (1 / ((2 * a : ℕ) : ℚ)) = (1 / 2 : ℚ) := by
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsub : 2 * a - a = a := by omega
    rw [hsub]
    have ha_pos : (0 : ℚ) < (a : ℚ) := by positivity
    push_cast
    field_simp
  linarith

/-- 从 `N₀` 到 `8 * N₀` 的调和部分和严格大于 `1`。 -/
private lemma harmonic_eight_gt_one (N₀ : ℕ) (hN₀ : 1 ≤ N₀) :
    (1 : ℚ) < ∑ d ∈ Finset.Ico N₀ (8 * N₀), (1 / (d : ℚ)) := by
  have h1 := harmonic_double_ge_half N₀ hN₀
  have h2 := harmonic_double_ge_half (2 * N₀) (by omega)
  have h3 := harmonic_double_ge_half (4 * N₀) (by omega)
  have hsplit1 : Finset.Ico N₀ (4 * N₀) = Finset.Ico N₀ (2 * N₀) ∪ Finset.Ico (2 * N₀) (4 * N₀) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hsplit2 : Finset.Ico N₀ (8 * N₀) = Finset.Ico N₀ (4 * N₀) ∪ Finset.Ico (4 * N₀) (8 * N₀) :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
  have hdisj1 : Disjoint (Finset.Ico N₀ (2 * N₀)) (Finset.Ico (2 * N₀) (4 * N₀)) :=
    Finset.Ico_disjoint_Ico_consecutive N₀ (2 * N₀) (4 * N₀)
  have hdisj2 : Disjoint (Finset.Ico N₀ (4 * N₀)) (Finset.Ico (4 * N₀) (8 * N₀)) :=
    Finset.Ico_disjoint_Ico_consecutive N₀ (4 * N₀) (8 * N₀)
  have hsum :
      ∑ d ∈ Finset.Ico N₀ (8 * N₀), (1 / (d : ℚ)) =
        (∑ d ∈ Finset.Ico N₀ (2 * N₀), (1 / (d : ℚ))) +
        (∑ d ∈ Finset.Ico (2 * N₀) (4 * N₀), (1 / (d : ℚ))) +
        (∑ d ∈ Finset.Ico (4 * N₀) (8 * N₀), (1 / (d : ℚ))) := by
    rw [hsplit2, Finset.sum_union hdisj2, hsplit1, Finset.sum_union hdisj1]
  have h2' : (1 / 2 : ℚ) ≤ ∑ d ∈ Finset.Ico (2 * N₀) (4 * N₀), (1 / (d : ℚ)) := by
    have : 2 * (2 * N₀) = 4 * N₀ := by omega
    rwa [this] at h2
  have h3' : (1 / 2 : ℚ) ≤ ∑ d ∈ Finset.Ico (4 * N₀) (8 * N₀), (1 / (d : ℚ)) := by
    have : 2 * (4 * N₀) = 8 * N₀ := by omega
    rwa [this] at h3
  linarith

/-- Helper lemma (Erdős #295): for each `N`, there exist `k` and `N ≤ n 0 < ⋯ < n (k - 1)`
with `∑ i, (1 / n i : ℝ) = 1`. -/
lemma exists_k (N : ℕ) : ∃ (k : ℕ) (n : Fin k → ℕ),
    (∀ i, N ≤ n i) ∧ StrictMono n ∧ ∑ i, (1 / (n i : ℝ)) = 1 := by
  let N₀ : ℕ := max N 2
  have hN_le : N ≤ N₀ := le_max_left N 2
  have hN₀_ge2 : 2 ≤ N₀ := le_max_right N 2
  let H : ℕ → ℚ := fun m => ∑ d ∈ Finset.Ico N₀ (N₀ + m), (1 / (d : ℚ))
  have hex : ∃ m : ℕ, (1 : ℚ) < H m := by
    refine ⟨7 * N₀, ?_⟩
    have h8 : N₀ + 7 * N₀ = 8 * N₀ := by omega
    dsimp [H]
    rw [h8]
    exact harmonic_eight_gt_one N₀ (by omega)
  classical
  let m₀ : ℕ := Nat.find hex
  have hm₀_gt : (1 : ℚ) < H m₀ := Nat.find_spec hex
  have hm₀_ge2 : 2 ≤ m₀ := by
    by_contra hlt
    push Not at hlt
    have hm01 : m₀ = 0 ∨ m₀ = 1 := by omega
    rcases hm01 with h0 | h1
    · rw [h0] at hm₀_gt
      simp [H] at hm₀_gt
      linarith
    · rw [h1] at hm₀_gt
      have hH1 : H 1 = 1 / (N₀ : ℚ) := by
        dsimp [H]
        rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
      have hN₀_q : (2 : ℚ) ≤ (N₀ : ℚ) := by exact_mod_cast hN₀_ge2
      have hle : 1 / (N₀ : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hN₀_q
      linarith
  let m : ℕ := m₀ - 1
  have hm_ge1 : 1 ≤ m := by omega
  have hm_lt : m < m₀ := by omega
  have hHm_le : H m ≤ 1 := by
    by_contra hgt
    push Not at hgt
    exact Nat.find_min hex hm_lt hgt
  have hHm_succ : H m₀ = H m + 1 / ((N₀ + m : ℕ) : ℚ) := by
    have hms : N₀ + m₀ = (N₀ + m) + 1 := by omega
    dsimp [H]
    rw [hms, Finset.sum_Ico_succ_top (by omega)]
  have hS_exists : ∃ S : Finset ℕ, (∀ d ∈ S, N₀ ≤ d) ∧ ∑ d ∈ S, (1 / (d : ℚ)) = 1 := by
    let S₁ : Finset ℕ := Finset.Ico N₀ (N₀ + m)
    let r : ℚ := 1 - H m
    rcases eq_or_lt_of_le (sub_nonneg.mpr hHm_le) with hr0 | hr_pos
    · refine ⟨S₁, fun d hd => (Finset.mem_Ico.mp hd).1, ?_⟩
      change H m = 1
      linarith
    · have hHm_pos : 0 < H m := by
        have hmem : N₀ ∈ S₁ := Finset.mem_Ico.mpr ⟨le_refl _, by omega⟩
        have hpos : (0 : ℚ) < 1 / (N₀ : ℚ) := by positivity
        have hle : 1 / (N₀ : ℚ) ≤ ∑ d ∈ S₁, (1 / (d : ℚ)) :=
          Finset.single_le_sum (f := fun d : ℕ => (1 / (d : ℚ))) (fun d _ => by positivity) hmem
        exact lt_of_lt_of_le hpos hle
      have hr_lt1 : r < 1 := by dsimp [r]; linarith
      have hr_lt_inv : r < 1 / ((N₀ + m : ℕ) : ℚ) := by
        dsimp [r]
        linarith
      obtain ⟨S₂, hS₂_gt, hS₂_sum⟩ :=
        Erdos282.exists_egyptian_gt r.num.toNat r (N₀ + m) (by omega)
          hr_pos hr_lt1 hr_lt_inv (le_refl _)
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro d hd1 hd2
        have hlt1 : d < N₀ + m := (Finset.mem_Ico.mp hd1).2
        have hgt2 : N₀ + m < d := hS₂_gt d hd2
        omega
      refine ⟨S₁ ∪ S₂, ?_, ?_⟩
      · intro d hd
        rcases Finset.mem_union.mp hd with hd1 | hd2
        · exact (Finset.mem_Ico.mp hd1).1
        · have := hS₂_gt d hd2
          omega
      · rw [Finset.sum_union hdisj, hS₂_sum]
        change H m + (1 - H m) = 1
        ring
  obtain ⟨S, hS_ge, hS_sum⟩ := hS_exists
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  refine ⟨S.card, e, ?_, e.strictMono, ?_⟩
  · intro i
    exact le_trans hN_le (hS_ge (e i) (Finset.orderEmbOfFin_mem S rfl i))
  · have hsum_q : ∑ i : Fin S.card, (1 / (e i : ℚ)) = 1 := by
      have hbij : ∑ i : Fin S.card, (1 / (e i : ℚ)) = ∑ d ∈ S, (1 / (d : ℚ)) := by
        refine Finset.sum_bij (fun i _ => e i)
          (fun i _ => Finset.orderEmbOfFin_mem S rfl i)
          (fun i₁ _ i₂ _ h => e.injective h)
          (fun d hd => ?_)
          (fun _ _ => rfl)
        have hmem : d ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          exact hd
        obtain ⟨i, hi⟩ := hmem
        exact ⟨i, Finset.mem_univ i, hi⟩
      rw [hbij, hS_sum]
    have hcast := congrArg (Rat.castHom ℝ) hsum_q
    rw [map_sum, map_one] at hcast
    simpa [map_div₀, map_one, map_natCast] using hcast

end Erdos295

#print axioms Erdos295.exists_k
