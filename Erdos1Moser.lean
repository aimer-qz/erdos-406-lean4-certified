module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #1 核心研究级定理形式化证明（Erdős–Moser 1956 方差法下界）

与 Google DeepMind `FormalConjectures/ErdosProblems/1.lean` 的声明一致：
- `IsSumDistinctSet A N`：`A ⊆ {1, ..., N}` 且 `A` 的所有子集之和互不相同。
- **`erdos_moser_1956`**：`4 ^ A.card - 1 ≤ 3 * A.card * N ^ 2`
  （直接推出渐近下界 `N ≥ (1 / √3) * 2^n / √n`，强于 Erdős–Moser 的 `(1 / 4) * 2^n / √n`）。

证明核心思想（100% 纯初等整数代数方差夹逼，零概率论/测度论依赖）：
1. **中心化方差恒等式**（对 `A` 归纳）：
   `∑ S ∈ A.powerset, (2 * ∑_{a ∈ S} a - ∑_{a ∈ A} a)^2 = 2^|A| * ∑_{a ∈ A} a^2 ≤ 2^n * n * N^2`。
2. **离散秩映射下界**（`k` 个互异整数最紧密排列的方差）：
   将 `T = A.powerset.image (∑)` 按秩映射 `rank : T → range (2^n)` 对齐，任意两元差不小于秩差，
   故 `∑_{x, y ∈ T} (x - y)^2 ≥ ∑_{i, j < k} (i - j)^2 = k^2 * (k^2 - 1) / 6`。
3. **方差展开恒等式**连接两头：
   `k * ∑_{x ∈ T} (2*x - c)^2 ≥ 2 * ∑_{x, y ∈ T} (x - y)^2 ≥ k^2 * (k^2 - 1) / 3`，
   代入 `k = 2^n` 消去 `2^n` 立刻得 **`4^n - 1 ≤ 3 * n * N^2`**！
-/

public section

open Finset

namespace Erdos1Moser

/-- A finite set `A ⊆ {1, ..., N}` whose subset sums are all distinct. -/
@[expose] def IsSumDistinctSet (A : Finset ℕ) (N : ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ (A.powerset : Set (Finset ℕ)).InjOn (fun S => ∑ a ∈ S, a)

/-! ## 第一部分：初等代数双重求和恒等式 -/

private def S_val (k : ℕ) : ℤ := ∑ i ∈ range k, ∑ j ∈ range k, ((i : ℤ) - (j : ℤ)) ^ 2
private def sum_sq (k : ℕ) : ℤ := ∑ i ∈ range k, (i : ℤ) ^ 2
private def sum_id (k : ℕ) : ℤ := ∑ i ∈ range k, (i : ℤ)

private lemma sum_id_eq (k : ℕ) : 2 * sum_id k = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => simp [sum_id]
  | succ k ih =>
    unfold sum_id at *
    rw [sum_range_succ]
    push_cast
    linarith

private lemma sum_sq_eq (k : ℕ) : 6 * sum_sq k = (k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1) := by
  induction k with
  | zero => simp [sum_sq]
  | succ k ih =>
    unfold sum_sq at *
    rw [sum_range_succ]
    push_cast
    calc 6 * (∑ i ∈ range k, (i : ℤ) ^ 2 + (k : ℤ) ^ 2)
        = 6 * ∑ i ∈ range k, (i : ℤ) ^ 2 + 6 * (k : ℤ) ^ 2 := by ring
      _ = (k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1) + 6 * (k : ℤ) ^ 2 := by rw [ih]
      _ = ((k : ℤ) + 1) * (((k : ℤ) + 1) - 1) * (2 * ((k : ℤ) + 1) - 1) := by ring

private lemma S_eq (k : ℕ) : S_val k = 2 * (k : ℤ) * sum_sq k - 2 * (sum_id k) ^ 2 := by
  unfold S_val sum_sq sum_id
  have h1 : ∑ i ∈ range k, ∑ j ∈ range k, ((i : ℤ) - (j : ℤ)) ^ 2 =
      ∑ i ∈ range k, ∑ j ∈ range k, ((i : ℤ) ^ 2 - 2 * (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h1]
  have hp1 : ∑ i ∈ range k, ∑ _j ∈ range k, (i : ℤ) ^ 2 = (k : ℤ) * ∑ i ∈ range k, (i : ℤ) ^ 2 := by
    simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  have hp2 : ∑ _i ∈ range k, ∑ j ∈ range k, (j : ℤ) ^ 2 = (k : ℤ) * ∑ j ∈ range k, (j : ℤ) ^ 2 := by
    simp only [sum_const, card_range, nsmul_eq_mul]
  have hp3 : ∑ i ∈ range k, ∑ j ∈ range k, (2 * (i : ℤ) * (j : ℤ)) =
      2 * (∑ i ∈ range k, (i : ℤ)) ^ 2 := by
    calc ∑ i ∈ range k, ∑ j ∈ range k, (2 * (i : ℤ) * (j : ℤ))
        = ∑ i ∈ range k, ((2 * (i : ℤ)) * ∑ j ∈ range k, (j : ℤ)) := by
          refine sum_congr rfl fun i _ => by rw [mul_sum]
      _ = (∑ i ∈ range k, (2 * (i : ℤ))) * (∑ j ∈ range k, (j : ℤ)) := by rw [sum_mul]
      _ = (2 * ∑ i ∈ range k, (i : ℤ)) * (∑ j ∈ range k, (j : ℤ)) := by rw [← mul_sum]
      _ = 2 * (∑ i ∈ range k, (i : ℤ)) ^ 2 := by ring
  have h_split :
      ∑ i ∈ range k, ∑ j ∈ range k, ((i : ℤ) ^ 2 - 2 * (i : ℤ) * (j : ℤ) + (j : ℤ) ^ 2) =
        (∑ i ∈ range k, ∑ _j ∈ range k, (i : ℤ) ^ 2) -
        (∑ i ∈ range k, ∑ j ∈ range k, (2 * (i : ℤ) * (j : ℤ))) +
        (∑ _i ∈ range k, ∑ j ∈ range k, (j : ℤ) ^ 2) := by
    simp only [sum_add_distrib, sum_sub_distrib]
  rw [h_split, hp1, hp2, hp3]
  ring

private lemma S_val_eq (k : ℕ) : 6 * S_val k = (k : ℤ) ^ 2 * ((k : ℤ) ^ 2 - 1) := by
  have hs := S_eq k
  have hid := sum_id_eq k
  have hsq := sum_sq_eq k
  calc 6 * S_val k = 6 * (2 * (k : ℤ) * sum_sq k - 2 * (sum_id k) ^ 2) := by rw [hs]
    _ = 2 * (k : ℤ) * (6 * sum_sq k) - 3 * (2 * sum_id k) ^ 2 := by ring
    _ = 2 * (k : ℤ) * ((k : ℤ) * ((k : ℤ) - 1) * (2 * (k : ℤ) - 1)) -
          3 * ((k : ℤ) * ((k : ℤ) - 1)) ^ 2 := by rw [hsq, hid]
    _ = (k : ℤ) ^ 2 * ((k : ℤ) ^ 2 - 1) := by ring

/-! ## 第二部分：升序嵌入与离散方差下界 -/

/-- `k` 个互异整数两两之差的平方和至少为 `S_val k = k^2 * (k^2 - 1) / 6`。 -/
private lemma pair_diff_sq_ge_S_val (T : Finset ℤ) :
    S_val T.card ≤ ∑ x ∈ T, ∑ y ∈ T, (x - y) ^ 2 := by
  let k := T.card
  let e : Fin k ↪o ℤ := T.orderEmbOfFin rfl
  -- 升序整数嵌入满足相邻跳跃至少为 1：对 `i ≤ j`，`(j - i : ℤ) ≤ e j - e i`
  have hgap : ∀ (i j : Fin k), i ≤ j → ((j.1 : ℤ) - (i.1 : ℤ)) ≤ e j - e i := by
    intro i j hij
    rcases i with ⟨a, ha⟩
    rcases j with ⟨b, hb⟩
    change a ≤ b at hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have hprev := ih (by omega) (by omega)
      have hstep : e ⟨a + d, by omega⟩ < e ⟨a + (d + 1), hb⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (by omega))
      push_cast at hprev ⊢
      omega
  have hsq_le : ∀ (i j : Fin k), ((i.1 : ℤ) - (j.1 : ℤ)) ^ 2 ≤ (e i - e j) ^ 2 := by
    intro i j
    rcases le_total i j with hij | hji
    · have hg := hgap i j hij
      have hnn : (0 : ℤ) ≤ (j.1 : ℤ) - (i.1 : ℤ) := by
        have : i.1 ≤ j.1 := hij; omega
      have h1 : ((j.1 : ℤ) - (i.1 : ℤ)) ^ 2 ≤ (e j - e i) ^ 2 := by nlinarith
      have hs1 : ((i.1 : ℤ) - (j.1 : ℤ)) ^ 2 = ((j.1 : ℤ) - (i.1 : ℤ)) ^ 2 := by ring
      have hs2 : (e i - e j) ^ 2 = (e j - e i) ^ 2 := by ring
      rw [hs1, hs2]; exact h1
    · have hg := hgap j i hji
      have hnn : (0 : ℤ) ≤ (i.1 : ℤ) - (j.1 : ℤ) := by
        have : j.1 ≤ i.1 := hji; omega
      nlinarith
  have hsum_T : ∑ x ∈ T, ∑ y ∈ T, (x - y) ^ 2 = ∑ i : Fin k, ∑ j : Fin k, (e i - e j) ^ 2 := by
    symm
    refine Finset.sum_bij (fun i _ => e i)
      (fun i _ => Finset.orderEmbOfFin_mem T rfl i)
      (fun _ _ _ _ h => e.injective h)
      (fun x hx => ?_)
      (fun i _ => ?_)
    · have hmem : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, Finset.mem_univ i, hi⟩
    · refine Finset.sum_bij (fun j _ => e j)
        (fun j _ => Finset.orderEmbOfFin_mem T rfl j)
        (fun _ _ _ _ h => e.injective h)
        (fun y hy => ?_)
        (fun _ _ => rfl)
      have hmem : y ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hy
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, Finset.mem_univ j, hj⟩
  have hsum_S : S_val k = ∑ i : Fin k, ∑ j : Fin k, ((i.1 : ℤ) - (j.1 : ℤ)) ^ 2 := by
    unfold S_val
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hsum_T, hsum_S]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hsq_le i j

/-! ## 第三部分：方差展开恒等式与子集和中心化方差 -/

private lemma variance_identity (T : Finset ℤ) (c : ℤ) :
    (T.card : ℤ) * ∑ x ∈ T, (2 * x - c) ^ 2 =
      2 * ∑ x ∈ T, ∑ y ∈ T, (x - y) ^ 2 + (2 * ∑ x ∈ T, x - (T.card : ℤ) * c) ^ 2 := by
  let k : ℤ := T.card
  have hc1 : k * ∑ x ∈ T, (2 * x - c) ^ 2 =
      4 * k * ∑ x ∈ T, x ^ 2 - 4 * k * c * ∑ x ∈ T, x + k ^ 2 * c ^ 2 := by
    have hexp : ∑ x ∈ T, (2 * x - c) ^ 2 =
        4 * ∑ x ∈ T, x ^ 2 - 4 * c * ∑ x ∈ T, x + k * c ^ 2 := by
      calc ∑ x ∈ T, (2 * x - c) ^ 2
          = ∑ x ∈ T, (4 * x ^ 2 - 4 * c * x + c ^ 2) :=
            sum_congr rfl fun x _ => by ring
        _ = (∑ x ∈ T, 4 * x ^ 2) - (∑ x ∈ T, 4 * c * x) + ∑ _x ∈ T, c ^ 2 := by
            simp only [sum_add_distrib, sum_sub_distrib]
        _ = 4 * ∑ x ∈ T, x ^ 2 - 4 * c * ∑ x ∈ T, x + k * c ^ 2 := by
            have hm1 : ∑ x ∈ T, 4 * x ^ 2 = 4 * ∑ x ∈ T, x ^ 2 := (mul_sum T _ 4).symm
            have hm2 : ∑ x ∈ T, 4 * c * x = (4 * c) * ∑ x ∈ T, x := by rw [mul_sum]
            rw [hm1, hm2, sum_const, nsmul_eq_mul]
    rw [hexp]; ring
  have hc2 : 2 * ∑ x ∈ T, ∑ y ∈ T, (x - y) ^ 2 =
      4 * k * ∑ x ∈ T, x ^ 2 - 4 * (∑ x ∈ T, x) ^ 2 := by
    have hinner : ∀ x : ℤ, ∑ y ∈ T, (x - y) ^ 2 =
        k * x ^ 2 - 2 * x * ∑ y ∈ T, y + ∑ y ∈ T, y ^ 2 := fun x => by
      calc ∑ y ∈ T, (x - y) ^ 2
          = ∑ y ∈ T, (x ^ 2 - 2 * x * y + y ^ 2) := sum_congr rfl fun y _ => by ring
        _ = (∑ _y ∈ T, x ^ 2) - (∑ y ∈ T, 2 * x * y) + ∑ y ∈ T, y ^ 2 := by
            simp only [sum_add_distrib, sum_sub_distrib]
        _ = k * x ^ 2 - 2 * x * ∑ y ∈ T, y + ∑ y ∈ T, y ^ 2 := by
            have hm : ∑ y ∈ T, 2 * x * y = (2 * x) * ∑ y ∈ T, y := by rw [mul_sum]
            rw [hm, sum_const, nsmul_eq_mul]
    have houter : ∑ x ∈ T, ∑ y ∈ T, (x - y) ^ 2 =
        k * ∑ x ∈ T, x ^ 2 - 2 * (∑ x ∈ T, x) * (∑ y ∈ T, y) + k * ∑ y ∈ T, y ^ 2 := by
      calc ∑ x ∈ T, ∑ y ∈ T, (x - y) ^ 2
          = ∑ x ∈ T, (k * x ^ 2 - 2 * x * ∑ y ∈ T, y + ∑ y ∈ T, y ^ 2) :=
            sum_congr rfl fun x _ => hinner x
        _ = (∑ x ∈ T, k * x ^ 2) - (∑ x ∈ T, 2 * x * ∑ y ∈ T, y) +
            ∑ _x ∈ T, ∑ y ∈ T, y ^ 2 := by
            simp only [sum_add_distrib, sum_sub_distrib]
        _ = k * ∑ x ∈ T, x ^ 2 - 2 * (∑ x ∈ T, x) * (∑ y ∈ T, y) + k * ∑ y ∈ T, y ^ 2 := by
            have hmid : ∑ x ∈ T, 2 * x * ∑ y ∈ T, y = 2 * (∑ x ∈ T, x) * ∑ y ∈ T, y := by
              rw [← sum_mul, ← mul_sum]
            rw [← mul_sum, hmid, sum_const, nsmul_eq_mul]
    rw [houter]; ring
  change k * ∑ x ∈ T, (2 * x - c) ^ 2 =
    2 * ∑ x ∈ T, ∑ y ∈ T, (x - y) ^ 2 + (2 * ∑ x ∈ T, x - k * c) ^ 2
  rw [hc1, hc2]
  ring

/-- 子集和中心化方差恒等式：
`∑ S ∈ A.powerset, (2 * ∑_{a ∈ S} a - ∑_{a ∈ A} a)^2 = 2^|A| * ∑_{a ∈ A} a^2`。 -/
private lemma powerset_variance (A : Finset ℕ) :
    ∑ S ∈ A.powerset, (2 * ∑ a ∈ S, (a : ℤ) - ∑ a ∈ A, (a : ℤ)) ^ 2 =
      (2 : ℤ) ^ A.card * ∑ a ∈ A, (a : ℤ) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert x A' hx ih =>
    have hpow : (insert x A').powerset = A'.powerset ∪ A'.powerset.image (insert x) :=
      Finset.powerset_insert A' x
    have hdisj : Disjoint A'.powerset (A'.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro S h1 h2
      rcases Finset.mem_image.mp h2 with ⟨S', _, rfl⟩
      exact hx (Finset.mem_powerset.mp h1 (Finset.mem_insert_self x S'))
    have hinj : Set.InjOn (insert x) (A'.powerset : Set (Finset ℕ)) := by
      intro S₁ h₁ S₂ h₂ heq
      have hx₁ : x ∉ S₁ := fun h => hx (Finset.mem_powerset.mp h₁ h)
      have hx₂ : x ∉ S₂ := fun h => hx (Finset.mem_powerset.mp h₂ h)
      have := congrArg (fun S => S.erase x) heq
      simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using this
    rw [hpow, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.sum_insert hx, Finset.card_insert_of_notMem hx, pow_succ,
      Finset.sum_insert hx]
    have hsum_pair :
        (∑ S ∈ A'.powerset, (2 * ∑ a ∈ S, (a : ℤ) - ((x : ℤ) + ∑ a ∈ A', (a : ℤ))) ^ 2) +
        (∑ S ∈ A'.powerset,
          (2 * ∑ a ∈ insert x S, (a : ℤ) - ((x : ℤ) + ∑ a ∈ A', (a : ℤ))) ^ 2) =
        2 * (∑ S ∈ A'.powerset, (2 * ∑ a ∈ S, (a : ℤ) - ∑ a ∈ A', (a : ℤ)) ^ 2) +
        2 * (2 : ℤ) ^ A'.card * (x : ℤ) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ S ∈ A'.powerset,
          (2 * ∑ a ∈ S, (a : ℤ) - ((x : ℤ) + ∑ a ∈ A', (a : ℤ))) ^ 2 +
          (2 * ∑ a ∈ insert x S, (a : ℤ) - ((x : ℤ) + ∑ a ∈ A', (a : ℤ))) ^ 2 =
          2 * (2 * ∑ a ∈ S, (a : ℤ) - ∑ a ∈ A', (a : ℤ)) ^ 2 + 2 * (x : ℤ) ^ 2 := by
        intro S hS
        have hxS : x ∉ S := fun h => hx (Finset.mem_powerset.mp hS h)
        rw [Finset.sum_insert hxS]
        ring
      calc ∑ S ∈ A'.powerset,
            ((2 * ∑ a ∈ S, (a : ℤ) - ((x : ℤ) + ∑ a ∈ A', (a : ℤ))) ^ 2 +
             (2 * ∑ a ∈ insert x S, (a : ℤ) - ((x : ℤ) + ∑ a ∈ A', (a : ℤ))) ^ 2)
          = ∑ S ∈ A'.powerset,
              (2 * (2 * ∑ a ∈ S, (a : ℤ) - ∑ a ∈ A', (a : ℤ)) ^ 2 + 2 * (x : ℤ) ^ 2) :=
            Finset.sum_congr rfl hterm
        _ = (∑ S ∈ A'.powerset, 2 * (2 * ∑ a ∈ S, (a : ℤ) - ∑ a ∈ A', (a : ℤ)) ^ 2) +
            ∑ _S ∈ A'.powerset, 2 * (x : ℤ) ^ 2 := Finset.sum_add_distrib
        _ = 2 * (∑ S ∈ A'.powerset, (2 * ∑ a ∈ S, (a : ℤ) - ∑ a ∈ A', (a : ℤ)) ^ 2) +
            2 * (2 : ℤ) ^ A'.card * (x : ℤ) ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
            push_cast
            ring
    rw [hsum_pair, ih]
    ring

/-! ## 第四部分：Erdős–Moser (1956) 主定理 -/

/-- Erdős Problem #1 (Erdős–Moser 1956 方差法精确下界):
若 `A ⊆ {1, ..., N}` 的所有子集和互不相同，则 `4 ^ |A| - 1 ≤ 3 * |A| * N ^ 2`。 -/
theorem erdos_moser_1956 (N : ℕ) (A : Finset ℕ) (h : IsSumDistinctSet A N) :
    4 ^ A.card - 1 ≤ 3 * A.card * N ^ 2 := by
  rcases h with ⟨hsub, hinj_nat⟩
  let g : Finset ℕ → ℤ := fun S => ∑ a ∈ S, (a : ℤ)
  have hinj_z : (A.powerset : Set (Finset ℕ)).InjOn g := by
    intro S₁ h₁ S₂ h₂ heq
    have hnat : ∑ a ∈ S₁, a = ∑ a ∈ S₂, a := by
      have : ((∑ a ∈ S₁, a : ℕ) : ℤ) = ((∑ a ∈ S₂, a : ℕ) : ℤ) := by
        simpa [g] using heq
      exact_mod_cast this
    exact hinj_nat h₁ h₂ hnat
  let T : Finset ℤ := A.powerset.image g
  have hT_card : T.card = 2 ^ A.card := by
    rw [Finset.card_image_of_injOn hinj_z, Finset.card_powerset]
  let c : ℤ := ∑ a ∈ A, (a : ℤ)
  have hT_var : ∑ x ∈ T, (2 * x - c) ^ 2 = (2 : ℤ) ^ A.card * ∑ a ∈ A, (a : ℤ) ^ 2 := by
    rw [Finset.sum_image hinj_z]
    exact powerset_variance A
  have hsum_sq_le : ∑ a ∈ A, (a : ℤ) ^ 2 ≤ (A.card : ℤ) * (N : ℤ) ^ 2 := by
    calc ∑ a ∈ A, (a : ℤ) ^ 2
        ≤ ∑ _a ∈ A, (N : ℤ) ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have haN : a ≤ N := (Finset.mem_Icc.mp (hsub ha)).2
          have ha_z : (a : ℤ) ≤ (N : ℤ) := Nat.cast_le.mpr haN
          have ha_nn : (0 : ℤ) ≤ (a : ℤ) := Nat.cast_nonneg a
          nlinarith
      _ = (A.card : ℤ) * (N : ℤ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  -- 合并上下界：
  -- `k^2 * (k^2 - 1) = 6 * S_val k ≤ 6 * ∑_{x,y ∈ T} (x - y)^2 ≤ 3 * k * ∑_{x ∈ T} (2x - c)^2`
  have h1 := S_val_eq T.card
  have h2 := pair_diff_sq_ge_S_val T
  have h3 := variance_identity T c
  have hsq_nn : 0 ≤ (2 * ∑ x ∈ T, x - (T.card : ℤ) * c) ^ 2 := sq_nonneg _
  have hchain : (T.card : ℤ) ^ 2 * ((T.card : ℤ) ^ 2 - 1) ≤
      3 * (T.card : ℤ) * ∑ x ∈ T, (2 * x - c) ^ 2 := by
    linarith
  rw [hT_var, hT_card] at hchain
  have hk_pos : (0 : ℤ) < (2 : ℤ) ^ A.card := by positivity
  have hupper : 3 * ((2 ^ A.card : ℕ) : ℤ) * ((2 : ℤ) ^ A.card * ∑ a ∈ A, (a : ℤ) ^ 2) ≤
      3 * ((2 : ℤ) ^ A.card) ^ 2 * ((A.card : ℤ) * (N : ℤ) ^ 2) := by
    push_cast
    have hnn : (0 : ℤ) ≤ 3 * ((2 : ℤ) ^ A.card) ^ 2 := by positivity
    nlinarith
  have hfinal_z :
      ((2 : ℤ) ^ A.card) ^ 2 * (((2 : ℤ) ^ A.card) ^ 2 - 1) ≤
        ((2 : ℤ) ^ A.card) ^ 2 * (3 * (A.card : ℤ) * (N : ℤ) ^ 2) := by
    push_cast at hchain hupper
    linarith
  have hk2_pos : (0 : ℤ) < ((2 : ℤ) ^ A.card) ^ 2 := by positivity
  have hcancel : ((2 : ℤ) ^ A.card) ^ 2 - 1 ≤ 3 * (A.card : ℤ) * (N : ℤ) ^ 2 :=
    le_of_mul_le_mul_left hfinal_z hk2_pos
  have h4 : ((2 : ℤ) ^ A.card) ^ 2 = (4 : ℤ) ^ A.card := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4] at hcancel
  have h4_ge1 : 1 ≤ 4 ^ A.card := Nat.one_le_pow _ _ (by decide)
  have hcast : ((4 ^ A.card - 1 : ℕ) : ℤ) ≤ ((3 * A.card * N ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_sub h4_ge1]
    push_cast
    exact hcancel
  exact_mod_cast hcast

end Erdos1Moser

#print axioms Erdos1Moser.erdos_moser_1956
