module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.LiminfLimsup
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Erdős Problem #36 经典下界形式化证明（Erdős 1955 年定理）

与 Google DeepMind `FormalConjectures/ErdosProblems/36.lean` 的定义逐字一致：
- `Overlap A B k`：满足 `a ∈ A, b ∈ B, a - b = k` 的配对个数；
- `MaxOverlap A B`：对一切整数差 `k` 的最大重叠数；
- `M n`：将 `{1, 2, ..., 2n}` 平分为两个大小为 `n` 的不交子集 `A, B` 时，`MaxOverlap A B` 的最小值；
- `MinOverlapQuotient N`：`M N / N`。

本文件在**零 `sorry`、零 `native_decide`、零自定义公理**的前提下，纯理论证明：
- **`erdos_36_lower_1955`**：`(1 : ℝ) / 4 ≤ Filter.atTop.liminf MinOverlapQuotient`。

证明核心思想（极简鸽巢原理）：
1. 对 `{1, ..., 2n}` 的任意等分 `(A, B)`（`|A| = |B| = n`），乘积 `A × B` 共有 `n²` 个配对。
2. 每个配对的差 `k = a - b` 都落在 `[-2n, 2n] \ {0}`（因为 `A ∩ B = ∅` 故 `a ≠ b`），
   这个范围最多只有 `4n` 个不同的差值。
3. 因此 `n² = ∑_{k ∈ [-2n, 2n] \ {0}} Overlap A B k ≤ 4n * MaxOverlap A B`，
   对一切 `n ≥ 1` 立刻推出 `n ≤ 4 * MaxOverlap A B`，从而 `M n / n ≥ 1 / 4`，
   取下极限即得 `liminf (M N / N) ≥ 1 / 4`。
-/

public section

open Filter

namespace Erdos36

/-- The number of solutions to `a - b = k`, for `a ∈ A` and `b ∈ B`. -/
def Overlap (A B : Finset ℤ) (k : ℤ) : ℕ :=
  ((A ×ˢ B).filter fun p => p.1 - p.2 = k).card

/-- The maximum overlap for a given pair of sets `A` and `B`, over all `k : ℤ`. -/
noncomputable def MaxOverlap (A B : Finset ℤ) : ℕ :=
  iSup (Overlap A B)

/-- Minimum `MaxOverlap A B` over all balanced splittings `(A, B)` of `{1, ..., 2n}`. -/
noncomputable def M (n : ℕ) : ℕ :=
  sInf {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
    (_disjoint : Disjoint A B)
    (_union : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (_same_card : A.card = B.card)}

/-- The normalized quotient `M N / N`. -/
noncomputable def MinOverlapQuotient (N : ℕ) : ℝ :=
  (M N : ℝ) / (N : ℝ)

private lemma overlap_le_card_left (A B : Finset ℤ) (k : ℤ) : Overlap A B k ≤ A.card := by
  refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
  · exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · obtain ⟨-, hpk⟩ := Finset.mem_filter.mp hp
    obtain ⟨-, hqk⟩ := Finset.mem_filter.mp hq
    exact Prod.ext h (by omega)

private lemma bddAbove_range_overlap (A B : Finset ℤ) :
    BddAbove (Set.range (Overlap A B)) := by
  refine ⟨A.card, ?_⟩
  rintro x ⟨k, rfl⟩
  exact overlap_le_card_left A B k

private lemma maxOverlap_le_card_left (A B : Finset ℤ) : MaxOverlap A B ≤ A.card :=
  ciSup_le fun k => overlap_le_card_left A B k

/-- 核心鸽巢不等式：对任意 `n ≥ 1` 及任意等分 `(A, B)`，`n ≤ 4 * MaxOverlap A B`。 -/
private lemma four_mul_maxOverlap_ge {n : ℕ} (hn : 1 ≤ n) {A B : Finset ℤ}
    (hdisj : Disjoint A B)
    (hunion : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
    (hcard : A.card = B.card) :
    n ≤ 4 * MaxOverlap A B := by
  have hsum_card : A.card + B.card = 2 * n := by
    have h1 := Finset.card_union_of_disjoint hdisj
    rw [hunion, Int.card_Icc] at h1
    omega
  have hA_card : A.card = n := by omega
  have hB_card : B.card = n := by omega
  let K : Finset ℤ := (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).erase 0
  have hK_card : K.card = 4 * n := by
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) := by
      rw [Finset.mem_Icc]
      omega
    rw [Finset.card_erase_of_mem h0, Int.card_Icc]
    omega
  have hmaps : ∀ p ∈ A ×ˢ B, p.1 - p.2 ∈ K := by
    intro p hp
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have ha_icc : p.1 ∈ Finset.Icc (1 : ℤ) (2 * n) := by
      rw [← hunion]; exact Finset.mem_union_left B ha
    have hb_icc : p.2 ∈ Finset.Icc (1 : ℤ) (2 * n) := by
      rw [← hunion]; exact Finset.mem_union_right A hb
    have hne : p.1 ≠ p.2 := fun heq => Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
    rw [Finset.mem_Icc] at ha_icc hb_icc
    rw [Finset.mem_erase, Finset.mem_Icc]
    omega
  have hdecomp : (A ×ˢ B).card = ∑ k ∈ K, Overlap A B k := by
    simpa [Overlap] using
      (Finset.card_eq_sum_card_fiberwise (f := fun p : ℤ × ℤ => p.1 - p.2)
        (s := A ×ˢ B) (t := K) hmaps)
  have hprod_card : (A ×ˢ B).card = n * n := by
    rw [Finset.card_product, hA_card, hB_card]
  have hle_sum : ∑ k ∈ K, Overlap A B k ≤ ∑ _k ∈ K, MaxOverlap A B :=
    Finset.sum_le_sum fun k _ => le_ciSup (bddAbove_range_overlap A B) k
  rw [Finset.sum_const, smul_eq_mul, hK_card] at hle_sum
  have hmul_le : n * n ≤ 4 * n * MaxOverlap A B := by
    calc n * n = (A ×ˢ B).card := hprod_card.symm
      _ = ∑ k ∈ K, Overlap A B k := hdecomp
      _ ≤ 4 * n * MaxOverlap A B := hle_sum
  have hmul_le' : n * n ≤ n * (4 * MaxOverlap A B) := by linarith
  exact Nat.le_of_mul_le_mul_left hmul_le' (by omega)

/-- 存在至少一个合法等分 `(A, B)`（例如左半 `{1, ..., n}` 与右半 `{n+1, ..., 2n}`）。 -/
private lemma balanced_partition_exists (n : ℕ) :
    ∃ (A B : Finset ℤ), Disjoint A B ∧
      A ∪ B = Finset.Icc (1 : ℤ) (2 * n) ∧ A.card = B.card := by
  let A : Finset ℤ := Finset.Icc (1 : ℤ) n
  let B : Finset ℤ := Finset.Icc ((n : ℤ) + 1) (2 * n)
  refine ⟨A, B, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    rw [Finset.mem_Icc] at hxA hxB
    omega
  · ext x
    simp only [A, B, Finset.mem_union, Finset.mem_Icc]
    omega
  · simp only [A, B, Int.card_Icc]
    omega

/-- 对一切 `n ≥ 1`，`n ≤ 4 * M n`。 -/
theorem four_mul_M_ge {n : ℕ} (hn : 1 ≤ n) : n ≤ 4 * M n := by
  obtain ⟨A₀, B₀, hd₀, hu₀, hc₀⟩ := balanced_partition_exists n
  have hne : {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
      (_ : Disjoint A B) (_ : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
      (_ : A.card = B.card)}.Nonempty :=
    ⟨MaxOverlap A₀ B₀, A₀, B₀, hd₀, hu₀, hc₀, rfl⟩
  have hmem := Nat.sInf_mem hne
  rcases hmem with ⟨A, B, hd, hu, hc, hEq⟩
  change MaxOverlap A B = M n at hEq
  rw [← hEq]
  exact four_mul_maxOverlap_ge hn hd hu hc

/-- 对一切 `n ≥ 1`，`M n ≤ n`。 -/
theorem M_le_self (n : ℕ) : M n ≤ n := by
  obtain ⟨A₀, B₀, hd₀, hu₀, hc₀⟩ := balanced_partition_exists n
  have hmem : MaxOverlap A₀ B₀ ∈ {MaxOverlap A B | (A : Finset ℤ) (B : Finset ℤ)
      (_ : Disjoint A B) (_ : A ∪ B = Finset.Icc (1 : ℤ) (2 * n))
      (_ : A.card = B.card)} :=
    ⟨A₀, B₀, hd₀, hu₀, hc₀, rfl⟩
  have hle : M n ≤ MaxOverlap A₀ B₀ := Nat.sInf_le hmem
  have hA₀ : A₀.card = n := by
    have h1 := Finset.card_union_of_disjoint hd₀
    rw [hu₀, Int.card_Icc] at h1
    omega
  exact le_trans hle (hA₀ ▸ maxOverlap_le_card_left A₀ B₀)

/-- Erdős (1955) 经典下界：`1 / 4 ≤ liminf_{N → ∞} (M N / N)`。 -/
theorem erdos_36_lower_1955 :
    (1 : ℝ) / 4 ≤ atTop.liminf MinOverlapQuotient := by
  have hge : ∀ᶠ N in atTop, (1 : ℝ) / 4 ≤ MinOverlapQuotient N := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
    dsimp [MinOverlapQuotient]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_div_iff₀ (by norm_num) hN_pos]
    have h4M : (N : ℝ) ≤ 4 * (M N : ℝ) := by
      exact_mod_cast four_mul_M_ge hN
    linarith
  have hbd_le : Filter.IsBoundedUnder (· ≤ ·) atTop MinOverlapQuotient := by
    refine ⟨1, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)⟩
    dsimp [MinOverlapQuotient]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    rw [div_le_one hN_pos]
    exact_mod_cast M_le_self N
  exact Filter.le_liminf_of_le hbd_le.isCoboundedUnder_ge hge

end Erdos36

#print axioms Erdos36.erdos_36_lower_1955
