module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #30 核心研究级定理形式化证明（Lindström 1969 年上界）

与 Google DeepMind `FormalConjectures/ErdosProblems/30.lean` 的结论逐字一致：
- `IsSidon A`：集合 `A ⊆ ℕ` 中任意两两之和互异（即 `a + b = c + d` 必有 `{a, b} = {c, d}`）。
- `h N`：`{1, ..., N}` 中所有 Sidon 子集的最大基数。

本文件在**零 `sorry`、零 `native_decide`、零自定义公理**的前提下，纯理论证明：
1. **`sidon_card_le_lindstrom`**：对任意 `N : ℕ` 与任意 Sidon 子集 `A ⊆ {1, ..., N}`，
   `(A.card : ℝ) ≤ √N + N^(1/4) + 1`。
2. **`erdos_30_lindstrom`**：对一切 `N : ℕ`，`(h N : ℝ) ≤ √N + N^(1/4) + 1`。

证明核心思想（Lindström 1969 年天书级短证）：
1. 将 Sidon 集 `A` 按升序排为 `a_0 < a_1 < ⋯ < a_{m-1}`，取步长上限 `k = ⌊N^(1/4)⌋ + 1`。
2. 考察所有步长 `1 ≤ r ≤ k` 的正差 `a_{i+r} - a_i`（共 `T = k*m - k*(k+1)/2` 个）：
   - 由 Sidon 性质，这 `T` 个正整数差**全部互不相同**，故总和至少为 `T*(T+1)/2`；
   - 另一方面，对每个固定步长 `r`，裂项相消得 `∑ (a_{i+r} - a_i) ≤ r * N`，
     对 `r = 1..k` 求和得总和不超过 `k*(k+1)/2 * N`。
3. 合并得 `T² ≤ k*(k+1)*N`，开方并除以 `k` 得
   `m ≤ √((1 + 1/k) * N) + (k + 1)/2 ≤ √N + √N/(2k) + (k + 1)/2`。
4. 代入 `N^(1/4) < k ≤ N^(1/4) + 1`，立刻推出 `m ≤ √N + N^(1/4) + 1`！
-/

public section

namespace Erdos30

/-- Sidon 集定义：集合中任意元素的两两之和唯一确定这两个无序元素。 -/
@[expose] def IsSidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- `{1, ..., N}` 中最大 Sidon 子集的基数 `h(N)`。 -/
@[expose] noncomputable def h (N : ℕ) : ℕ :=
  sSup {c : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = c}

/-- 前 `n` 个正整数之和的 2 倍：`2 * ∑ i ∈ range n, (i + 1) = n * (n + 1)`。 -/
private lemma two_mul_sum_range_succ (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- 任意正整数有限集 `D` 的元素和至少为 `|D| * (|D| + 1) / 2`。 -/
private lemma card_mul_succ_le_two_mul_sum (D : Finset ℕ) (hpos : ∀ d ∈ D, 1 ≤ d) :
    D.card * (D.card + 1) ≤ 2 * ∑ d ∈ D, d := by
  let e : Fin D.card ↪o ℕ := D.orderEmbOfFin rfl
  have hge : ∀ i : Fin D.card, i.1 + 1 ≤ e i := by
    intro i
    rcases i with ⟨idx, hlt⟩
    induction idx with
    | zero =>
      exact hpos (e ⟨0, hlt⟩) (Finset.orderEmbOfFin_mem D rfl ⟨0, hlt⟩)
    | succ j ih =>
      have h1 : j + 1 ≤ e ⟨j, by omega⟩ := ih (by omega)
      have h2 : e ⟨j, by omega⟩ < e ⟨j + 1, hlt⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      change j + 1 + 1 ≤ e ⟨j + 1, hlt⟩
      omega
  have hsum_eq : ∑ i : Fin D.card, e i = ∑ d ∈ D, d := by
    refine Finset.sum_bij (fun i _ => e i)
      (fun i _ => Finset.orderEmbOfFin_mem D rfl i)
      (fun _ _ _ _ h => e.injective h)
      (fun d hd => ?_)
      (fun _ _ => rfl)
    have hmem : d ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hd
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, Finset.mem_univ i, hi⟩
  have hsum_fin : ∑ i : Fin D.card, (i.1 + 1) = ∑ j ∈ Finset.range D.card, (j + 1) :=
    Fin.sum_univ_eq_sum_range (fun j => j + 1) D.card
  have hle : ∑ i : Fin D.card, (i.1 + 1) ≤ ∑ i : Fin D.card, e i :=
    Finset.sum_le_sum fun i _ => hge i
  rw [hsum_fin, hsum_eq] at hle
  have h2 := two_mul_sum_range_succ D.card
  omega

/-- 裂项上界：对任意单调递增序列 `a : ℕ → ℕ`（值 `≤ N`）与步长 `r ≤ m`，
`∑ i ∈ range (m - r), (a (i + r) - a i) ≤ r * N`。 -/
private lemma telescope_diff_le {m r N : ℕ} (hrm : r ≤ m) (a : ℕ → ℕ)
    (hmono : ∀ i j, i ≤ j → j < m → a i ≤ a j) (hleN : ∀ i, i < m → a i ≤ N) :
    ∑ i ∈ Finset.range (m - r), (a (i + r) - a i) ≤ r * N := by
  have hsum_add :
      ∑ i ∈ Finset.range (m - r), (a (i + r) - a i) + ∑ i ∈ Finset.range (m - r), a i =
        ∑ i ∈ Finset.range (m - r), a (i + r) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < m - r := Finset.mem_range.mp hi
    exact Nat.sub_add_cancel (hmono i (i + r) (by omega) (by omega))
  have hshift : ∑ i ∈ Finset.range (m - r), a (i + r) = ∑ j ∈ Finset.Ico r m, a j := by
    refine Finset.sum_bij (fun i _ => i + r)
      (fun i hi => by
        have := Finset.mem_range.mp hi
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h => by omega)
      (fun j hj => by
        have hj' := Finset.mem_Ico.mp hj
        exact ⟨j - r, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ => rfl)
  -- 将 `[r, m)` 与 `[0, m - r)` 拆分成公共部分或直接比较总和：
  -- `∑_{[r, m)} a + ∑_{[0, r)} a = ∑_{[0, m)} a = ∑_{[0, m-r)} a + ∑_{[m-r, m)} a`
  have hsplit1 : ∑ j ∈ Finset.range r, a j + ∑ j ∈ Finset.Ico r m, a j =
      ∑ j ∈ Finset.range m, a j := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 r m)]
    rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le r) hrm]
  have hsplit2 : ∑ j ∈ Finset.range (m - r), a j + ∑ j ∈ Finset.Ico (m - r) m, a j =
      ∑ j ∈ Finset.range m, a j := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    rw [← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 (m - r) m)]
    rw [Finset.Ico_union_Ico_eq_Ico (Nat.zero_le (m - r)) (Nat.sub_le m r)]
  have htop_le : ∑ j ∈ Finset.Ico (m - r) m, a j ≤ r * N := by
    calc ∑ j ∈ Finset.Ico (m - r) m, a j
        ≤ ∑ _j ∈ Finset.Ico (m - r) m, N :=
          Finset.sum_le_sum fun j hj => hleN j (Finset.mem_Ico.mp hj).2
      _ = (m - (m - r)) * N := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      _ = r * N := by congr 1; omega
  omega

/-- 核心计数不等式：对任意 Sidon 集 `A ⊆ {1, ..., N}`（`|A| = m`）及任意 `1 ≤ k ≤ m`，
令 `T = k * m - k * (k + 1) / 2`（以 `2 * T = 2 * k * m - k * (k + 1)` 形式表达），
有 `(2 * k * m - k * (k + 1)) ^ 2 ≤ 4 * k * (k + 1) * N`（在 `ℝ` 上）。 -/
private lemma lindstrom_core_ineq {N k : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 N) (hSidon : IsSidon (A : Set ℕ))
    (_hk1 : 1 ≤ k) (hkm : k ≤ A.card) :
    let m : ℕ := A.card
    ((k : ℝ) * m - (k : ℝ) * (k + 1) / 2) ^ 2 ≤ (k : ℝ) * (k + 1) * N := by
  intro m
  let e : Fin m ↪o ℕ := A.orderEmbOfFin rfl
  let a : ℕ → ℕ := fun i => if hi : i < m then e ⟨i, hi⟩ else 0
  have ha_mem : ∀ i (hi : i < m), a i ∈ A := fun i hi => by
    simp only [a, hi, ↓reduceDIte]
    exact Finset.orderEmbOfFin_mem A rfl ⟨i, hi⟩
  have ha_strict : ∀ i j, i < j → j < m → a i < a j := fun i j hij hjm => by
    have him : i < m := lt_trans hij hjm
    simp only [a, him, hjm, ↓reduceDIte]
    exact e.strictMono (Fin.mk_lt_mk.mpr hij)
  have ha_mono : ∀ i j, i ≤ j → j < m → a i ≤ a j := fun i j hij hjm => by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (ha_strict i j hlt hjm)
  have ha_leN : ∀ i, i < m → a i ≤ N := fun i hi =>
    (Finset.mem_Icc.mp (hsub (ha_mem i hi))).2
  -- 构造下标对集合 `P = {(r, i) | 1 ≤ r ≤ k, i < m - r}`
  let P : Finset (Σ _r : ℕ, ℕ) :=
    (Finset.Icc 1 k).sigma fun r => Finset.range (m - r)
  let f : (Σ _r : ℕ, ℕ) → ℕ := fun p => a (p.2 + p.1) - a p.2
  have hf_pos : ∀ p ∈ P, 1 ≤ f p := by
    intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hr, hi⟩
    have hr' := Finset.mem_Icc.mp hr
    have hi' := Finset.mem_range.mp hi
    have hlt : a p.2 < a (p.2 + p.1) := ha_strict p.2 (p.2 + p.1) (by omega) (by omega)
    dsimp [f]
    omega
  have hf_inj : Set.InjOn f (P : Set (Σ _r : ℕ, ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_sigma.mp hp₁ with ⟨hr₁, hi₁⟩
    rcases Finset.mem_sigma.mp hp₂ with ⟨hr₂, hi₂⟩
    have hr₁' := Finset.mem_Icc.mp hr₁
    have hi₁' := Finset.mem_range.mp hi₁
    have hr₂' := Finset.mem_Icc.mp hr₂
    have hi₂' := Finset.mem_range.mp hi₂
    have hlt₁ : a p₁.2 < a (p₁.2 + p₁.1) := ha_strict _ _ (by omega) (by omega)
    have hlt₂ : a p₂.2 < a (p₂.2 + p₂.1) := ha_strict _ _ (by omega) (by omega)
    have hsum : a (p₁.2 + p₁.1) + a p₂.2 = a (p₂.2 + p₂.1) + a p₁.2 := by
      dsimp [f] at heq
      omega
    have hsid := hSidon
      (a (p₁.2 + p₁.1)) (ha_mem _ (by omega))
      (a p₂.2) (ha_mem _ (by omega))
      (a (p₂.2 + p₂.1)) (ha_mem _ (by omega))
      (a p₁.2) (ha_mem _ (by omega)) hsum
    rcases hsid with ⟨hA1, hA2⟩ | ⟨hB1, hB2⟩
    · have hi_eq : p₁.2 = p₂.2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd hA2 (ne_of_gt (ha_strict _ _ hlt (by omega)))
        · exact absurd hA2 (ne_of_lt (ha_strict _ _ hgt (by omega)))
      have hsum_idx : p₁.2 + p₁.1 = p₂.2 + p₂.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd hA1 (ne_of_lt (ha_strict _ _ hlt (by omega)))
        · exact absurd hA1 (ne_of_gt (ha_strict _ _ hgt (by omega)))
      rcases p₁ with ⟨r₁, i₁⟩
      rcases p₂ with ⟨r₂, i₂⟩
      simp only at hi_eq hsum_idx
      have hr_eq : r₁ = r₂ := by omega
      subst hr_eq
      subst hi_eq
      rfl
    · exact absurd hB1 (ne_of_gt hlt₁)
  -- 下界：`P.card * (P.card + 1) ≤ 2 * ∑ p ∈ P, f p`
  have hlower : P.card * (P.card + 1) ≤ 2 * ∑ p ∈ P, f p := by
    have hcard_img : (P.image f).card = P.card := Finset.card_image_of_injOn hf_inj
    have hsum_img : ∑ d ∈ P.image f, d = ∑ p ∈ P, f p := Finset.sum_image hf_inj
    have hpos_img : ∀ d ∈ P.image f, 1 ≤ d := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
      exact hf_pos p hp
    have h := card_mul_succ_le_two_mul_sum (P.image f) hpos_img
    rwa [hcard_img, hsum_img] at h
  -- 上界：`2 * ∑ p ∈ P, f p ≤ k * (k + 1) * N`
  have hupper : 2 * ∑ p ∈ P, f p ≤ k * (k + 1) * N := by
    have hsum_sigma : ∑ p ∈ P, f p =
        ∑ r ∈ Finset.Icc 1 k, ∑ i ∈ Finset.range (m - r), (a (i + r) - a i) := by
      rw [Finset.sum_sigma]
    have hle1 : ∑ p ∈ P, f p ≤ ∑ r ∈ Finset.Icc 1 k, (r * N) := by
      rw [hsum_sigma]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr' := Finset.mem_Icc.mp hr
      exact telescope_diff_le (by omega) a ha_mono ha_leN
    have hsum_r : ∑ r ∈ Finset.Icc 1 k, r = ∑ j ∈ Finset.range k, (j + 1) := by
      refine Finset.sum_bij (fun r _ => r - 1)
        (fun r hr => by have := Finset.mem_Icc.mp hr; exact Finset.mem_range.mpr (by omega))
        (fun r₁ hr₁ r₂ hr₂ h => by
          have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
        (fun j hj => by
          have := Finset.mem_range.mp hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun r hr => by have := Finset.mem_Icc.mp hr; omega)
    have hsum_rN : 2 * ∑ r ∈ Finset.Icc 1 k, (r * N) = k * (k + 1) * N := by
      rw [← Finset.sum_mul, hsum_r, ← mul_assoc, two_mul_sum_range_succ]
    omega
  -- 计算 `2 * P.card = 2 * k * m - k * (k + 1)`
  have hP_card : 2 * P.card + k * (k + 1) = 2 * k * m := by
    have hc : P.card = ∑ r ∈ Finset.Icc 1 k, (m - r) := by
      simp [P, Finset.card_sigma]
    have hadd : ∑ r ∈ Finset.Icc 1 k, (m - r) + ∑ r ∈ Finset.Icc 1 k, r =
        ∑ _r ∈ Finset.Icc 1 k, m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := Finset.mem_Icc.mp hr
      exact Nat.sub_add_cancel (by omega)
    have hconst : ∑ _r ∈ Finset.Icc 1 k, m = k * m := by
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
      simp
    have hsum_r : 2 * ∑ r ∈ Finset.Icc 1 k, r = k * (k + 1) := by
      have hr_eq : ∑ r ∈ Finset.Icc 1 k, r = ∑ j ∈ Finset.range k, (j + 1) := by
        refine Finset.sum_bij (fun r _ => r - 1)
          (fun r hr => by have := Finset.mem_Icc.mp hr; exact Finset.mem_range.mpr (by omega))
          (fun r₁ hr₁ r₂ hr₂ h => by
            have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
          (fun j hj => by
            have := Finset.mem_range.mp hj
            exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
          (fun r hr => by have := Finset.mem_Icc.mp hr; omega)
      rw [hr_eq, two_mul_sum_range_succ]
    linarith
  have hsq_nat : P.card * P.card ≤ k * (k + 1) * N := by
    have h1 : P.card * P.card ≤ P.card * (P.card + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  have hsq_real : (P.card : ℝ) ^ 2 ≤ (k : ℝ) * (k + 1) * N := by
    have hcast : ((P.card * P.card : ℕ) : ℝ) ≤ ((k * (k + 1) * N : ℕ) : ℝ) :=
      Nat.cast_le.mpr hsq_nat
    push_cast at hcast
    nlinarith
  have hP_real : (P.card : ℝ) = (k : ℝ) * m - (k : ℝ) * (k + 1) / 2 := by
    have hcast : ((2 * P.card + k * (k + 1) : ℕ) : ℝ) = ((2 * k * m : ℕ) : ℝ) :=
      Nat.cast_inj.mpr hP_card
    push_cast at hcast
    linarith
  rwa [← hP_real]

/-- Lindström (1969) 精确上界：对任意 `N : ℕ` 与任意 Sidon 子集 `A ⊆ {1, ..., N}`，
`|A| ≤ √N + N^(1/4) + 1`。 -/
theorem sidon_card_le_lindstrom (N : ℕ) (A : Finset ℕ)
    (hsub : A ⊆ Finset.Icc 1 N) (hSidon : IsSidon (A : Set ℕ)) :
    (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  by_cases hN0 : N = 0
  · subst hN0
    have hA : A = ∅ := Finset.subset_empty.mp (by simpa using hsub)
    simp [hA]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := le_of_lt hN_pos
  let q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos hN_pos _
  have hq_sq : q ^ 2 = (N : ℝ).sqrt := by
    rw [Real.sqrt_eq_rpow]
    dsimp [q]
    rw [← Real.rpow_natCast ((N : ℝ) ^ (4⁻¹ : ℝ)) 2, ← Real.rpow_mul hN_nonneg]
    norm_num
  let k : ℕ := Nat.floor q + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_lt_k : q < (k : ℝ) := by
    dsimp [k]
    push_cast
    exact Nat.lt_floor_add_one q
  have hk_le_q1 : (k : ℝ) ≤ q + 1 := by
    dsimp [k]
    push_cast
    linarith [Nat.floor_le (le_of_lt hq_pos)]
  by_cases hmk : A.card ≤ k
  · have hmk_r : (A.card : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
    have hsqrt_nonneg : 0 ≤ (N : ℝ).sqrt := Real.sqrt_nonneg _
    change (A.card : ℝ) ≤ (N : ℝ).sqrt + q + 1
    linarith
  · push Not at hmk
    have hcore := lindstrom_core_ineq hsub hSidon hk1 (le_of_lt hmk)
    -- `((k * m - k*(k+1)/2)) ^ 2 ≤ k*(k+1)*N`
    have hprod_nonneg : 0 ≤ (k : ℝ) * (k + 1) * N := by positivity
    have hlin : (k : ℝ) * A.card - (k : ℝ) * (k + 1) / 2 ≤ ((k : ℝ) * (k + 1) * N).sqrt := by
      by_cases hneg : (k : ℝ) * A.card - (k : ℝ) * (k + 1) / 2 ≤ 0
      · exact le_trans hneg (Real.sqrt_nonneg _)
      · push Not at hneg
        exact (Real.le_sqrt (le_of_lt hneg) hprod_nonneg).mpr hcore
    -- 关键初等不等式：`√(k * (k + 1) * N) ≤ (k + 1 / 2) * √N`
    have hsqrt_bound : ((k : ℝ) * (k + 1) * N).sqrt ≤ ((k : ℝ) + 1 / 2) * (N : ℝ).sqrt := by
      have hrhs_nonneg : 0 ≤ ((k : ℝ) + 1 / 2) * (N : ℝ).sqrt := by positivity
      rw [Real.sqrt_le_left hrhs_nonneg]
      have hsqN : (N : ℝ).sqrt ^ 2 = (N : ℝ) := Real.sq_sqrt hN_nonneg
      nlinarith
    have hkm_le : (k : ℝ) * A.card ≤ ((k : ℝ) + 1 / 2) * (N : ℝ).sqrt + (k : ℝ) * (k + 1) / 2 := by
      linarith
    -- 两边除以 `k`：`A.card ≤ √N + √N / (2k) + (k + 1) / 2`
    have hm_le : (A.card : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ).sqrt / (2 * k) + ((k : ℝ) + 1) / 2 := by
      have h1 : (k : ℝ) * A.card ≤
          (k : ℝ) * ((N : ℝ).sqrt + (N : ℝ).sqrt / (2 * k) + ((k : ℝ) + 1) / 2) := by
        have hrhs : (k : ℝ) * ((N : ℝ).sqrt + (N : ℝ).sqrt / (2 * k) + ((k : ℝ) + 1) / 2) =
            ((k : ℝ) + 1 / 2) * (N : ℝ).sqrt + (k : ℝ) * (k + 1) / 2 := by
          field_simp
        linarith
      exact le_of_mul_le_mul_left h1 hk_pos
    -- 因为 `q < k` 且 `q² = √N`，有 `√N / (2k) ≤ q / 2`
    have hterm1 : (N : ℝ).sqrt / (2 * k) ≤ q / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      rw [← hq_sq]
      nlinarith
    -- 因为 `k ≤ q + 1`，有 `(k + 1) / 2 ≤ q / 2 + 1`
    change (A.card : ℝ) ≤ (N : ℝ).sqrt + q + 1
    linarith

/-- Erdős Problem #30 (Lindström 1969): 对一切 `N : ℕ`，`h N ≤ √N + N^(1/4) + 1`。 -/
theorem erdos_30_lindstrom (N : ℕ) :
    (h N : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  let S : Set ℕ :=
    {c : ℕ | ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ A.card = c}
  have hne : S.Nonempty :=
    ⟨0, ∅, Finset.empty_subset _, fun _ ha => absurd ha (by simp), rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨N, ?_⟩
    rintro _ ⟨A, hsub, _, rfl⟩
    calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hsub
      _ = N := by rw [Nat.card_Icc]; omega
  have hmem : h N ∈ S := Nat.sSup_mem hne hbdd
  rcases hmem with ⟨A, hsub, hSidon, hEq⟩
  rw [← hEq]
  exact sidon_card_le_lindstrom N A hsub hSidon

end Erdos30

#print axioms Erdos30.sidon_card_le_lindstrom
#print axioms Erdos30.erdos_30_lindstrom
