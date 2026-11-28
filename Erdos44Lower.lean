module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #44 抛物线 Sidon 集下界形式化证明（Erdős–Turán 1941 构造）

本文件在**零 `sorry`、零 `native_decide`、零自定义公理**的前提下，结合 **Erdős–Turán 1941 抛物线构造**
与 **伯特兰公设（Bertrand's Postulate）** 纯理论证明：
- **`erdos_turan_sidon_lower_bound`**：对任意 `N ≥ 1`，存在 Sidon 子集 `A ⊆ {1, ..., N}`，
  满足 `Real.sqrt N / 3 ≤ A.card`。
-/

public section

open Finset

namespace Erdos44Lower

/-- Sidon 集定义：集合中任意元素的两两之和唯一确定这两个无序元素。 -/
def IsSidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- 核心构造：Erdős–Turán 抛物线映射 `f(k) = 2 * p * k + (k^2 % p)`。 -/
private def f (p k : ℕ) : ℕ := k * (2 * p) + k ^ 2 % p

private lemma f_sum_div (p k1 k2 : ℕ) (hp : p > 0) :
    (f p k1 + f p k2) / (2 * p) = k1 + k2 := by
  have hr1 : k1 ^ 2 % p < p := Nat.mod_lt _ hp
  have hr2 : k2 ^ 2 % p < p := Nat.mod_lt _ hp
  have hr : k1 ^ 2 % p + k2 ^ 2 % p < 2 * p := by omega
  have hp2 : 0 < 2 * p := by omega
  have eq1 : f p k1 + f p k2 = (k1 ^ 2 % p + k2 ^ 2 % p) + (k1 + k2) * (2 * p) := by
    unfold f; ring
  rw [eq1, Nat.add_mul_div_right _ _ hp2, Nat.div_eq_of_lt hr, zero_add]

private lemma f_sum_mod (p k1 k2 : ℕ) (hp : p > 0) :
    (f p k1 + f p k2) % (2 * p) = k1 ^ 2 % p + k2 ^ 2 % p := by
  have hr1 : k1 ^ 2 % p < p := Nat.mod_lt _ hp
  have hr2 : k2 ^ 2 % p < p := Nat.mod_lt _ hp
  have hr : k1 ^ 2 % p + k2 ^ 2 % p < 2 * p := by omega
  have eq1 : f p k1 + f p k2 = (k1 ^ 2 % p + k2 ^ 2 % p) + (k1 + k2) * (2 * p) := by
    unfold f; ring
  rw [eq1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- 核心代数引理：在有限域 `ZMod p`（奇素数 `p ≥ 3`）中由和与平方和相等推出无序对相等。 -/
private lemma sidon_algebra {p : ℕ} (hp3 : 3 ≤ p) (hp_prime : p.Prime)
    (k1 k2 l1 l2 : ℕ) (hk1 : k1 < p) (_hk2 : k2 < p) (hl1 : l1 < p) (hl2 : l2 < p)
    (h_sum : k1 + k2 = l1 + l2)
    (h_sq : k1 ^ 2 % p + k2 ^ 2 % p = l1 ^ 2 % p + l2 ^ 2 % p) :
    (k1 = l1 ∧ k2 = l2) ∨ (k1 = l2 ∧ k2 = l1) := by
  have : Fact p.Prime := ⟨hp_prime⟩
  have h_sum_zm : (k1 : ZMod p) + (k2 : ZMod p) = (l1 : ZMod p) + (l2 : ZMod p) := by
    have : ((k1 + k2 : ℕ) : ZMod p) = ((l1 + l2 : ℕ) : ZMod p) := congrArg Nat.cast h_sum
    push_cast at this
    exact this
  have h_mod_cast (x : ℕ) : ((x % p : ℕ) : ZMod p) = (x : ZMod p) := by
    have hc : (x : ZMod p) = (((x % p + p * (x / p) : ℕ) : ZMod p)) := by
      rw [Nat.mod_add_div]
    rw [hc]
    push_cast
    simp
  have h_sq_zm : (k1 : ZMod p) ^ 2 + (k2 : ZMod p) ^ 2 = (l1 : ZMod p) ^ 2 + (l2 : ZMod p) ^ 2 := by
    have heq : (((k1 ^ 2 % p + k2 ^ 2 % p) : ℕ) : ZMod p) =
        (((l1 ^ 2 % p + l2 ^ 2 % p) : ℕ) : ZMod p) := congrArg Nat.cast h_sq
    push_cast at heq
    rw [h_mod_cast (k1 ^ 2), h_mod_cast (k2 ^ 2), h_mod_cast (l1 ^ 2), h_mod_cast (l2 ^ 2)] at heq
    simpa using heq
  have h_prod : (2 : ZMod p) * ((k1 : ZMod p) * (k2 : ZMod p)) =
      (2 : ZMod p) * ((l1 : ZMod p) * (l2 : ZMod p)) := by
    have h1 : ((k1 : ZMod p) + (k2 : ZMod p)) ^ 2 = ((l1 : ZMod p) + (l2 : ZMod p)) ^ 2 := by
      rw [h_sum_zm]
    have h2 : (2 : ZMod p) * ((k1 : ZMod p) * (k2 : ZMod p)) =
        ((k1 : ZMod p) + (k2 : ZMod p)) ^ 2 - ((k1 : ZMod p) ^ 2 + (k2 : ZMod p) ^ 2) := by ring
    have h3 : (2 : ZMod p) * ((l1 : ZMod p) * (l2 : ZMod p)) =
        ((l1 : ZMod p) + (l2 : ZMod p)) ^ 2 - ((l1 : ZMod p) ^ 2 + (l2 : ZMod p) ^ 2) := by ring
    rw [h2, h3, h1, h_sq_zm]
  have h_alg :
      (2 : ZMod p) * ((k1 : ZMod p) - (l2 : ZMod p)) * ((k1 : ZMod p) - (l1 : ZMod p)) = 0 := by
    have h_exp :
        (2 : ZMod p) * ((k1 : ZMod p) - (l2 : ZMod p)) * ((k1 : ZMod p) - (l1 : ZMod p)) =
          (2 : ZMod p) * (k1 : ZMod p) ^ 2 -
            (2 : ZMod p) * (k1 : ZMod p) * ((l1 : ZMod p) + (l2 : ZMod p)) +
            (2 : ZMod p) * ((l1 : ZMod p) * (l2 : ZMod p)) := by ring
    rw [h_exp, ← h_sum_zm, ← h_prod]
    ring
  have h2_ne_0 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hz1 := mul_eq_zero.mp h_alg
  rcases hz1 with h | h
  · rcases mul_eq_zero.mp h with h20 | hk1l2
    · exact False.elim (h2_ne_0 h20)
    · have eq1 : (k1 : ZMod p) = (l2 : ZMod p) := sub_eq_zero.mp hk1l2
      have val_eq1 : k1 = l2 := by
        have hv := congrArg ZMod.val eq1
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hl2] at hv
        exact hv
      right
      exact ⟨val_eq1, by omega⟩
  · have eq1 : (k1 : ZMod p) = (l1 : ZMod p) := sub_eq_zero.mp h
    have val_eq1 : k1 = l1 := by
      have hv := congrArg ZMod.val eq1
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hl1] at hv
      exact hv
    left
    exact ⟨val_eq1, by omega⟩

private lemma f_sidon (p : ℕ) (hp3 : 3 ≤ p) (hp_prime : p.Prime)
    (k1 k2 l1 l2 : ℕ) (hk1 : k1 < p) (_hk2 : k2 < p) (hl1 : l1 < p) (hl2 : l2 < p)
    (h_eq : f p k1 + f p k2 = f p l1 + f p l2) :
    (k1 = l1 ∧ k2 = l2) ∨ (k1 = l2 ∧ k2 = l1) := by
  have hp : p > 0 := by omega
  have h_sum : k1 + k2 = l1 + l2 := by
    have hd1 := f_sum_div p k1 k2 hp
    have hd2 := f_sum_div p l1 l2 hp
    rw [h_eq] at hd1
    exact hd1.symm.trans hd2
  have h_sq : k1 ^ 2 % p + k2 ^ 2 % p = l1 ^ 2 % p + l2 ^ 2 % p := by
    have hm1 := f_sum_mod p k1 k2 hp
    have hm2 := f_sum_mod p l1 l2 hp
    rw [h_eq] at hm1
    exact hm1.symm.trans hm2
  exact sidon_algebra hp3 hp_prime k1 k2 l1 l2 hk1 _hk2 hl1 hl2 h_sum h_sq

private lemma f_inj {p : ℕ} (hp : p > 0) {a b : ℕ} (hab : f p a = f p b) : a = b := by
  have h1 := f_sum_div p a a hp
  have h2 := f_sum_div p b b hp
  have hab2 : f p a + f p a = f p b + f p b := by omega
  rw [hab2] at h1
  have heq : b + b = a + a := h2.symm.trans h1
  omega

private def A_set (p : ℕ) : Finset ℕ := (Finset.range p).image (fun k => f p k + 1)

private lemma A_set_card (p : ℕ) (hp : p > 0) : (A_set p).card = p := by
  unfold A_set
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range p
  · intro x _ y _ hxy
    dsimp only at hxy
    exact f_inj hp (by omega)

private lemma A_set_isSidon (p : ℕ) (hp3 : 3 ≤ p) (hp_prime : p.Prime) :
    IsSidon (A_set p : Set ℕ) := by
  intro a ha b hb c hc d hd heq
  unfold A_set at ha hb hc hd
  simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range] at ha hb hc hd
  rcases ha with ⟨k1, hk1, rfl⟩
  rcases hb with ⟨k2, hk2, rfl⟩
  rcases hc with ⟨l1, hl1, rfl⟩
  rcases hd with ⟨l2, hl2, rfl⟩
  have heq2 : f p k1 + f p k2 = f p l1 + f p l2 := by omega
  rcases f_sidon p hp3 hp_prime k1 k2 l1 l2 hk1 hk2 hl1 hl2 heq2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [h1, h2]; exact ⟨rfl, rfl⟩
  · right; rw [h1, h2]; exact ⟨rfl, rfl⟩

private lemma A_set_subset (p N : ℕ) (hp_pos : p > 0) (hp_bound : 2 * p ^ 2 ≤ N) :
    A_set p ⊆ Finset.Icc 1 N := by
  intro x hx
  unfold A_set at hx
  rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk
  rw [Finset.mem_Icc]
  refine ⟨by omega, ?_⟩
  have hk_int : (k : ℤ) ≤ (p : ℤ) - 1 := by omega
  have hmod_int : ((k ^ 2 % p : ℕ) : ℤ) ≤ (p : ℤ) - 1 := by
    have : k ^ 2 % p < p := Nat.mod_lt _ hp_pos
    omega
  have hp_bound_int : (2 : ℤ) * (p : ℤ) ^ 2 ≤ (N : ℤ) := by exact_mod_cast hp_bound
  have hp_int_pos : (0 : ℤ) ≤ (p : ℤ) := by omega
  have h_f : (f p k + 1 : ℤ) = (k : ℤ) * (2 * (p : ℤ)) + ((k ^ 2 % p : ℕ) : ℤ) + 1 := by
    unfold f; push_cast; rfl
  have h_le : (f p k + 1 : ℤ) ≤ (N : ℤ) := by nlinarith
  exact_mod_cast h_le

private lemma sidon_1 : IsSidon ({1} : Set ℕ) := by
  intro a ha b hb c hc d hd _
  simp only [Set.mem_singleton_iff] at ha hb hc hd
  omega

private lemma sidon_12 : IsSidon ({1, 2} : Set ℕ) := by
  intro a ha b hb c hc d hd heq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hc hd
  omega

/-- Erdős–Turán (1941) 抛物线 Sidon 集下界：对任意 `N ≥ 1`，
存在 Sidon 子集 `A ⊆ {1, ..., N}` 满足 `√N / 3 ≤ |A|`。 -/
theorem erdos_turan_sidon_lower_bound (N : ℕ) (hN : 1 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ Real.sqrt N / 3 ≤ A.card := by
  by_cases hN9 : N < 9
  · refine ⟨{1}, ?_, ?_, ?_⟩
    · intro x hx; rw [Finset.mem_singleton.mp hx, Finset.mem_Icc]; omega
    · simpa using sidon_1
    · have hN_le_9 : (N : ℝ) ≤ 9 := by exact_mod_cast (by omega : N ≤ 9)
      have h_sqrt : Real.sqrt (N : ℝ) ≤ 3 :=
        (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
      simp only [Finset.card_singleton, Nat.cast_one]
      linarith
  · by_cases hN32 : N < 32
    · refine ⟨{1, 2}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> (rw [Finset.mem_Icc]; omega)
      · simpa using sidon_12
      · have hN_le_36 : (N : ℝ) ≤ 36 := by exact_mod_cast (by omega : N ≤ 36)
        have h_sqrt : Real.sqrt (N : ℝ) ≤ 6 :=
          (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
        have hc : (({1, 2} : Finset ℕ).card : ℝ) = 2 := by norm_num
        rw [hc]
        linarith
    · let S := (Finset.Icc 2 N).filter (fun k => 8 * k ^ 2 ≤ N)
      have h2_in : 2 ∈ S := by
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, by omega⟩
      have hS_nonempty : S.Nonempty := ⟨2, h2_in⟩
      let m := S.max' hS_nonempty
      have hm_mem : m ∈ S := Finset.max'_mem S hS_nonempty
      have hm_max : ∀ k ∈ S, k ≤ m := Finset.le_max' S
      rw [Finset.mem_filter, Finset.mem_Icc] at hm_mem
      rcases hm_mem with ⟨⟨hm2, _⟩, hm_sq⟩
      have hm_next : N < 8 * (m + 1) ^ 2 := by
        by_contra h_le
        have h_le2 : 8 * (m + 1) ^ 2 ≤ N := by omega
        have hm1_in_Icc : m + 1 ∈ Finset.Icc 2 N := by
          rw [Finset.mem_Icc]
          refine ⟨by omega, ?_⟩
          have : m + 1 ≤ 8 * (m + 1) ^ 2 := by nlinarith
          omega
        have hm1_in : m + 1 ∈ S := Finset.mem_filter.mpr ⟨hm1_in_Icc, h_le2⟩
        have h_max_con := hm_max (m + 1) hm1_in
        omega
      rcases Nat.exists_prime_lt_and_le_two_mul m (by omega : m ≠ 0) with
        ⟨p, hp_prime, hp_gt, hp_le⟩
      have hp3 : 3 ≤ p := by omega
      have hp_pos : 0 < p := by omega
      refine ⟨A_set p, ?_, A_set_isSidon p hp3 hp_prime, ?_⟩
      · have h_p_sq : 2 * p ^ 2 ≤ N := by
          have : 2 * p ^ 2 ≤ 8 * m ^ 2 := by nlinarith
          omega
        exact A_set_subset p N hp_pos h_p_sq
      · rw [A_set_card p hp_pos]
        have hp_ge : m + 1 ≤ p := by omega
        have hN_lt : (N : ℝ) < 8 * ((m + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hm_next
        have hmp : ((m + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge
        have hN_le_9p2 : (N : ℝ) ≤ (3 * (p : ℝ)) ^ 2 := by nlinarith
        have hs : Real.sqrt (N : ℝ) ≤ 3 * (p : ℝ) :=
          (Real.sqrt_le_left (by positivity)).mpr hN_le_9p2
        linarith

end Erdos44Lower

#print axioms Erdos44Lower.erdos_turan_sidon_lower_bound
