module

public import Erdos329
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #329 无穷 Sidon 集高密度下界形式化证明（Erdős 经典定理 `≥ 1/2`）

与 Google DeepMind `FormalConjectures/ErdosProblems/329.lean` 的 `erdos_329.variants.lower_bound`
逐字一致：
- **`erdos_329_lower_bound`**：存在无穷 Sidon 集 `A : Set ℕ`，满足 `1 / 2 ≤ sidonUpperDensity A`。

证明核心思想（极简无删点 Erdős–Turán 分块构造）：
1. 对素数 `p ≥ 3`，抛物线集合 `B(p) = {2*p*k + (k^2 % p) + 1 | k < p}` 是落在 `[1, 2*p^2]` 的
   Sidon 集，大小为 `p`，且任意两不同元素之差严格 `≥ p`！
2. 递归选取素数 `P n > U_{n-1}` 与平移量 `M n = 2 * P n^2 + U_{n-1}`，令 `U n = 4 * P n^2 + U_{n-1}`：
   - 3+1 跨层碰撞被 `M n = 2 * P n^2 + U_{n-1}` 严格封死；
   - 2+2 跨层碰撞被单块最小间距 `≥ P n > U_{n-1}` 严格封死；
   - 4 同层碰撞被 `B(P n)` 的 Sidon 性质封死！
3. 累积元素数 `|C_union n| ≥ 1 + P n` 精确满足 `4 * |C_union n|^2 ≥ 4 * P n^2 + 8 * P n ≥ U n`，
   从而在每个 `U n` 处直接恒成立 `1 / 2 ≤ sqrtPartialDensity A (U n)`，一举得出 `1 / 2 ≤ sidonUpperDensity A`！
-/

public section

open Filter

namespace Erdos329Lower

private def B_func (p k : ℕ) : ℕ := 2 * p * k + (k ^ 2 % p) + 1
private def B (p : ℕ) : Finset ℕ := (Finset.range p).image (B_func p)

private lemma div_mod_eq (p A B C D : ℕ) (hB : B < 2 * p) (hD : D < 2 * p)
    (h : 2 * p * A + B = 2 * p * C + D) : A = C ∧ B = D := by
  have h_cases : A < C ∨ A = C ∨ C < A := by omega
  rcases h_cases with hlt | rfl | hgt
  · have step1 : 2 * p * A + B < 2 * p * A + 2 * p := by omega
    have step2 : 2 * p * A + 2 * p = 2 * p * (A + 1) := by ring
    have step3 : 2 * p * (A + 1) ≤ 2 * p * C := Nat.mul_le_mul_left (2 * p) (by omega)
    omega
  · exact ⟨rfl, by omega⟩
  · have step1 : 2 * p * C + D < 2 * p * C + 2 * p := by omega
    have step2 : 2 * p * C + 2 * p = 2 * p * (C + 1) := by ring
    have step3 : 2 * p * (C + 1) ≤ 2 * p * A := Nat.mul_le_mul_left (2 * p) (by omega)
    omega

private lemma natCast_mod_eq (A p : ℕ) [Fact p.Prime] : ((A % p : ℕ) : ZMod p) = (A : ZMod p) := by
  have h1 : A = p * (A / p) + A % p := (Nat.div_add_mod A p).symm
  nth_rw 2 [h1]; push_cast; rw [CharP.cast_eq_zero (ZMod p) p, zero_mul, zero_add]

private lemma eq_of_zmod_eq (a b p : ℕ) (ha : a < p) (hb : b < p) [Fact p.Prime]
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private lemma B_IsSidon (p : ℕ) (hp_prime : p.Prime) (hp3 : p ≥ 3) :
    Erdos30.IsSidon (B p : Set ℕ) := by
  intro a ha b hb c hc d hd h_sum
  rw [B, Finset.coe_image] at ha hb hc hd
  simp only [Finset.coe_range, Set.mem_image, Set.mem_Iio] at ha hb hc hd
  rcases ha with ⟨k1, hk1, rfl⟩; rcases hb with ⟨k2, hk2, rfl⟩
  rcases hc with ⟨k3, hk3, rfl⟩; rcases hd with ⟨k4, hk4, rfl⟩
  have : Fact p.Prime := ⟨hp_prime⟩
  have h_sum2 : 2 * p * (k1 + k2) + (k1 ^ 2 % p + k2 ^ 2 % p) =
      2 * p * (k3 + k4) + (k3 ^ 2 % p + k4 ^ 2 % p) := by
    dsimp [B_func] at h_sum
    linarith
  have hB : k1 ^ 2 % p + k2 ^ 2 % p < 2 * p := by
    have : k1 ^ 2 % p < p := Nat.mod_lt _ (by omega)
    have : k2 ^ 2 % p < p := Nat.mod_lt _ (by omega)
    omega
  have hD : k3 ^ 2 % p + k4 ^ 2 % p < 2 * p := by
    have : k3 ^ 2 % p < p := Nat.mod_lt _ (by omega)
    have : k4 ^ 2 % p < p := Nat.mod_lt _ (by omega)
    omega
  have ⟨h_sum_k, h_sq_mod⟩ :=
    div_mod_eq p (k1 + k2) (k1 ^ 2 % p + k2 ^ 2 % p)
      (k3 + k4) (k3 ^ 2 % p + k4 ^ 2 % p) hB hD h_sum2
  have eq_mod : (k1 : ZMod p) ^ 2 + (k2 : ZMod p) ^ 2 = (k3 : ZMod p) ^ 2 + (k4 : ZMod p) ^ 2 := by
    have h_cast : ((k1 ^ 2 % p + k2 ^ 2 % p : ℕ) : ZMod p) =
        ((k3 ^ 2 % p + k4 ^ 2 % p : ℕ) : ZMod p) := congrArg Nat.cast h_sq_mod
    push_cast at h_cast
    rw [natCast_mod_eq (k1 ^ 2) p, natCast_mod_eq (k2 ^ 2) p,
      natCast_mod_eq (k3 ^ 2) p, natCast_mod_eq (k4 ^ 2) p] at h_cast
    simpa using h_cast
  have sum_mod : (k1 : ZMod p) + (k2 : ZMod p) = (k3 : ZMod p) + (k4 : ZMod p) := by
    have h_sum_cast : ((k1 + k2 : ℕ) : ZMod p) = ((k3 + k4 : ℕ) : ZMod p) :=
      congrArg Nat.cast h_sum_k
    push_cast at h_sum_cast; exact h_sum_cast
  have h_prod2 : 2 * (k1 : ZMod p) * (k2 : ZMod p) = 2 * (k3 : ZMod p) * (k4 : ZMod p) := by
    calc 2 * (k1 : ZMod p) * (k2 : ZMod p)
        = ((k1 : ZMod p) + (k2 : ZMod p)) ^ 2 - ((k1 : ZMod p) ^ 2 + (k2 : ZMod p) ^ 2) := by ring
      _ = ((k3 : ZMod p) + (k4 : ZMod p)) ^ 2 - ((k3 : ZMod p) ^ 2 + (k4 : ZMod p) ^ 2) := by
          rw [sum_mod, eq_mod]
      _ = 2 * (k3 : ZMod p) * (k4 : ZMod p) := by ring
  have h_diff :
      (2 : ZMod p) * ((k1 : ZMod p) * (k2 : ZMod p) - (k3 : ZMod p) * (k4 : ZMod p)) = 0 := by
    calc (2 : ZMod p) * ((k1 : ZMod p) * (k2 : ZMod p) - (k3 : ZMod p) * (k4 : ZMod p))
        = 2 * (k1 : ZMod p) * (k2 : ZMod p) - 2 * (k3 : ZMod p) * (k4 : ZMod p) := by ring
      _ = 0 := by rw [h_prod2, sub_self]
  have h_prod : (k1 : ZMod p) * (k2 : ZMod p) = (k3 : ZMod p) * (k4 : ZMod p) := by
    cases mul_eq_zero.mp h_diff with
    | inl h2 =>
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
      have : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    | inr h_eq => exact sub_eq_zero.mp h_eq
  have h_roots : ((k1 : ZMod p) - (k3 : ZMod p)) * ((k1 : ZMod p) - (k4 : ZMod p)) = 0 := by
    calc ((k1 : ZMod p) - (k3 : ZMod p)) * ((k1 : ZMod p) - (k4 : ZMod p))
        = (k1 : ZMod p) ^ 2 - ((k3 : ZMod p) + (k4 : ZMod p)) * (k1 : ZMod p) +
          (k3 : ZMod p) * (k4 : ZMod p) := by ring
      _ = (k1 : ZMod p) ^ 2 - ((k1 : ZMod p) + (k2 : ZMod p)) * (k1 : ZMod p) +
          (k1 : ZMod p) * (k2 : ZMod p) := by rw [← sum_mod, ← h_prod]
      _ = 0 := by ring
  cases mul_eq_zero.mp h_roots with
  | inl h_k1_eq_k3 =>
    have hk13 : k1 = k3 := eq_of_zmod_eq k1 k3 p hk1 hk3 (sub_eq_zero.mp h_k1_eq_k3)
    have hk24 : k2 = k4 := by omega
    exact Or.inl ⟨by rw [hk13], by rw [hk24]⟩
  | inr h_k1_eq_k4 =>
    have hk14 : k1 = k4 := eq_of_zmod_eq k1 k4 p hk1 hk4 (sub_eq_zero.mp h_k1_eq_k4)
    have hk23 : k2 = k3 := by omega
    exact Or.inr ⟨by rw [hk14], by rw [hk23]⟩

private lemma B_card (p : ℕ) (hp : p > 0) : (B p).card = p := by
  rw [B, Finset.card_image_of_injOn]
  · exact Finset.card_range p
  · intro k1 hk1 k2 hk2 h
    simp only [Finset.mem_coe, Finset.mem_range] at hk1 hk2
    dsimp [B_func] at h
    have hB : k1 ^ 2 % p < 2 * p := by have : k1 ^ 2 % p < p := Nat.mod_lt _ hp; omega
    have hD : k2 ^ 2 % p < 2 * p := by have : k2 ^ 2 % p < p := Nat.mod_lt _ hp; omega
    exact (div_mod_eq p k1 (k1 ^ 2 % p) k2 (k2 ^ 2 % p) hB hD (by omega)).1

private lemma B_subset (p : ℕ) (hp : p > 0) : B p ⊆ Finset.Icc 1 (2 * p ^ 2) := by
  intro x hx
  rw [B, Finset.mem_image] at hx; rcases hx with ⟨k, hk, rfl⟩
  rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]
  refine ⟨by dsimp [B_func]; omega, ?_⟩
  dsimp [B_func]
  have h1 : k + 1 ≤ p := by omega
  have h2 : 2 * p * (k + 1) ≤ 2 * p * p := Nat.mul_le_mul_left (2 * p) h1
  have h3 : 2 * p * p = 2 * p ^ 2 := by ring
  have h4 : 2 * p * k + 2 * p = 2 * p * (k + 1) := by ring
  have : k ^ 2 % p < p := Nat.mod_lt _ hp
  omega

private lemma B_diff (p : ℕ) (hp : p > 0) (x z : ℕ) (hx : x ∈ B p) (hz : z ∈ B p) (h_gt : x > z) :
    x - z ≥ p := by
  rw [B, Finset.mem_image] at hx hz
  rcases hx with ⟨k1, hk1, rfl⟩; rcases hz with ⟨k2, hk2, rfl⟩
  rw [Finset.mem_range] at hk1 hk2
  have hk_cases : k1 > k2 ∨ k1 = k2 ∨ k1 < k2 := by omega
  rcases hk_cases with hk_gt | rfl | hk_lt
  · dsimp [B_func]
    have h2 : k2 ^ 2 % p < p := Nat.mod_lt _ hp
    have h1 : 2 * p * k1 ≥ 2 * p * k2 + 2 * p := by nlinarith
    omega
  · omega
  · dsimp [B_func] at h_gt
    have h2 : k1 ^ 2 % p < p := Nat.mod_lt _ hp
    have h1 : 2 * p * k2 ≥ 2 * p * k1 + 2 * p := by nlinarith
    omega

/-! ## 第 2 步：纯净跨层界限 `M n = 2 * P n^2 + U_{n-1}` -/

private noncomputable def next_prime (n : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes n)
private lemma next_prime_ge (n : ℕ) : n ≤ next_prime n :=
  (Classical.choose_spec (Nat.exists_infinite_primes n)).1
private lemma next_prime_isPrime (n : ℕ) : (next_prime n).Prime :=
  (Classical.choose_spec (Nat.exists_infinite_primes n)).2

private noncomputable def seq : ℕ → ℕ × ℕ × ℕ
  | 0 => (36, 3, 18)
  | n + 1 =>
    let prev_U := (seq n).1
    let p := next_prime (prev_U + 1)
    let m := 2 * p ^ 2 + prev_U
    (m + 2 * p ^ 2, p, m)

private noncomputable def U (n : ℕ) : ℕ := (seq n).1
private noncomputable def P (n : ℕ) : ℕ := (seq n).2.1
private noncomputable def M (n : ℕ) : ℕ := (seq n).2.2
private noncomputable def U_prev : ℕ → ℕ
  | 0 => 0
  | n + 1 => U n

private lemma M_eq (n : ℕ) : M n = 2 * (P n) ^ 2 + U_prev n := by cases n <;> rfl
private lemma U_eq (n : ℕ) : U n = M n + 2 * (P n) ^ 2 := by cases n <;> rfl
private lemma P_prime (n : ℕ) : (P n).Prime := by
  cases n
  · exact Nat.prime_three
  · exact next_prime_isPrime _
private lemma U_prev_lt_P (n : ℕ) : U_prev n < P n := by
  cases n
  · decide
  · exact next_prime_ge _

private lemma U_ge_36 (n : ℕ) : U n ≥ 36 := by
  induction n with
  | zero => decide
  | succ m ih =>
    have h1 : U_prev (m + 1) = U m := rfl
    have hM := M_eq (m + 1)
    have hU := U_eq (m + 1)
    omega

private lemma P_ge_3 (n : ℕ) : P n ≥ 3 := by
  cases n with
  | zero => decide
  | succ m =>
    have := U_ge_36 m
    have := U_prev_lt_P (m + 1)
    have : U_prev (m + 1) = U m := rfl
    omega

private lemma U_lt_U_succ (n : ℕ) : U n < U (n + 1) := by
  have hM := M_eq (n + 1); have hU := U_eq (n + 1); have hP := P_ge_3 (n + 1)
  have hsq : 1 ≤ (P (n + 1)) ^ 2 := by nlinarith
  have : U_prev (n + 1) = U n := rfl
  omega

private lemma U_mono {n m : ℕ} (h : n ≤ m) : U n ≤ U m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    have := U_lt_U_succ (n + d)
    rw [← Nat.add_assoc]
    omega

private lemma U_le_U_prev (n j : ℕ) (h : n < j) : U n ≤ U_prev j := by
  cases j with
  | zero => omega
  | succ k =>
    have h3 : U n ≤ U k := U_mono (by omega)
    exact h3

private lemma U_ge_n (n : ℕ) : n ≤ U n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ m ih => have := U_lt_U_succ m; omega

/-! ## 第 3 步：无穷集构造与 4 种跨层碰撞全封死 -/

private noncomputable def C (n : ℕ) : Finset ℕ := (B (P n)).image (fun b => M n + b)
private noncomputable def A : Set ℕ := ⋃ n, (C n : Set ℕ)

private lemma C_card (n : ℕ) : (C n).card = P n := by
  unfold C; rw [Finset.card_image_of_injOn]
  · exact B_card (P n) (by have := P_ge_3 n; omega)
  · intro _ _ _ _ heq; dsimp only at heq; omega

private lemma C_subset (n : ℕ) : C n ⊆ Finset.Icc (M n + 1) (U n) := by
  intro x hx; unfold C at hx; rw [Finset.mem_image] at hx; rcases hx with ⟨b, hb, rfl⟩
  have hb_bound := B_subset (P n) (by have := P_ge_3 n; omega) hb
  rw [Finset.mem_Icc] at hb_bound ⊢; have hU := U_eq n; omega

private lemma max_eq_of_sum_eq (na nb nc nd : ℕ) (a b c d : ℕ)
    (ha : a ∈ C na) (hb : b ∈ C nb) (hc : c ∈ C nc) (hd : d ∈ C nd)
    (hsum : a + b = c + d) : max na nb = max nc nd := by
  have h_cases : max na nb < max nc nd ∨ max na nb = max nc nd ∨ max nc nd < max na nb := by omega
  rcases h_cases with h_lt | heq | h_gt
  · let j := max nc nd; have hnc_nd : nc = j ∨ nd = j := by omega
    have hM := M_eq j
    have h_cd_ge : c + d ≥ 2 * (P j) ^ 2 + U_prev j + 2 := by
      rcases hnc_nd with hnc | hnd
      · have h1 := Finset.mem_Icc.mp (C_subset nc hc)
        have h2 := Finset.mem_Icc.mp (C_subset nd hd)
        rw [hnc] at h1; omega
      · have h1 := Finset.mem_Icc.mp (C_subset nd hd)
        have h2 := Finset.mem_Icc.mp (C_subset nc hc)
        rw [hnd] at h1; omega
    have h_ab_le : a + b ≤ 2 * U_prev j := by
      have h1 := (Finset.mem_Icc.mp (C_subset na ha)).2
      have h2 := (Finset.mem_Icc.mp (C_subset nb hb)).2
      have h3 := U_le_U_prev na j (by omega)
      have h4 := U_le_U_prev nb j (by omega)
      omega
    have h_P_gt : P j ≥ U_prev j + 1 := by have := U_prev_lt_P j; omega
    nlinarith
  · exact heq
  · let j := max na nb; have hna_nb : na = j ∨ nb = j := by omega
    have hM := M_eq j
    have h_ab_ge : a + b ≥ 2 * (P j) ^ 2 + U_prev j + 2 := by
      rcases hna_nb with hna | hnb
      · have h1 := Finset.mem_Icc.mp (C_subset na ha)
        have h2 := Finset.mem_Icc.mp (C_subset nb hb)
        rw [hna] at h1; omega
      · have h1 := Finset.mem_Icc.mp (C_subset nb hb)
        have h2 := Finset.mem_Icc.mp (C_subset na ha)
        rw [hnb] at h1; omega
    have h_cd_le : c + d ≤ 2 * U_prev j := by
      have h1 := (Finset.mem_Icc.mp (C_subset nc hc)).2
      have h2 := (Finset.mem_Icc.mp (C_subset nd hd)).2
      have h3 := U_le_U_prev nc j (by omega)
      have h4 := U_le_U_prev nd j (by omega)
      omega
    have h_P_gt : P j ≥ U_prev j + 1 := by have := U_prev_lt_P j; omega
    nlinarith

private lemma A_IsSidon_helper (na nb nc nd : ℕ) (a b c d : ℕ)
    (ha : a ∈ C na) (hb : b ∈ C nb) (hc : c ∈ C nc) (hd : d ∈ C nd) (hsum : a + b = c + d)
    (hna : na = max na nb) (hnc : nc = max nc nd) (h_max : max na nb = max nc nd) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  let j := max na nb
  have hj_na : na = j := hna; have hj_nc : nc = j := by omega
  rw [hj_na] at ha; rw [hj_nc] at hc
  have hnb_cases : nb = j ∨ nb < j := by omega
  have hnd_cases : nd = j ∨ nd < j := by omega
  rcases hnb_cases with hnb_eq | hnb_lt
  · rw [hnb_eq] at hb
    rcases hnd_cases with hnd_eq | hnd_lt
    · rw [hnd_eq] at hd
      unfold C at ha hb hc hd; rw [Finset.mem_image] at ha hb hc hd
      rcases ha with ⟨x, hx, rfl⟩; rcases hb with ⟨y, hy, rfl⟩
      rcases hc with ⟨z, hz, rfl⟩; rcases hd with ⟨w, hw, rfl⟩
      have hsum2 : x + y = z + w := by omega
      have h_or := B_IsSidon (P j) (P_prime j) (P_ge_3 j)
        x (Finset.mem_coe.mpr hx) y (Finset.mem_coe.mpr hy)
        z (Finset.mem_coe.mpr hz) w (Finset.mem_coe.mpr hw) hsum2
      rcases h_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; constructor <;> omega
      · right; constructor <;> omega
    · unfold C at ha hb hc; rw [Finset.mem_image] at ha hb hc
      rcases ha with ⟨x, hx, rfl⟩; rcases hb with ⟨y, hy, rfl⟩; rcases hc with ⟨z, hz, rfl⟩
      have hd_bound : d ≤ U_prev j :=
        le_trans (Finset.mem_Icc.mp (C_subset nd hd)).2 (U_le_U_prev nd j hnd_lt)
      have hz_bound := Finset.mem_Icc.mp (B_subset _ (by have := P_ge_3 j; omega) hz)
      have hx_min := Finset.mem_Icc.mp (B_subset _ (by have := P_ge_3 j; omega) hx)
      have hy_min := Finset.mem_Icc.mp (B_subset _ (by have := P_ge_3 j; omega) hy)
      have hM := M_eq j
      omega
  · rcases hnd_cases with hnd_eq | hnd_lt
    · rw [hnd_eq] at hd
      unfold C at ha hc hd; rw [Finset.mem_image] at ha hc hd
      rcases ha with ⟨x, hx, rfl⟩; rcases hc with ⟨z, hz, rfl⟩; rcases hd with ⟨w, hw, rfl⟩
      have hb_bound : b ≤ U_prev j :=
        le_trans (Finset.mem_Icc.mp (C_subset nb hb)).2 (U_le_U_prev nb j hnb_lt)
      have hx_bound := Finset.mem_Icc.mp (B_subset _ (by have := P_ge_3 j; omega) hx)
      have hz_min := Finset.mem_Icc.mp (B_subset _ (by have := P_ge_3 j; omega) hz)
      have hw_min := Finset.mem_Icc.mp (B_subset _ (by have := P_ge_3 j; omega) hw)
      have hM := M_eq j
      omega
    · unfold C at ha hc; rw [Finset.mem_image] at ha hc
      rcases ha with ⟨x, hx, rfl⟩; rcases hc with ⟨z, hz, rfl⟩
      have hb_bound : b ≤ U_prev j :=
        le_trans (Finset.mem_Icc.mp (C_subset nb hb)).2 (U_le_U_prev nb j hnb_lt)
      have hd_bound : d ≤ U_prev j :=
        le_trans (Finset.mem_Icc.mp (C_subset nd hd)).2 (U_le_U_prev nd j hnd_lt)
      have h_cases : x > z ∨ x = z ∨ x < z := by omega
      rcases h_cases with h_gt | rfl | h_lt
      · have := B_diff (P j) (by have := P_ge_3 j; omega) x z hx hz h_gt
        have := U_prev_lt_P j; omega
      · left; exact ⟨rfl, by omega⟩
      · have := B_diff (P j) (by have := P_ge_3 j; omega) z x hz hx h_lt
        have := U_prev_lt_P j; omega

private lemma A_IsSidon : Erdos30.IsSidon A := by
  intro a ha b hb c hc d hd hsum
  rw [A, Set.mem_iUnion] at ha hb hc hd
  rcases ha with ⟨na, ha⟩; rcases hb with ⟨nb, hb⟩; rcases hc with ⟨nc, hc⟩; rcases hd with ⟨nd, hd⟩
  have h_max_eq := max_eq_of_sum_eq na nb nc nd a b c d ha hb hc hd hsum
  let j := max na nb
  have h_na_nb : na = j ∨ nb = j := by omega
  have h_nc_nd : nc = j ∨ nd = j := by omega
  rcases h_na_nb with hna | hnb
  · rcases h_nc_nd with hnc | hnd
    · exact A_IsSidon_helper na nb nc nd a b c d ha hb hc hd hsum hna (by omega) h_max_eq
    · have h_or := A_IsSidon_helper na nb nd nc a b d c ha hb hd hc
        (by omega) hna (by omega) (by omega)
      rcases h_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨h1, h2⟩
      · left; exact ⟨h1, h2⟩
  · rcases h_nc_nd with hnc | hnd
    · have h_or := A_IsSidon_helper nb na nc nd b a c d hb ha hc hd
        (by omega) (by omega) (by omega) (by omega)
      rcases h_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; exact ⟨h2, h1⟩
      · left; exact ⟨h2, h1⟩
    · have h_or := A_IsSidon_helper nb na nd nc b a d c hb ha hd hc
        (by omega) (by omega) (by omega) (by omega)
      rcases h_or with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨h2, h1⟩
      · right; exact ⟨h2, h1⟩

/-! ## 第 4 步：精确代数密度分析 `≥ 1 / 2` -/

private noncomputable def C_union (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).biUnion C

private lemma C_disjoint {i j : ℕ} (hi : i < j) : Disjoint (C i) (C j) := by
  rw [Finset.disjoint_left]; intro x hx hy
  have h1 := (Finset.mem_Icc.mp (C_subset i hx)).2
  have h2 := (Finset.mem_Icc.mp (C_subset j hy)).1
  have h3 := U_le_U_prev i j hi
  have h4 := M_eq j; omega

private lemma C_union_card (n : ℕ) : (C_union n).card = ∑ i ∈ Finset.range (n + 1), P i := by
  unfold C_union; rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ => C_card i
  · intro i _ j _ hne
    have h_lt : i < j ∨ j < i := by omega
    rcases h_lt with h1 | h2
    · exact C_disjoint h1
    · exact (C_disjoint h2).symm

private lemma C_union_card_succ (n : ℕ) :
    (C_union (n + 1)).card = (C_union n).card + P (n + 1) := by
  rw [C_union_card, Finset.sum_range_succ, ← C_union_card]

private lemma C_union_card_ge_P (n : ℕ) : P n ≤ (C_union n).card := by
  rw [C_union_card]
  exact Finset.single_le_sum (f := P) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))

private lemma C_union_card_sq_ge (n : ℕ) : 4 * (C_union n).card ^ 2 ≥ U n := by
  induction n with
  | zero =>
    have hC : (C_union 0).card = P 0 := by
      rw [C_union_card, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hP : P 0 = 3 := rfl; have hU : U 0 = 36 := rfl
    rw [hC, hP, hU]; decide
  | succ m _ =>
    have hC := C_union_card_succ m
    have hU : U (m + 1) = 4 * (P (m + 1)) ^ 2 + U m := by
      have hM := M_eq (m + 1); have hu := U_eq (m + 1); have : U_prev (m + 1) = U m := rfl; omega
    have h_pos : 1 ≤ (C_union m).card := by
      have := C_union_card_ge_P m; have := P_ge_3 m; omega
    have h_P_ge : U m ≤ P (m + 1) := by
      have := U_prev_lt_P (m + 1); have : U_prev (m + 1) = U m := rfl; omega
    nlinarith

private lemma real_density_bound (n : ℕ) :
    (1 / 2 : ℝ) ≤ ((C_union n).card : ℝ) / (U n : ℝ).sqrt := by
  have h_sq_R : (U n : ℝ) ≤ 4 * ((C_union n).card : ℝ) ^ 2 := by
    exact_mod_cast C_union_card_sq_ge n
  have hU_pos : (0 : ℝ) < (U n : ℝ) := by
    exact_mod_cast (by have := U_ge_36 n; omega : 0 < U n)
  have hU_sqrt_pos : (0 : ℝ) < (U n : ℝ).sqrt := Real.sqrt_pos.mpr hU_pos
  have h_sqrt : (U n : ℝ).sqrt ≤ 2 * ((C_union n).card : ℝ) :=
    (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
  rw [div_le_div_iff₀ (by norm_num) hU_sqrt_pos]
  linarith

private lemma density_lower_bound_eval (n : ℕ) :
    (1 / 2 : ℝ) ≤ Erdos329.sqrtPartialDensity A (U n) := by
  unfold Erdos329.sqrtPartialDensity
  have h_sub : (C_union n : Set ℕ) ⊆ A ∩ Set.Icc 1 (U n) := by
    intro x hx; constructor
    · rw [A, Set.mem_iUnion]; unfold C_union at hx
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨i, _, hx_mem⟩
      exact ⟨i, Finset.mem_coe.mpr hx_mem⟩
    · unfold C_union at hx
      rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hx) with ⟨i, hi, hx_mem⟩
      have h_le := Finset.mem_Icc.mp (C_subset i hx_mem)
      have hU_le := U_mono (by have := Finset.mem_range.mp hi; omega : i ≤ n)
      exact ⟨by omega, le_trans h_le.2 hU_le⟩
  have h_fin : (A ∩ Set.Icc 1 (U n)).Finite :=
    (Set.finite_Icc 1 (U n)).subset Set.inter_subset_right
  have h_ncard := Set.ncard_le_ncard h_sub h_fin
  rw [Set.ncard_coe_finset] at h_ncard
  have h_le_R : ((C_union n).card : ℝ) ≤ ((A ∩ Set.Icc 1 (U n)).ncard : ℝ) :=
    Nat.cast_le.mpr h_ncard
  have hU_sqrt_nonneg : (0 : ℝ) ≤ (U n : ℝ).sqrt := Real.sqrt_nonneg _
  exact le_trans (real_density_bound n) (div_le_div_of_nonneg_right h_le_R hU_sqrt_nonneg)

/-- Erdős Problem #329 (研究级定理): 存在无穷 Sidon 集 `A` 满足 `1 / 2 ≤ sidonUpperDensity A`。 -/
theorem erdos_329_lower_bound :
    ∃ (A : Set ℕ), Erdos30.IsSidon A ∧ (1 / 2 : ℝ) ≤ Erdos329.sidonUpperDensity A := by
  refine ⟨A, A_IsSidon, ?_⟩
  unfold Erdos329.sidonUpperDensity
  have hfreq : ∃ᶠ N in atTop, (1 / 2 : ℝ) ≤ Erdos329.sqrtPartialDensity A N := by
    rw [Filter.frequently_atTop]
    exact fun a => ⟨U a, U_ge_n a, density_lower_bound_eval a⟩
  have hbd : Filter.IsBoundedUnder (· ≤ ·) atTop (fun N => Erdos329.sqrtPartialDensity A N) := by
    refine ⟨3, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)⟩
    classical
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : (0 : ℝ) < (N : ℝ).sqrt := Real.sqrt_pos.mpr hN_pos
    let s : Finset ℕ := (Finset.Icc 1 N).filter (fun x => x ∈ A)
    have hs_coe : (s : Set ℕ) = A ∩ Set.Icc 1 N := by
      ext x
      simp only [s, Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Icc, Set.mem_inter_iff,
        Set.mem_Icc]
      tauto
    have hncard : (A ∩ Set.Icc 1 N).ncard = s.card := by
      rw [← hs_coe, Set.ncard_coe_finset]
    have hs_sidon : Erdos30.IsSidon (s : Set ℕ) := fun a ha b hb c hc d hd hab => by
      rw [hs_coe] at ha hb hc hd
      exact A_IsSidon a ha.1 b hb.1 c hc.1 d hd.1 hab
    have hlind := Erdos30.sidon_card_le_lindstrom N s (Finset.filter_subset _ _) hs_sidon
    unfold Erdos329.sqrtPartialDensity
    dsimp only
    rw [hncard, div_le_iff₀ hsqrt_pos]
    have h1 : (1 : ℝ) ≤ (N : ℝ).sqrt := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hN_pos)]; exact_mod_cast hN
    have h2 : (N : ℝ) ^ (4⁻¹ : ℝ) ≤ (N : ℝ).sqrt := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)
    linarith
  exact Filter.le_limsup_of_frequently_le hfreq hbd

end Erdos329Lower

#print axioms Erdos329Lower.erdos_329_lower_bound
