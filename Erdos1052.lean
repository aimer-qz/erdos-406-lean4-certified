module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #1052 核心纯理论定理形式化证明

与 Google DeepMind `FormalConjectures/ErdosProblems/1052.lean` 的定义逐字一致：
- `properUnitaryDivisors n`：`n` 的所有真酉因子（满足 `1 ≤ d < n`、`d ∣ n` 且 `d.Coprime (n / d)`）。
- `IsUnitaryPerfect n`：真酉因子之和等于 `n` 且 `0 < n`。

本文件在**零 `sorry`、零 `native_decide`、零自定义公理**的前提下，纯理论证明：
- **`even_of_isUnitaryPerfect`**：一切酉完全数必为偶数（对全体自然数成立，不依赖任何有限穷举）。

证明核心思想（初中生也能听懂的奇偶性反证法）：
1. 设全部酉因子之和为 `σ*(n) = ∑ d ∈ unitaryDivisors n, d`。若 `n` 是酉完全数，则 `σ*(n) = 2 * n`。
2. 证明 `σ*` 具有积性：若 `a.Coprime b`，则 `σ*(a * b) = σ*(a) * σ*(b)`。
3. 对素数幂 `p ^ k`（`k ≥ 1`），其酉因子仅有 `1` 和 `p ^ k`，故 `σ*(p ^ k) = 1 + p ^ k`。
4. 反证：假设 `n` 是奇数。
   - 若 `n = 1`，真酉因子和为 `0 ≠ 1`，矛盾；
   - 若 `n = p ^ k`（仅含 1 个奇素因子），则 `1 + p ^ k = 2 * p ^ k`，推出 `p ^ k = 1`，矛盾；
   - 若 `n` 至少含 2 个不同奇素因子 `p, q`，则 `n = p^a * q^b * r`（两两互素），于是
     `σ*(n) = (1 + p^a) * (1 + q^b) * σ*(r)`。因 `p, q` 均为奇数，`1 + p^a` 和 `1 + q^b`
     都是偶数，故 `4 ∣ σ*(n) = 2 * n`；但 `n` 为奇数时 `4 ∤ 2 * n`，直接矛盾！
-/

public section

namespace Erdos1052

/-- `n` 的所有真酉因子：`1 ≤ d < n`、`d ∣ n` 且 `d` 与 `n / d` 互素（与 DeepMind 官方定义逐字一致）。 -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- 酉完全数定义：真酉因子之和等于 `n` 且 `0 < n`（与 DeepMind 官方定义逐字一致）。 -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

/-- `n` 的全部酉因子（包含 `n` 本身）。 -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Icc 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- 酉因子和函数 `σ*(n)`。 -/
def unitarySigma (n : ℕ) : ℕ :=
  ∑ d ∈ unitaryDivisors n, d

lemma mem_unitaryDivisors {n d : ℕ} (hn : 0 < n) :
    d ∈ unitaryDivisors n ↔ d ∣ n ∧ d.Coprime (n / d) := by
  unfold unitaryDivisors
  simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_right_iff_imp]
  rintro ⟨hd, _⟩
  refine ⟨Nat.pos_of_dvd_of_pos hd hn, Nat.le_of_dvd hn hd⟩

lemma unitarySigma_eq_two_mul_of_isUnitaryPerfect {n : ℕ} (h : IsUnitaryPerfect n) :
    unitarySigma n = 2 * n := by
  rcases h with ⟨hsum, hn⟩
  have hmem : n ∈ unitaryDivisors n := by
    rw [mem_unitaryDivisors hn]
    refine ⟨dvd_refl n, ?_⟩
    rw [Nat.div_self hn]
    exact Nat.coprime_one_right n
  have hnotmem : n ∉ properUnitaryDivisors n := by
    simp [properUnitaryDivisors]
  have heq : unitaryDivisors n = insert n (properUnitaryDivisors n) := by
    ext d
    simp only [unitaryDivisors, properUnitaryDivisors, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, hle⟩, hd, hc⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · left; rfl
      · right; exact ⟨⟨h1, hlt⟩, hd, hc⟩
    · rintro (rfl | ⟨⟨h1, hlt⟩, hd, hc⟩)
      · exact ⟨⟨hn, le_refl d⟩, dvd_refl d, by rw [Nat.div_self hn]; exact Nat.coprime_one_right d⟩
      · exact ⟨⟨h1, le_of_lt hlt⟩, hd, hc⟩
  unfold unitarySigma
  rw [heq, Finset.sum_insert hnotmem, hsum]
  ring

/-- 素数幂 `p ^ k` 的酉因子恰好只有 `{1, p ^ k}`。 -/
lemma unitaryDivisors_prime_pow {p k : ℕ} (hp : p.Prime) :
    unitaryDivisors (p ^ k) = {1, p ^ k} := by
  have hpos : 0 < p ^ k := Nat.pow_pos hp.pos
  ext d
  rw [mem_unitaryDivisors hpos, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, hc⟩
    rw [Nat.dvd_prime_pow hp] at hd
    rcases hd with ⟨i, hi, rfl⟩
    by_cases hi0 : i = 0
    · left; simp [hi0]
    · by_cases hik : i = k
      · right; simp [hik]
      · exfalso
        have h1 : p ∣ p ^ i := dvd_pow_self p hi0
        have hdiv : p ^ k / p ^ i = p ^ (k - i) := Nat.pow_div hi hp.pos
        have h2 : p ∣ p ^ k / p ^ i := by
          rw [hdiv]
          exact dvd_pow_self p (by omega)
        have hpd : p ∣ Nat.gcd (p ^ i) (p ^ k / p ^ i) := Nat.dvd_gcd h1 h2
        rw [hc.gcd_eq_one] at hpd
        exact hp.not_dvd_one hpd
  · rintro (rfl | rfl)
    · exact ⟨one_dvd _, Nat.coprime_one_left _⟩
    · exact ⟨dvd_refl _, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right _⟩

/-- 对素数幂 `p ^ k`（`k ≥ 1`），`σ*(p ^ k) = 1 + p ^ k`。 -/
lemma unitarySigma_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    unitarySigma (p ^ k) = 1 + p ^ k := by
  unfold unitarySigma
  rw [unitaryDivisors_prime_pow hp]
  have hne : (1 : ℕ) ≠ p ^ k := by
    have : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
    omega
  rw [Finset.sum_pair hne]

/-- 核心积性定理：若 `a` 与 `b` 互素且均大于 0，则 `σ*(a * b) = σ*(a) * σ*(b)`。 -/
lemma unitarySigma_mul_of_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b) :
    unitarySigma (a * b) = unitarySigma a * unitarySigma b := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  unfold unitarySigma
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun x : ℕ × ℕ => x.1 * x.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · -- 映射到 `unitaryDivisors (a * b)`
    rintro ⟨u, v⟩ huv
    simp only [Finset.mem_product, mem_unitaryDivisors ha, mem_unitaryDivisors hb] at huv
    rcases huv with ⟨⟨hua, huc⟩, ⟨hvb, hvc⟩⟩
    rw [mem_unitaryDivisors hab]
    have huv_dvd : u * v ∣ a * b := Nat.mul_dvd_mul hua hvb
    have hdiv : a * b / (u * v) = (a / u) * (b / v) := by
      have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hua ha
      have hv0 : 0 < v := Nat.pos_of_dvd_of_pos hvb hb
      have hmul : (u * v) * ((a / u) * (b / v)) = a * b := by
        calc (u * v) * ((a / u) * (b / v))
            = (u * (a / u)) * (v * (b / v)) := by ring
          _ = a * b := by rw [Nat.mul_div_cancel' hua, Nat.mul_div_cancel' hvb]
      exact Nat.div_eq_of_eq_mul_right (Nat.mul_pos hu0 hv0) hmul.symm
    refine ⟨huv_dvd, ?_⟩
    rw [hdiv]
    have h_u_bv : u.Coprime (b / v) :=
      (hcop.coprime_dvd_left hua).coprime_dvd_right (Nat.div_dvd_of_dvd hvb)
    have h_v_au : v.Coprime (a / u) :=
      (hcop.symm.coprime_dvd_left hvb).coprime_dvd_right (Nat.div_dvd_of_dvd hua)
    exact (huc.mul_right h_u_bv).mul_left (h_v_au.mul_right hvc)
  · -- 单射性
    rintro ⟨u₁, v₁⟩ h1 ⟨u₂, v₂⟩ h2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product,
      mem_unitaryDivisors ha, mem_unitaryDivisors hb] at h1 h2
    have h1a := h1.1.1; have h1b := h1.2.1
    have h2a := h2.1.1; have h2b := h2.2.1
    have hu1_dvd : u₁ ∣ u₂ := by
      have h1_cop_v2 : u₁.Coprime v₂ := (hcop.coprime_dvd_left h1a).coprime_dvd_right h2b
      exact h1_cop_v2.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right u₁ v₁)
    have hu2_dvd : u₂ ∣ u₁ := by
      have h2_cop_v1 : u₂.Coprime v₁ := (hcop.coprime_dvd_left h2a).coprime_dvd_right h1b
      exact h2_cop_v1.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right u₂ v₂)
    have hu : u₁ = u₂ := Nat.dvd_antisymm hu1_dvd hu2_dvd
    have hu0 : 0 < u₁ := Nat.pos_of_dvd_of_pos h1a ha
    have hv : v₁ = v₂ := Nat.eq_of_mul_eq_mul_left hu0 (hu ▸ heq)
    exact Prod.ext hu hv
  · -- 满射性
    intro d hd
    rw [Finset.mem_coe, mem_unitaryDivisors hab] at hd
    rcases hd with ⟨hdab, hdcop⟩
    set u := Nat.gcd d a
    set v := Nat.gcd d b
    have hua : u ∣ a := Nat.gcd_dvd_right d a
    have hvb : v ∣ b := Nat.gcd_dvd_right d b
    have hdu : u ∣ d := Nat.gcd_dvd_left d a
    have hdv : v ∣ d := Nat.gcd_dvd_left d b
    have huv_cop : u.Coprime v := (hcop.coprime_dvd_left hua).coprime_dvd_right hvb
    have huv_dvd_d : u * v ∣ d := huv_cop.mul_dvd_of_dvd_of_dvd hdu hdv
    have hd_eq : d = u * v := by
      have hd_dvd_uv : d ∣ u * v := by
        have hdu_b : d / u ∣ b := by
          have hcop_du_a : (d / u).Coprime (a / u) :=
            Nat.coprime_div_gcd_div_gcd (Nat.pos_of_dvd_of_pos hua ha)
          have hdiv_dvd : d / u ∣ (a / u) * b := by
            have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hua ha
            have hmul : u * (d / u) ∣ u * ((a / u) * b) := by
              rw [Nat.mul_div_cancel' hdu, ← mul_assoc, Nat.mul_div_cancel' hua]
              exact hdab
            exact (Nat.mul_dvd_mul_iff_left hu0).mp hmul
          exact hcop_du_a.dvd_of_dvd_mul_left hdiv_dvd
        have hdu_v : d / u ∣ v := Nat.dvd_gcd (Nat.div_dvd_of_dvd hdu) hdu_b
        have := Nat.mul_dvd_mul_left u hdu_v
        rwa [Nat.mul_div_cancel' hdu] at this
      exact Nat.dvd_antisymm hd_dvd_uv huv_dvd_d
    have hdiv_ab : a * b / d = (a / u) * (b / v) := by
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdab hab
      have hmul : d * ((a / u) * (b / v)) = a * b := by
        calc d * ((a / u) * (b / v))
            = (u * (a / u)) * (v * (b / v)) := by rw [hd_eq]; ring
          _ = a * b := by rw [Nat.mul_div_cancel' hua, Nat.mul_div_cancel' hvb]
      exact Nat.div_eq_of_eq_mul_right hd0 hmul.symm
    rw [hdiv_ab, hd_eq] at hdcop
    have huc : u.Coprime (a / u) :=
      (hdcop.coprime_dvd_left (dvd_mul_right u v)).coprime_dvd_right (dvd_mul_right (a / u) (b / v))
    have hvc : v.Coprime (b / v) :=
      (hdcop.coprime_dvd_left (dvd_mul_left v u)).coprime_dvd_right (dvd_mul_left (b / v) (a / u))
    refine ⟨(u, v), ?_, hd_eq.symm⟩
    simp only [Finset.mem_coe, Finset.mem_product, mem_unitaryDivisors ha, mem_unitaryDivisors hb]
    exact ⟨⟨hua, huc⟩, ⟨hvb, hvc⟩⟩

lemma odd_of_dvd {a b : ℕ} (hb : Odd b) (h : a ∣ b) : Odd a := by
  rcases h with ⟨c, rfl⟩
  rcases Nat.even_or_odd a with ⟨t, rfl⟩ | ha
  · exfalso
    rcases hb with ⟨u, hu⟩
    have h2 : (t + t) * c = 2 * (t * c) := by ring
    omega
  · exact ha

/-- 若 `p` 是素数且 `p ∣ n`，将 `n` 拆成 `p ^ k * r`（`k ≥ 1` 且 `p ^ k` 与 `r` 互素）。 -/
lemma split_prime_power {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hdvd : p ∣ n) :
    ∃ (k r : ℕ), 1 ≤ k ∧ 0 < r ∧ (p ^ k).Coprime r ∧ n = p ^ k * r := by
  set k := n.factorization p
  have hk : 1 ≤ k := by
    have hne : n.factorization p ≠ 0 := by
      intro h0
      rw [Nat.factorization_eq_zero_iff] at h0
      rcases h0 with hnp | hnd | hn0
      · exact hnp hp
      · exact hnd hdvd
      · exact (Nat.ne_of_gt hn) hn0
    omega
  have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
  set r := n / p ^ k
  have hmul : n = p ^ k * r := (Nat.mul_div_cancel' hpk_dvd).symm
  have hr : 0 < r := Nat.div_pos (Nat.le_of_dvd hn hpk_dvd) (Nat.pow_pos hp.pos)
  have hnotdvd : ¬ (p ∣ r) := by
    intro hpr
    have hpk1 : p ^ (k + 1) ∣ n := by
      rw [hmul, Nat.pow_succ]
      exact Nat.mul_dvd_mul_left (p ^ k) hpr
    have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt hn)).mp hpk1
    omega
  have hcop : (p ^ k).Coprime r := (hp.coprime_iff_not_dvd.mpr hnotdvd).pow_left k
  exact ⟨k, r, hk, hr, hcop, hmul⟩

/-- **主定理（Google DeepMind `FormalConjectures/ErdosProblems/1052.lean` 同款定理）**：
一切酉完全数必为偶数。 -/
theorem even_of_isUnitaryPerfect (n : ℕ) (hn : IsUnitaryPerfect n) : Even n := by
  by_contra hnot_even
  have hodd : Odd n := Nat.not_even_iff_odd.mp hnot_even
  have hpos : 0 < n := hn.2
  have hsig : unitarySigma n = 2 * n := unitarySigma_eq_two_mul_of_isUnitaryPerfect hn
  -- 情形 1：n = 1 显然不成立
  have hne1 : n ≠ 1 := by
    rintro rfl
    have : ∑ i ∈ properUnitaryDivisors 1, i = 0 := by decide
    have h1 := hn.1
    omega
  -- 取 n 的最小素因子 p
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hne1
  have hpdvd : p ∣ n := Nat.minFac_dvd n
  have hp_odd : Odd p := odd_of_dvd hodd hpdvd
  obtain ⟨k, r, hk, hr, hcop1, hnr⟩ := split_prime_power hpos hp hpdvd
  have hr_odd : Odd r := odd_of_dvd hodd (hnr ▸ dvd_mul_left r (p ^ k))
  -- 情形 2：若 r = 1，则 n = p ^ k，从而 1 + p ^ k = 2 * p ^ k，矛盾
  by_cases hr1 : r = 1
  · rw [hr1, mul_one] at hnr
    rw [hnr, unitarySigma_prime_pow hp hk] at hsig
    have hgt : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
    omega
  -- 情形 3：r > 1，则 r 必有第二个奇素因子 q（且 q ≠ p）
  · set q := r.minFac
    have hq : q.Prime := Nat.minFac_prime hr1
    have hqdvd : q ∣ r := Nat.minFac_dvd r
    have hq_odd : Odd q := odd_of_dvd hr_odd hqdvd
    obtain ⟨m, s, hm, hs, hcop2, hrs⟩ := split_prime_power hr hq hqdvd
    have hsig_n : unitarySigma n = (1 + p ^ k) * ((1 + q ^ m) * unitarySigma s) := by
      rw [hnr, unitarySigma_mul_of_coprime (Nat.pow_pos hp.pos) hr hcop1,
        unitarySigma_prime_pow hp hk, hrs,
        unitarySigma_mul_of_coprime (Nat.pow_pos hq.pos) hs hcop2,
        unitarySigma_prime_pow hq hm]
    -- 1 + p^k 与 1 + q^m 都是偶数，故 4 ∣ unitarySigma n = 2 * n
    have h2_p : 2 ∣ (1 + p ^ k) := by
      have hpk_odd : Odd (p ^ k) := hp_odd.pow
      rcases hpk_odd with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩
    have h2_q : 2 ∣ (1 + q ^ m) := by
      have hqm_odd : Odd (q ^ m) := hq_odd.pow
      rcases hqm_odd with ⟨t, ht⟩
      exact ⟨t + 1, by omega⟩
    have h4_sig : 4 ∣ unitarySigma n := by
      rw [hsig_n]
      rcases h2_p with ⟨a, ha⟩
      rcases h2_q with ⟨b, hb⟩
      refine ⟨a * b * unitarySigma s, ?_⟩
      rw [ha, hb]
      ring
    rw [hsig] at h4_sig
    -- 但 n 是奇数，2 * n 不可能被 4 整除！
    rcases hodd with ⟨t, rfl⟩
    rcases h4_sig with ⟨u, hu⟩
    omega

end Erdos1052

end
