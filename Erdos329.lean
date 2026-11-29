module

public import Erdos30
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Erdős Problem #329 核心研究级定理形式化证明（Erdős–Turán 1941 年上界）

与 Google DeepMind `FormalConjectures/ErdosProblems/329.lean` 的定义与声明逐字一致：
- `sqrtPartialDensity A N`：`|(A ∩ [1, N])| / √N`；
- `sidonUpperDensity A`：`limsup_{N → ∞} (|(A ∩ [1, N])| / √N)`。

本文件在**零 `sorry`、零 `native_decide`、零自定义公理**的前提下，纯理论证明：
- **`erdos_329_turan_1941`**：对任意 Sidon 集 `A ⊆ ℕ`，其归一化上密度不超过 `1`
  （`sidonUpperDensity A ≤ 1`）。

证明核心思想（与 `Erdos30.lean` 梦幻联动）：
1. 对任意 `N ≥ 1`，将有限交集 `A ∩ {1, ..., N}` 封装为 `Finset ℕ`，它是 `{1, ..., N}` 的 Sidon 子集。
2. 直接调用 `Erdos30.sidon_card_le_lindstrom`，得到
   `|(A ∩ [1, N])| ≤ √N + N^(1/4) + 1`。
3. 两边同除以 `√N > 0`，得到对一切 `N ≥ 1`：
   `sqrtPartialDensity A N ≤ 1 + (N : ℝ)^(-(4⁻¹ : ℝ)) + (N : ℝ)^(-(2⁻¹ : ℝ))`。
4. 当 `N → ∞` 时，右边严格收敛于 `1 + 0 + 0 = 1`。
   由上极限保序性立刻得出 `sidonUpperDensity A ≤ 1`！
-/

public section

open Filter

namespace Erdos329

/-- The partial density of a Sidon set `A` up to `N`, normalized by dividing by `√N`. -/
@[expose] noncomputable def sqrtPartialDensity (A : Set ℕ) (N : ℕ) : ℝ :=
  ((A ∩ Set.Icc 1 N).ncard : ℝ) / (N : ℝ).sqrt

/-- The upper density of a Sidon set `A`, normalized by `√N`. -/
@[expose] noncomputable def sidonUpperDensity (A : Set ℕ) : ℝ :=
  limsup (fun N => sqrtPartialDensity A N) atTop

/-- Erdős and Turán (1941): 任意 Sidon 集的归一化上密度不超过 `1`。 -/
theorem erdos_329_turan_1941 (A : Set ℕ) (hA : Erdos30.IsSidon A) :
    sidonUpperDensity A ≤ 1 := by
  classical
  -- 对一切 `N ≥ 1`，构造上界函数 `g N = 1 + N^(-1/4) + N^(-1/2)`
  let g : ℕ → ℝ := fun N => 1 + (N : ℝ) ^ (-(4⁻¹ : ℝ)) + (N : ℝ) ^ (-(2⁻¹ : ℝ))
  have hle_g : ∀ᶠ N in atTop, sqrtPartialDensity A N ≤ g N := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun N hN => ?_⟩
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
    have hs_sub : s ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
    have hs_sidon : Erdos30.IsSidon (s : Set ℕ) := by
      intro a ha b hb c hc d hd hab
      rw [hs_coe] at ha hb hc hd
      exact hA a ha.1 b hb.1 c hc.1 d hd.1 hab
    have hlind := Erdos30.sidon_card_le_lindstrom N s hs_sub hs_sidon
    dsimp [sqrtPartialDensity, g]
    rw [hncard, div_le_iff₀ hsqrt_pos]
    have hsqrt_rpow : (N : ℝ).sqrt = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
    have hterm1 : (N : ℝ) ^ (-(4⁻¹ : ℝ)) * (N : ℝ).sqrt = (N : ℝ) ^ (4⁻¹ : ℝ) := by
      rw [hsqrt_rpow, ← Real.rpow_add hN_pos]
      norm_num
    have hterm2 : (N : ℝ) ^ (-(2⁻¹ : ℝ)) * (N : ℝ).sqrt = 1 := by
      rw [hsqrt_rpow, ← Real.rpow_add hN_pos]
      norm_num
    nlinarith
  have hg_tendsto : Tendsto g atTop (nhds 1) := by
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(4⁻¹ : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4⁻¹)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(2⁻¹ : ℝ))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2⁻¹)).comp tendsto_natCast_atTop_atTop
    have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).add h1).add h2
    simpa [g] using hsum
  have hle_lim : sidonUpperDensity A ≤ limsup g atTop := by
    dsimp [sidonUpperDensity]
    have hbd_ge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun N => sqrtPartialDensity A N) := by
      refine ⟨0, Filter.eventually_map.mpr (Filter.eventually_atTop.mpr ⟨0, fun N _ => ?_⟩)⟩
      dsimp [sqrtPartialDensity]
      positivity
    exact Filter.limsup_le_limsup hle_g hbd_ge.isCoboundedUnder_le hg_tendsto.isBoundedUnder_le
  rw [hg_tendsto.limsup_eq] at hle_lim
  exact hle_lim

end Erdos329

#print axioms Erdos329.erdos_329_turan_1941
