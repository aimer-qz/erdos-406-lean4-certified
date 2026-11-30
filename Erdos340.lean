module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #340 经典下界形式化证明（Mian–Chowla 贪心 Sidon 序列 $N^{1/3}$ 下界）

与 Google DeepMind `FormalConjectures/ErdosProblems/340.lean` 的 `erdos_340.variants.third` 对齐：
- `greedySidon`：从 `1` 出发的贪心 Sidon 序列（Mian–Chowla 序列 `1, 2, 4, 8, 13, 21, ...`）；
- `greedySidon_strictMono`：严格递增；
- `greedySidon_isSidon`：全局值域满足 Sidon 性质；
- `erdos_340_third`：计数下界 `n^(1/3) =O[atTop] |range greedySidon ∩ [1, n]|`。
-/

public section

open Filter Asymptotics

namespace Erdos340

/-- 定义 Sidon 集的经典性质 -/
@[expose] def IsSidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- 定义引发碰撞的被禁止元素集 -/
def forbidden (A : Finset ℕ) : Finset ℕ :=
  A ∪ ((A ×ˢ (A ×ˢ A)).filter (fun p => p.1 ≤ p.2.1 + p.2.2)).image (fun p => p.2.1 + p.2.2 - p.1)

lemma subset_forbidden (A : Finset ℕ) : A ⊆ forbidden A :=
  Finset.subset_union_left

lemma forbidden_mono {A B : Finset ℕ} (hsub : A ⊆ B) : forbidden A ⊆ forbidden B := by
  unfold forbidden
  intro x hx
  rw [Finset.mem_union] at hx ⊢
  cases hx with
  | inl hA => left; exact hsub hA
  | inr hF =>
    right
    rw [Finset.mem_image] at hF ⊢
    rcases hF with ⟨p, hp, rfl⟩
    refine ⟨p, ?_, rfl⟩
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨?_, hp.2⟩
    rw [Finset.mem_product] at hp ⊢
    rcases hp.1 with ⟨hp1, hp23⟩
    rw [Finset.mem_product] at hp23 ⊢
    exact ⟨hsub hp1, hsub hp23.1, hsub hp23.2⟩

lemma forbidden_card (A : Finset ℕ) : (forbidden A).card ≤ A.card + A.card ^ 3 := by
  unfold forbidden
  let S := (A ×ˢ (A ×ˢ A)).filter (fun p => p.1 ≤ p.2.1 + p.2.2)
  change (A ∪ S.image (fun p => p.2.1 + p.2.2 - p.1)).card ≤ A.card + A.card ^ 3
  have h1 : (A ∪ S.image (fun p => p.2.1 + p.2.2 - p.1)).card ≤
      A.card + (S.image (fun p => p.2.1 + p.2.2 - p.1)).card :=
    Finset.card_union_le A _
  have h2 : S.card ≤ (A ×ˢ (A ×ˢ A)).card := Finset.card_filter_le _ _
  have h3 : (S.image (fun p => p.2.1 + p.2.2 - p.1)).card ≤ S.card := Finset.card_image_le
  have h4 : (A ×ˢ (A ×ˢ A)).card = A.card ^ 3 := by
    rw [Finset.card_product, Finset.card_product]
    ring
  omega

lemma exists_pos_not_mem (F : Finset ℕ) : ∃ x, 1 ≤ x ∧ x ∉ F := by
  use F.sup id + 1
  constructor
  · omega
  · intro h
    have hle : id (F.sup id + 1) ≤ F.sup id := Finset.le_sup h
    dsimp [id] at hle
    omega

lemma exists_pos_le_card_not_mem (F : Finset ℕ) : ∃ x, 1 ≤ x ∧ x ≤ F.card + 1 ∧ x ∉ F := by
  by_contra h
  push Not at h
  have hsub : Finset.Icc 1 (F.card + 1) ⊆ F := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    exact h x hx.1 hx.2
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Icc] at hcard
  omega

/-- 使用纯结构递归构建 Greedy Sidon 序列的基础数据对 -/
noncomputable def seqPair : ℕ → ℕ × Finset ℕ
| 0 => (1, {1})
| n + 1 =>
  let A := (seqPair n).2
  let next := Nat.find (exists_pos_not_mem (forbidden A))
  (next, insert next A)

/-- 贪心 Sidon 序列（Mian–Chowla 序列） -/
@[expose] noncomputable def greedySidon (n : ℕ) : ℕ := (seqPair n).1
noncomputable def greedySet (n : ℕ) : Finset ℕ := (seqPair n).2

lemma seqPair_pos (n : ℕ) : 1 ≤ (seqPair n).1 := by
  induction n with
  | zero => decide
  | succ n _ => exact (Nat.find_spec (exists_pos_not_mem (forbidden (seqPair n).2))).1

lemma greedy_inv (n : ℕ) : ∀ y, 1 ≤ y → y ≤ (seqPair n).1 → y ∈ forbidden (seqPair n).2 := by
  induction n with
  | zero =>
    intro y hy hle
    dsimp [seqPair] at hle ⊢
    have hy1 : y = 1 := by omega
    subst hy1
    exact subset_forbidden _ (Finset.mem_singleton_self 1)
  | succ n ih =>
    intro y hy hle
    dsimp [seqPair] at hle ⊢
    let A := (seqPair n).2
    let m := (seqPair n).1
    let x := Nat.find (exists_pos_not_mem (forbidden A))
    have hy_cases : y ≤ m ∨ (m < y ∧ y < x) ∨ y = x := by omega
    rcases hy_cases with h1 | h2 | h3
    · exact forbidden_mono (Finset.subset_insert x A) (ih y hy h1)
    · have h_not_not := Nat.find_min (exists_pos_not_mem (forbidden A)) (m := y) (by omega)
      push Not at h_not_not
      exact forbidden_mono (Finset.subset_insert x A) (h_not_not hy)
    · subst h3
      exact subset_forbidden _ (Finset.mem_insert_self x A)

lemma seqPair_strictMono (n : ℕ) : (seqPair n).1 < (seqPair (n + 1)).1 := by
  dsimp [seqPair]
  let A := (seqPair n).2
  let m := (seqPair n).1
  let x := Nat.find (exists_pos_not_mem (forbidden A))
  have h_x_not_in_F : x ∉ forbidden A := (Nat.find_spec (exists_pos_not_mem (forbidden A))).2
  have h_cases : x ≤ m ∨ m < x := by omega
  cases h_cases with
  | inl h_le =>
    have hx_pos : 1 ≤ x := (Nat.find_spec (exists_pos_not_mem (forbidden A))).1
    exact False.elim (h_x_not_in_F (greedy_inv n x hx_pos h_le))
  | inr h_lt => exact h_lt

theorem greedySidon_strictMono : StrictMono greedySidon :=
  strictMono_nat_of_lt_succ seqPair_strictMono

lemma seqPair_card (n : ℕ) : (seqPair n).2.card = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [seqPair]
    rw [Finset.card_insert_of_notMem]
    · omega
    · have h_not_F := (Nat.find_spec (exists_pos_not_mem (forbidden (seqPair n).2))).2
      intro h_in_A
      exact h_not_F (subset_forbidden (seqPair n).2 h_in_A)

lemma nextSidon_le (A : Finset ℕ) :
    Nat.find (exists_pos_not_mem (forbidden A)) ≤ (forbidden A).card + 1 := by
  rcases exists_pos_le_card_not_mem (forbidden A) with ⟨x, h1, h2, h3⟩
  have hfind : Nat.find (exists_pos_not_mem (forbidden A)) ≤ x :=
    Nat.find_min' (exists_pos_not_mem (forbidden A)) ⟨h1, h3⟩
  omega

lemma greedySidon_le (n : ℕ) : greedySidon n ≤ (n + 1) ^ 3 + n + 1 := by
  cases n with
  | zero => decide
  | succ n =>
    have hd : greedySidon (n + 1) = Nat.find (exists_pos_not_mem (forbidden (greedySet n))) := rfl
    rw [hd]
    have H := nextSidon_le (greedySet n)
    have Hcard : (greedySet n).card = n + 1 := seqPair_card n
    have Hforb := forbidden_card (greedySet n)
    rw [Hcard] at Hforb
    have hpow : (n + 1) ^ 3 ≤ (n + 1 + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega

lemma greedySidon_bound (k : ℕ) : greedySidon k ≤ 8 * (k + 1) ^ 3 := by
  have hle : greedySidon k ≤ (k + 1) ^ 3 + k + 1 := greedySidon_le k
  have hk : k + 1 ≤ (k + 1) ^ 3 := Nat.le_self_pow (by omega) (k + 1)
  omega

lemma greedySet_IsSidon_step {A : Finset ℕ} (hA : IsSidon (A : Set ℕ)) (x : ℕ)
    (h_gt : ∀ y ∈ A, y < x) (h_not : x ∉ forbidden A) :
    IsSidon ((insert x A : Finset ℕ) : Set ℕ) := by
  intro a ha b hb c hc d hd h_sum
  rw [Finset.mem_coe, Finset.mem_insert] at ha hb hc hd
  have hxx : ∀ y ∈ A, ∀ z ∈ A, x + x ≠ y + z := by
    intro y hy z hz heq
    have : y < x := h_gt y hy
    have : z < x := h_gt z hz
    omega
  have h_not_eq : ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A, x + y ≠ z + w := by
    intro y hy z hz w hw heq
    have hxy : y ≤ z + w := by omega
    have hxeq : x = z + w - y := by omega
    have h_forb : z + w - y ∈ forbidden A := by
      unfold forbidden
      apply Finset.mem_union_right
      rw [Finset.mem_image]
      refine ⟨(y, z, w), ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
      exact ⟨⟨hy, hz, hw⟩, hxy⟩
    rw [← hxeq] at h_forb
    exact h_not h_forb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb <;>
    rcases hc with rfl | hc <;> rcases hd with rfl | hd
  · left; exact ⟨rfl, rfl⟩
  · have := h_gt d hd; omega
  · have := h_gt c hc; omega
  · exact False.elim (hxx c hc d hd h_sum)
  · have := h_gt b hb; omega
  · left; exact ⟨rfl, by omega⟩
  · right; exact ⟨rfl, by omega⟩
  · exact False.elim (h_not_eq b hb c hc d hd h_sum)
  · have := h_gt a ha; omega
  · right; exact ⟨by omega, rfl⟩
  · left; exact ⟨by omega, rfl⟩
  · exact False.elim (h_not_eq a ha c hc d hd (by omega))
  · exact False.elim (hxx a ha b hb h_sum.symm)
  · exact False.elim (h_not_eq d hd a ha b hb (by omega))
  · exact False.elim (h_not_eq c hc a ha b hb (by omega))
  · exact hA a ha b hb c hc d hd h_sum

lemma mem_greedySet_le (n : ℕ) (y : ℕ) (hy : y ∈ greedySet n) : y ≤ greedySidon n := by
  induction n with
  | zero =>
    simp only [greedySet, seqPair, Finset.mem_singleton] at hy
    subst hy
    exact le_refl _
  | succ n ih =>
    simp only [greedySet, seqPair, Finset.mem_insert] at hy
    cases hy with
    | inl h => subst h; exact le_refl _
    | inr h =>
      have h1 := ih h
      have h2 : greedySidon n < greedySidon (n + 1) := seqPair_strictMono n
      omega

lemma greedySet_isSidon (n : ℕ) : IsSidon (greedySet n : Set ℕ) := by
  induction n with
  | zero =>
    intro a ha b hb c hc d hd _
    simp only [greedySet, seqPair, Finset.mem_coe, Finset.mem_singleton] at ha hb hc hd
    subst ha hb hc hd
    left; exact ⟨rfl, rfl⟩
  | succ n ih =>
    change IsSidon ((insert (Nat.find (exists_pos_not_mem (forbidden (greedySet n))))
      (greedySet n) : Finset ℕ) : Set ℕ)
    apply greedySet_IsSidon_step ih
    · intro y hy
      have h1 : y ≤ greedySidon n := mem_greedySet_le n y hy
      have h2 : greedySidon n < greedySidon (n + 1) := seqPair_strictMono n
      have h3 : greedySidon (n + 1) = Nat.find (exists_pos_not_mem (forbidden (greedySet n))) := rfl
      omega
    · exact (Nat.find_spec (exists_pos_not_mem (forbidden (greedySet n)))).2

lemma greedySidon_mem_greedySet {n N : ℕ} (h : n ≤ N) : greedySidon n ∈ greedySet N := by
  induction h with
  | refl =>
    cases n with
    | zero => exact Finset.mem_singleton_self 1
    | succ m => exact Finset.mem_insert_self _ _
  | step _ ih =>
    exact Finset.mem_insert_of_mem ih

theorem greedySidon_isSidon : IsSidon (Set.range greedySidon) := by
  intro a ha b hb c hc d hd hsum
  rw [Set.mem_range] at ha hb hc hd
  rcases ha with ⟨na, rfl⟩
  rcases hb with ⟨nb, rfl⟩
  rcases hc with ⟨nc, rfl⟩
  rcases hd with ⟨nd, rfl⟩
  let N := max na (max nb (max nc nd))
  exact greedySet_isSidon N
    _ (greedySidon_mem_greedySet (by omega : na ≤ N))
    _ (greedySidon_mem_greedySet (by omega : nb ≤ N))
    _ (greedySidon_mem_greedySet (by omega : nc ≤ N))
    _ (greedySidon_mem_greedySet (by omega : nd ≤ N)) hsum

noncomputable def A_func (n : ℕ) : ℝ := ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ)

lemma mem_greedySet_iff (k : ℕ) (x : ℕ) : x ∈ greedySet k ↔ ∃ m ≤ k, x = greedySidon m := by
  induction k with
  | zero =>
    simp only [greedySet, seqPair, Finset.mem_singleton]
    constructor
    · intro h; exact ⟨0, le_refl _, h⟩
    · rintro ⟨m, hm, rfl⟩
      have hm0 : m = 0 := by omega
      rw [hm0]; rfl
  | succ k ih =>
    simp only [greedySet, seqPair, Finset.mem_insert]
    constructor
    · rintro (rfl | h)
      · exact ⟨k + 1, le_refl _, rfl⟩
      · rcases ih.mp h with ⟨m, hm, rfl⟩
        exact ⟨m, by omega, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      have h_cases : m = k + 1 ∨ m ≤ k := by omega
      cases h_cases with
      | inl h => left; rw [h]; rfl
      | inr h => right; exact ih.mpr ⟨m, h, rfl⟩

lemma greedySet_subset_inter (k : ℕ) :
    (greedySet k : Set ℕ) ⊆ Set.range greedySidon ∩ Set.Icc 1 (8 * (k + 1) ^ 3) := by
  intro x hx
  rw [Finset.mem_coe] at hx
  rcases (mem_greedySet_iff k x).mp hx with ⟨m, hm, rfl⟩
  refine ⟨⟨m, rfl⟩, seqPair_pos m, ?_⟩
  have h1 : greedySidon m ≤ greedySidon k := greedySidon_strictMono.monotone hm
  have h2 : greedySidon k ≤ 8 * (k + 1) ^ 3 := greedySidon_bound k
  omega

lemma A_func_ge (k : ℕ) : (k + 1 : ℝ) ≤ A_func (8 * (k + 1) ^ 3) := by
  unfold A_func
  have hsub := greedySet_subset_inter k
  have hfin : (Set.range greedySidon ∩ Set.Icc 1 (8 * (k + 1) ^ 3)).Finite :=
    Set.Finite.subset (Set.finite_Icc _ _) Set.inter_subset_right
  have hcard := Set.ncard_le_ncard hsub hfin
  have heq : (greedySet k : Set ℕ).ncard = k + 1 := by
    rw [Set.ncard_coe_finset]
    exact seqPair_card k
  rw [heq] at hcard
  exact_mod_cast hcard

lemma A_func_mono {n m : ℕ} (h : n ≤ m) : A_func n ≤ A_func m := by
  unfold A_func
  have hsub : Set.range greedySidon ∩ Set.Icc 1 n ⊆ Set.range greedySidon ∩ Set.Icc 1 m := by
    intro x hx
    exact ⟨hx.1, hx.2.1, le_trans hx.2.2 h⟩
  have hfin : (Set.range greedySidon ∩ Set.Icc 1 m).Finite :=
    Set.Finite.subset (Set.finite_Icc _ _) Set.inter_subset_right
  exact_mod_cast Set.ncard_le_ncard hsub hfin

/-- 主定理（Erdős #340 经典下界）：贪心 Sidon 序列在 `[1, n]` 中的计数至少为 `Ω(n^(1/3))`。 -/
theorem erdos_340_third :
    (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) =O[Filter.atTop]
      fun n : ℕ ↦ ((Set.range greedySidon ∩ Set.Icc 1 n).ncard : ℝ) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨64, fun n hn => ?_⟩
  have hn_pos : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcube_ge : (4 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
    have h4 : (4 : ℝ) = ((64 : ℝ) ^ ((1 : ℝ) / 3)) := by
      have : (64 : ℝ) = (4 : ℝ) ^ (3 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 4)]
      norm_num
    rw [h4]
    exact Real.rpow_le_rpow (by positivity) h64 (by norm_num)
  let x : ℝ := (n : ℝ) ^ ((1 : ℝ) / 3) / 2
  have hx_ge2 : (2 : ℝ) ≤ x := by dsimp [x]; linarith
  let m : ℕ := Nat.floor x
  have hm_pos : 1 ≤ m := by
    have h1 : ((1 : ℕ) : ℝ) ≤ x := by norm_num; linarith
    exact Nat.le_floor h1
  have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hm_gt : x - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one x
    linarith
  have h8m3_real : ((8 * m ^ 3 : ℕ) : ℝ) ≤ (n : ℝ) := by
    have hm3 : (m : ℝ) ^ (3 : ℕ) ≤ x ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg m) hm_le 3
    have hx3 : 8 * x ^ (3 : ℕ) = (n : ℝ) := by
      dsimp [x]
      have hpow : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos]
        norm_num
      calc
        8 * ((n : ℝ) ^ ((1 : ℝ) / 3) / 2) ^ (3 : ℕ)
            = ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by ring
        _ = (n : ℝ) := hpow
    push_cast
    linarith
  have h8m3 : 8 * m ^ 3 ≤ n := by exact_mod_cast h8m3_real
  have hA_ge_m : (m : ℝ) ≤ A_func n := by
    have hk_eq : (m - 1) + 1 = m := by omega
    have h1 : ((m - 1 : ℕ) + 1 : ℝ) ≤ A_func (8 * ((m - 1) + 1) ^ 3) := A_func_ge (m - 1)
    rw [hk_eq] at h1
    have h1' : (m : ℝ) ≤ A_func (8 * m ^ 3) := by
      have : ((m - 1 : ℕ) + 1 : ℝ) = (m : ℝ) := by exact_mod_cast hk_eq
      linarith
    exact le_trans h1' (A_func_mono h8m3)
  have hA_nonneg : 0 ≤ A_func n := Nat.cast_nonneg _
  have h_rpow_nonneg : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_nonneg hn_pos _
  change ‖(n : ℝ) ^ ((1 : ℝ) / 3)‖ ≤ 4 * ‖A_func n‖
  rw [Real.norm_of_nonneg h_rpow_nonneg, Real.norm_of_nonneg hA_nonneg]
  dsimp [x] at hm_gt
  linarith

end Erdos340

end

#print axioms Erdos340.erdos_340_third
