module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Erdős Problem #44 贪心 Sidon 集下界形式化证明（`N ≤ |A|^3`）

与 Google DeepMind `FormalConjectures/ErdosProblems/44.lean` 的声明逐字一致：
- **`greedy_sidon_construction`**：对任意 `N ≥ 1`，存在 Sidon 子集 `A ⊆ {1, ..., N}`
  满足 `N ≤ A.card ^ 3`。

证明核心思想（极大 Sidon 集 + 单射到 `A × A × A`）：
1. 在 `{1, ..., N}` 的所有 Sidon 子集中取基数最大的一个 `A`。
2. 对任意 `x ∈ {1, ..., N}`：
   - 若 `x ∈ A`，映射到 `(x, x, x) ∈ A³`；
   - 若 `x ∉ A`，由极大性知 `insert x A` 不是 Sidon 集，故必存在 `b, c, d ∈ A` 使得
     `x + b = c + d`（且 `b ≠ c`）映射到 `(b, c, d)`，或者 `x + x = c + d` 映射到 `(c, c, d)`。
3. 容易验证该映射在 `{1, ..., N}` 上严格单射，故 `N = |{1, ..., N}| ≤ |A³| = |A|³`！
-/

public section

namespace Erdos44

/-- Sidon 集定义：集合中任意元素的两两之和唯一确定这两个无序元素。 -/
def IsSidon (A : Set ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

private lemma sidon_add_violation {A : Finset ℕ} {x : ℕ} (hA : IsSidon (A : Set ℕ)) (hx : x ∉ A)
    (hB : ¬ IsSidon ((insert x A : Finset ℕ) : Set ℕ)) :
    ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, (x + b = c + d) ∨ (x + x = c + d) := by
  dsimp [IsSidon] at hB
  push Not at hB
  rcases hB with ⟨p, hp, q, hq, r, hr, s, hs, heq, hneq1, hneq2⟩
  have hp2 : p = x ∨ p ∈ A := Finset.mem_insert.mp (Finset.mem_coe.mp hp)
  have hq2 : q = x ∨ q ∈ A := Finset.mem_insert.mp (Finset.mem_coe.mp hq)
  have hr2 : r = x ∨ r ∈ A := Finset.mem_insert.mp (Finset.mem_coe.mp hr)
  have hs2 : s = x ∨ s ∈ A := Finset.mem_insert.mp (Finset.mem_coe.mp hs)
  rcases hp2 with hpx | hpA <;> rcases hq2 with hqx | hqA <;>
  rcases hr2 with hrx | hrA <;> rcases hs2 with hsx | hsA
  · exact absurd (by omega) (hneq1 (by omega))
  · have h : x = s := by omega
    exact absurd (h ▸ hsA) hx
  · have h : x = r := by omega
    exact absurd (h ▸ hrA) hx
  · exact ⟨r, hrA, r, hrA, s, hsA, Or.inr (by omega)⟩
  · have h : x = q := by omega
    exact absurd (h ▸ hqA) hx
  · exact absurd (by omega) (hneq1 (by omega))
  · exact absurd (by omega) (hneq2 (by omega))
  · exact ⟨q, hqA, r, hrA, s, hsA, Or.inl (by omega)⟩
  · have h : x = p := by omega
    exact absurd (h ▸ hpA) hx
  · exact absurd (by omega) (hneq2 (by omega))
  · exact absurd (by omega) (hneq1 (by omega))
  · exact ⟨p, hpA, r, hrA, s, hsA, Or.inl (by omega)⟩
  · exact ⟨p, hpA, p, hpA, q, hqA, Or.inr (by omega)⟩
  · exact ⟨s, hsA, p, hpA, q, hqA, Or.inl (by omega)⟩
  · exact ⟨r, hrA, p, hpA, q, hqA, Or.inl (by omega)⟩
  · rcases hA p hpA q hqA r hrA s hsA heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact False.elim (hneq1 h1 h2)
    · exact False.elim (hneq2 h1 h2)

private def valid_triple (A : Finset ℕ) (x : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧
  ((x + t.1 = t.2.1 + t.2.2 ∧ t.1 ≠ t.2.1) ∨
    (x + x = t.2.1 + t.2.2 ∧ t.1 = t.2.1))

private lemma exists_valid_triple {A : Finset ℕ} {x : ℕ} (hx : x ∉ A)
    (hb : ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, x + b = c + d ∨ x + x = c + d) :
    ∃ t : ℕ × ℕ × ℕ, valid_triple A x t := by
  rcases hb with ⟨b, hbA, c, hcA, d, hdA, h_or⟩
  rcases h_or with h1 | h2
  · by_cases hbc : b = c
    · exfalso; rw [hbc, add_comm c d] at h1
      have : x = d := Nat.add_right_cancel h1
      exact hx (this ▸ hdA)
    · exact ⟨(b, c, d), hbA, hcA, hdA, Or.inl ⟨h1, hbc⟩⟩
  · exact ⟨(c, c, d), hcA, hcA, hdA, Or.inr ⟨h2, rfl⟩⟩

private lemma not_sidon_insert {N : ℕ} {A : Finset ℕ} {x : ℕ}
    (hA_sub : A ⊆ Finset.Icc 1 N)
    (hMax : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → IsSidon (B : Set ℕ) → B.card ≤ A.card)
    (hxN : x ∈ Finset.Icc 1 N) (hxA : x ∉ A) :
    ¬ IsSidon ((insert x A : Finset ℕ) : Set ℕ) := by
  intro hSidon
  have hSub : insert x A ⊆ Finset.Icc 1 N := Finset.insert_subset_iff.mpr ⟨hxN, hA_sub⟩
  have hCard : (insert x A).card ≤ A.card := hMax (insert x A) hSub hSidon
  rw [Finset.card_insert_of_notMem hxA] at hCard
  omega

open Classical in
private noncomputable def F {N : ℕ} (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (hA_sub : A ⊆ Finset.Icc 1 N)
    (hMax : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → IsSidon (B : Set ℕ) → B.card ≤ A.card)
    (x : ℕ) (hx : x ∈ Finset.Icc 1 N) : ℕ × ℕ × ℕ :=
  if hxA : x ∈ A then (x, x, x)
  else Classical.choose
    (exists_valid_triple hxA (sidon_add_violation hA hxA (not_sidon_insert hA_sub hMax hx hxA)))

private lemma F_spec {N : ℕ} (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (hA_sub : A ⊆ Finset.Icc 1 N)
    (hMax : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → IsSidon (B : Set ℕ) → B.card ≤ A.card)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 N) (hxA : x ∉ A) :
    valid_triple A x (F A hA hA_sub hMax x hx) := by
  simp only [F, hxA, ↓reduceDIte]
  exact Classical.choose_spec _

private lemma F_inj {N : ℕ} (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (hA_sub : A ⊆ Finset.Icc 1 N)
    (hMax : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → IsSidon (B : Set ℕ) → B.card ≤ A.card)
    {x y : ℕ} {hx : x ∈ Finset.Icc 1 N} {hy : y ∈ Finset.Icc 1 N}
    (hEq : F A hA hA_sub hMax x hx = F A hA hA_sub hMax y hy) : x = y := by
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · simp only [F, hxA, hyA, ↓reduceDIte] at hEq
    injection hEq
  · exfalso
    have h_spec := F_spec A hA hA_sub hMax hy hyA
    rw [← hEq] at h_spec
    simp only [F, hxA, ↓reduceDIte] at h_spec
    rcases h_spec with ⟨_, _, _, h_or⟩
    rcases h_or with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 rfl
    · simp only at h1
      have : y = x := by omega
      exact hyA (this ▸ hxA)
  · exfalso
    have h_spec := F_spec A hA hA_sub hMax hx hxA
    rw [hEq] at h_spec
    simp only [F, hyA, ↓reduceDIte] at h_spec
    rcases h_spec with ⟨_, _, _, h_or⟩
    rcases h_or with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 rfl
    · simp only at h1
      have : x = y := by omega
      exact hxA (this ▸ hyA)
  · have h_spec_x := F_spec A hA hA_sub hMax hx hxA
    have h_spec_y := F_spec A hA hA_sub hMax hy hyA
    rw [hEq] at h_spec_x
    rcases h_spec_x with ⟨_, _, _, h_or_x⟩
    rcases h_spec_y with ⟨_, _, _, h_or_y⟩
    rcases h_or_x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases h_or_y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · omega
    · exfalso; exact hx2 hy2
    · exfalso; exact hy2 hx2
    · omega

private noncomputable def F_total {N : ℕ} (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (hA_sub : A ⊆ Finset.Icc 1 N)
    (hMax : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → IsSidon (B : Set ℕ) → B.card ≤ A.card)
    (x : ℕ) : ℕ × ℕ × ℕ :=
  if hx : x ∈ Finset.Icc 1 N then F A hA hA_sub hMax x hx else (0, 0, 0)

private lemma F_total_injOn {N : ℕ} (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (hA_sub : A ⊆ Finset.Icc 1 N)
    (hMax : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → IsSidon (B : Set ℕ) → B.card ≤ A.card) :
    Set.InjOn (F_total A hA hA_sub hMax) (Finset.Icc 1 N) := by
  intro x hx y hy hEq
  have hx' : x ∈ Finset.Icc 1 N := Finset.mem_coe.mp hx
  have hy' : y ∈ Finset.Icc 1 N := Finset.mem_coe.mp hy
  simp only [F_total, hx', hy', ↓reduceDIte] at hEq
  exact F_inj A hA hA_sub hMax hEq

private lemma F_total_mem {N : ℕ} (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (hA_sub : A ⊆ Finset.Icc 1 N)
    (hMax : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → IsSidon (B : Set ℕ) → B.card ≤ A.card)
    {x : ℕ} (hx : x ∈ Finset.Icc 1 N) :
    F_total A hA hA_sub hMax x ∈ A ×ˢ (A ×ˢ A) := by
  simp only [F_total, hx, ↓reduceDIte]
  by_cases hxA : x ∈ A
  · simp [F, hxA]
  · have h_spec := F_spec A hA hA_sub hMax hx hxA
    rcases h_spec with ⟨h1, h2, h3, _⟩
    simp only [Finset.mem_product]
    exact ⟨h1, h2, h3⟩

/-- Erdős Problem #44 (贪心 Sidon 集构造): 对任意 `N ≥ 1`，存在 Sidon 集 `A ⊆ {1, ..., N}` 满足 `N ≤ |A|^3`。 -/
theorem greedy_sidon_construction (N : ℕ) (hN : 1 ≤ N) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ) ∧ N ≤ A.card ^ 3 := by
  classical
  let S : Finset (Finset ℕ) := (Finset.Icc 1 N).powerset.filter (fun A => IsSidon (A : Set ℕ))
  have hS_ne : S.Nonempty := by
    refine ⟨{1}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx, Finset.mem_Icc]
      omega
    · intro a ha b hb c hc d hd _
      rw [Finset.mem_coe, Finset.mem_singleton] at ha hb hc hd
      omega
  obtain ⟨A, hA_mem, hMax⟩ := Finset.exists_max_image S Finset.card hS_ne
  rcases Finset.mem_filter.mp hA_mem with ⟨hA_pow, hA_sidon⟩
  have hA_sub : A ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp hA_pow
  have hMax2 : ∀ B : Finset ℕ, B ⊆ Finset.Icc 1 N → IsSidon (B : Set ℕ) → B.card ≤ A.card := by
    intro B hB_sub hB_sidon
    exact hMax B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB_sub, hB_sidon⟩)
  refine ⟨A, hA_sub, hA_sidon, ?_⟩
  have h_inj := F_total_injOn A hA_sidon hA_sub hMax2
  have h_mem : ∀ x ∈ Finset.Icc 1 N, F_total A hA_sidon hA_sub hMax2 x ∈ A ×ˢ (A ×ˢ A) :=
    fun x hx => F_total_mem A hA_sidon hA_sub hMax2 hx
  have h_le := Finset.card_le_card_of_injOn (F_total A hA_sidon hA_sub hMax2) h_mem h_inj
  have h_card_Icc : (Finset.Icc 1 N).card = N := by
    rw [Nat.card_Icc]
    omega
  have h_card_prod : (A ×ˢ (A ×ˢ A)).card = A.card ^ 3 := by
    rw [Finset.card_product, Finset.card_product]
    ring
  rw [h_card_Icc, h_card_prod] at h_le
  exact h_le

end Erdos44

#print axioms Erdos44.greedy_sidon_construction
