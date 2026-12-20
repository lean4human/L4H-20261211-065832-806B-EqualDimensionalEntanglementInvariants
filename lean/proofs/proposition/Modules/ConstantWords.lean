import Mathlib

open scoped BigOperators

namespace TensorNullity

theorem exists_outside_pair {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hc : ({i,j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    rcases Finset.card_pair_eq_one_or_two (a := i) (b := j) with h | h <;> omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨k, by simpa using hk⟩

theorem exists_two_outside_pair {n : ℕ} (hn : 4 ≤ n) (i j : Fin n) :
    ∃ k l : Fin n, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by
  obtain ⟨k, hki, hkj⟩ := exists_outside_pair (show 3 ≤ n by omega) i j
  have hc : ({i,j,k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hle : ({i,j,k} : Finset (Fin n)).card ≤ 3 := by
      calc
        _ ≤ ({j,k} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 3 := by
          rcases Finset.card_pair_eq_one_or_two (a := j) (b := k) with h | h <;> omega
    omega
  obtain ⟨l, _, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  have hl' : l ≠ i ∧ l ≠ j ∧ l ≠ k := by simpa using hl
  exact ⟨k,l,hki,hkj,hl'.1,hl'.2.1,hl'.2.2.symm⟩

def IsConstant {n d : ℕ} (w : Fin n → Fin d) : Prop := ∃ a, w = fun _ => a

def Far {n d : ℕ} (w : Fin n → Fin d) : Prop :=
  ∀ i : Fin n, ∀ b : Fin d, ¬ IsConstant (Function.update w i b)

lemma not_constant_of_ne {n d : ℕ} {w : Fin n → Fin d} {i j : Fin n}
    (h : w i ≠ w j) : ¬ IsConstant w := by
  rintro ⟨a, rfl⟩
  exact h rfl

lemma far_of_two_mismatches {n d : ℕ} {w : Fin n → Fin d}
    (h : ∀ a, ∃ i j : Fin n, i ≠ j ∧ w i ≠ a ∧ w j ≠ a) : Far w := by
  intro k b
  rintro ⟨a, ha⟩
  obtain ⟨i,j,hij,hi,hj⟩ := h a
  by_cases hik : i = k
  · have hjk : j ≠ k := by intro h; exact hij (hik.trans h.symm)
    apply hj
    simpa [Function.update_of_ne hjk] using congrFun ha j
  · apply hi
    simpa [Function.update_of_ne hik] using congrFun ha i

lemma far_double_change {n d : ℕ} (hn : 4 ≤ n) {i j : Fin n} (hij : i ≠ j)
    {a b : Fin d} (hab : a ≠ b) :
    Far (Function.update (Function.update (fun _ : Fin n => a) i b) j b) := by
  apply far_of_two_mismatches
  intro c
  by_cases hac : a = c
  · exact ⟨i,j,hij, by simp [Function.update_of_ne hij, ← hac, Ne.symm hab],
      by simp [← hac, Ne.symm hab]⟩
  · obtain ⟨k,l,hki,hkj,hli,hlj,hkl⟩ := exists_two_outside_pair hn i j
    exact ⟨k,l,hkl, by simp [Function.update_of_ne hki, Function.update_of_ne hkj, hac],
      by simp [Function.update_of_ne hli, Function.update_of_ne hlj, hac]⟩

lemma far_of_injective_three {d : ℕ} {w : Fin 3 → Fin d}
    (hw : Function.Injective w) : Far w := by
  intro i b
  rintro ⟨a, ha⟩
  obtain ⟨j,hji,_⟩ := exists_outside_pair (n := 3) (by omega) i i
  obtain ⟨k,hki,hkj⟩ := exists_outside_pair (n := 3) (by omega) i j
  have hj := congrFun ha j
  have hk := congrFun ha k
  simp only [Function.update_of_ne hji] at hj
  simp only [Function.update_of_ne hki] at hk
  exact hkj (hw (hk.trans hj.symm))

lemma update_one_change_isConstant {n d : ℕ} (hn : 3 ≤ n)
    {i j : Fin n} {a b c : Fin d} (hab : a ≠ b) :
    IsConstant (Function.update (Function.update (fun _ : Fin n => b) i a) j c) ↔
      j = i ∧ c = b := by
  constructor
  · rintro ⟨r,hr⟩
    obtain ⟨k,hki,hkj⟩ := exists_outside_pair hn i j
    have hrb : b = r := by
      simpa [Function.update_of_ne hki, Function.update_of_ne hkj] using congrFun hr k
    have hji : j = i := by
      by_contra h
      apply hab
      have he := congrFun hr i
      simpa [Function.update_of_ne (Ne.symm h), ← hrb] using he
    subst j
    exact ⟨rfl, by simpa [← hrb] using congrFun hr i⟩
  · rintro ⟨rfl,rfl⟩
    refine ⟨c, ?_⟩
    rw [Function.update_idem, Function.update_eq_self]


end TensorNullity
