import ConstantWords

open scoped BigOperators

namespace TensorNullity

lemma sum_double_change {n d : ℕ} (f : Fin n → Fin d → ℂ) {i j : Fin n} (hij : i ≠ j)
    (a b : Fin d) :
    (∑ k, f k (Function.update (Function.update (fun _ : Fin n => a) i b) j b k)) =
      (∑ k, f k a) + (f i b - f i a) + (f j b - f j a) := by
  classical
  let w : Fin n → Fin d := Function.update (Function.update (fun _ : Fin n => a) i b) j b
  have ht (k : Fin n) : f k (w k) = f k a +
      (if k = i then f i b - f i a else 0) +
      (if k = j then f j b - f j a else 0) := by
    rcases eq_or_ne k i with rfl | hki
    · simp [w, hij]
    rcases eq_or_ne k j with rfl | hkj
    · simp [w, Ne.symm hij]
    · simp [w, hki, hkj]
  change (∑ k, f k (w k)) = _
  simp_rw [ht]
  simp [Finset.sum_add_distrib]

theorem diagonal_rows_large_n {n d : ℕ} (hn : 4 ≤ n) (f : Fin n → Fin d → ℂ)
    (hc : ∀ a, (∑ i, f i a) = 0)
    (hf : ∀ w : Fin n → Fin d, Far w → (∑ i, f i (w i)) = 0) :
    ∀ i a b, f i a = f i b := by
  intro i a b
  by_cases hab : a = b
  · simp [hab]
  have hp (j k : Fin n) (hjk : j ≠ k) :
      (f j b - f j a) + (f k b - f k a) = 0 := by
    have h := hf _ (far_double_change hn hjk hab)
    rw [sum_double_change f hjk a b, hc, zero_add] at h
    exact h
  obtain ⟨j,k,hji,_,hki,_,hjk⟩ := exists_two_outside_pair hn i i
  linear_combination (hp j k hjk - hp i j hji.symm - hp i k hki.symm) / 2

private lemma injective_three_letters {d : ℕ} {a b c : Fin d} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) : Function.Injective (![a,b,c] : Fin 3 → Fin d) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [Ne.symm hab, Ne.symm hac, Ne.symm hbc]

theorem diagonal_rows_three {d : ℕ} (hd : 3 ≤ d) (f : Fin 3 → Fin d → ℂ)
    (hc : ∀ a, (∑ i, f i a) = 0)
    (hf : ∀ w : Fin 3 → Fin d, Far w → (∑ i, f i (w i)) = 0) :
    ∀ i a b, f i a = f i b := by
  intro i a b
  by_cases hab : a = b
  · simp [hab]
  obtain ⟨c,hca,hcb⟩ := exists_outside_pair hd a b
  have he (x y z : Fin d) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
      f 0 x + f 1 y + f 2 z = 0 := by
    have h := hf ![x,y,z] (far_of_injective_three (injective_three_letters hxy hxz hyz))
    simpa [Fin.sum_univ_three] using h
  have h₁ := he a b c hab hca.symm hcb.symm
  have h₂ := he b a c (Ne.symm hab) hcb.symm hca.symm
  have h₃ := he a c b hca.symm hab hcb
  have h₄ := he b c a hcb.symm (Ne.symm hab) hca
  have h₅ : f 0 a + f 1 a + f 2 a = 0 := by simpa [Fin.sum_univ_three] using hc a
  have h₆ : f 0 b + f 1 b + f 2 b = 0 := by simpa [Fin.sum_univ_three] using hc b
  have h₀ : f 0 a = f 0 b := by linear_combination (h₅ - h₆ + h₁ - h₂ + h₃ - h₄) / 3
  have h₁' : f 1 a = f 1 b := by linear_combination h₀ - h₁ + h₂
  have h₂' : f 2 a = f 2 b := by linear_combination h₀ - h₃ + h₄
  fin_cases i <;> assumption


end TensorNullity
