import Model
import ConstantWords

open scoped BigOperators

namespace TensorNullity

noncomputable def constantTensor {n d : ℕ} : State n d := by
  classical
  exact fun w => if IsConstant w then 1 else 0

noncomputable def farTensor {n d : ℕ} : State n d := by
  classical
  exact fun w => if Far w then 1 else 0

theorem constantTensor_constant {n d : ℕ} (a : Fin d) :
    constantTensor (fun _ : Fin n => a) = 1 := by
  unfold constantTensor
  exact ite_eq_left (show IsConstant (fun _ : Fin n => a) from ⟨a, rfl⟩)

lemma constantTensor_update_constant {n d : ℕ} (hn : 2 ≤ n)
    (i : Fin n) (a b : Fin d) :
    constantTensor (Function.update (fun _ : Fin n => a) i b) = if a = b then 1 else 0 := by
  unfold constantTensor
  by_cases h : a = b
  · subst b
    rw [Function.update_eq_self]
    simp [show IsConstant (fun _ : Fin n => a) from ⟨a, rfl⟩]
  · have hj : ∃ j : Fin n, j ≠ i := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
    obtain ⟨j,hj⟩ := hj
    have hne : ¬ IsConstant (Function.update (fun _ : Fin n => a) i b) := by
      apply not_constant_of_ne (i := j) (j := i)
      simpa [Function.update_of_ne hj] using h
    simp [h, hne]

lemma farTensor_update_constant {n d : ℕ} (i : Fin n) (a b : Fin d) :
    farTensor (Function.update (fun _ : Fin n => a) i b) = 0 := by
  unfold farTensor
  apply ite_eq_right
  intro h
  apply h i a
  rw [Function.update_idem, Function.update_eq_self]
  exact ⟨a, rfl⟩

theorem localAction_constant_row {n d : ℕ} (hn : 2 ≤ n) (A : Local n d) (a : Fin d) :
    localAction constantTensor A (fun _ : Fin n => a) = ∑ i, A (i,a,a) := by
  rw [localAction_apply]
  apply Finset.sum_congr rfl
  intro i _
  simp [constantTensor_update_constant hn, ite_mul]

theorem localAction_single_change {n d : ℕ} (hn : 3 ≤ n) (A : Local n d)
    (i : Fin n) (a b : Fin d) (hab : a ≠ b) :
    localAction constantTensor A (Function.update (fun _ : Fin n => b) i a) = A (i,b,a) := by
  rw [localAction_apply]
  simp only [constantTensor, update_one_change_isConstant hn hab, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem localAction_const_on_far {n d : ℕ} (A : Local n d) {w : Word n d} (hw : Far w) :
    localAction constantTensor A w = 0 := by
  simp only [localAction_apply, constantTensor]
  simp [show ∀ (i : Fin n) (a : Fin d), ¬ IsConstant (Function.update w i a) from hw]

theorem localAction_diagonal_only {n d : ℕ} (v : State n d) (A : Local n d)
    (hA : ∀ i a b, a ≠ b → A (i,a,b) = 0) (w : Word n d) :
    localAction v A w = v w * ∑ i, A (i,w i,w i) := by
  rw [localAction_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (w i)]
  · rw [Function.update_eq_self]
  · intro a _ ha
    simp [hA i a (w i) ha]
  · simp

theorem siteMap_perturbation_injective {n d : ℕ} (hn : 2 ≤ n) (ε : ℂ) (i : Fin n) :
    Function.Injective (siteMap (constantTensor + ε • farTensor : State n d) i) := by
  intro y z h
  funext a
  have hw (v : Fin d → ℂ) :
      siteMap (constantTensor + ε • farTensor : State n d) i v (fun _ : Fin n => a) = v a := by
    rw [siteMap_apply]
    simp [constantTensor_update_constant hn, farTensor_update_constant, ite_mul]
  simpa [hw] using congrFun h (fun _ : Fin n => a)


end TensorNullity
