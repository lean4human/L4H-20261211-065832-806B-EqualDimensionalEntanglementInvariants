import LocalRows
import DiagonalRows

open scoped BigOperators

namespace TensorNullity

noncomputable section

local instance {n d : ℕ} (w : Word n d) : Decidable (Far w) := Classical.propDecidable _

noncomputable def farRows (n d : ℕ) : State n d →ₗ[ℂ] State n d := by
  classical
  exact LinearMap.pi fun w : Word n d =>
    if Far w then (LinearMap.proj w : State n d →ₗ[ℂ] ℂ) else 0

noncomputable def nearRows (n d : ℕ) : State n d →ₗ[ℂ] State n d :=
  LinearMap.id - farRows n d

theorem farRows_apply {n d : ℕ} (v : State n d) (w : Word n d) :
    farRows n d v w = if Far w then v w else 0 := by
  classical
  by_cases hw : Far w <;> simp [farRows, hw]

theorem nearRows_apply {n d : ℕ} (v : State n d) (w : Word n d) :
    nearRows n d v w = if Far w then 0 else v w := by
  classical
  by_cases hw : Far w <;> simp [nearRows, farRows_apply, hw]

noncomputable def scaledBase (n d : ℕ) : Local n d →ₗ[ℂ] State n d :=
  (nearRows n d).comp (localAction constantTensor) +
    (farRows n d).comp (localAction farTensor)

noncomputable def scaledSlope (n d : ℕ) : Local n d →ₗ[ℂ] State n d :=
  (nearRows n d).comp (localAction farTensor)

theorem scaledBase_apply {n d : ℕ} (A : Local n d) (w : Word n d) :
    scaledBase n d A w =
      if Far w then localAction farTensor A w else localAction constantTensor A w := by
  classical
  by_cases hw : Far w <;> simp [scaledBase, nearRows_apply, farRows_apply, hw]

theorem scaledSlope_apply {n d : ℕ} (A : Local n d) (w : Word n d) :
    scaledSlope n d A w = if Far w then 0 else localAction farTensor A w := by
  classical
  simp [scaledSlope, nearRows_apply]

theorem localAction_perturb {n d : ℕ} (ε : ℂ) (A : Local n d) (w : Word n d) :
    localAction (constantTensor + ε • farTensor : State n d) A w =
      localAction constantTensor A w + ε * localAction farTensor A w := by
  simp only [localAction_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem scaledAction_zero {n d : ℕ} {ε : ℂ} (hε : ε ≠ 0)
    (A : Local n d) (h : localAction (constantTensor + ε • farTensor : State n d) A = 0) :
    (scaledBase n d + ε • scaledSlope n d) A = 0 := by
  funext w
  have hw := congrFun h w
  change localAction _ A w = 0 at hw
  rw [localAction_perturb] at hw
  by_cases hw' : Far w
  · simp [scaledBase_apply, scaledSlope_apply, hw']
    rw [localAction_const_on_far A hw', zero_add] at hw
    exact (mul_eq_zero.mp hw).resolve_left hε
  · simpa [scaledBase_apply, scaledSlope_apply, hw', smul_eq_mul] using hw

theorem scaledBase_offDiagonal {n d : ℕ} (hn : 3 ≤ n) (A : Local n d)
    (hzero : scaledBase n d A = 0) :
    ∀ i a b, a ≠ b → A (i,a,b) = 0 := by
  intro i a b hab
  let w : Word n d := Function.update (fun _ : Fin n => a) i b
  have hnot : ¬ Far w := by
    intro h
    exact h i a ((update_one_change_isConstant hn (Ne.symm hab)).2 ⟨rfl,rfl⟩)
  have hw := congrFun hzero w
  change scaledBase n d A w = 0 at hw
  rw [scaledBase_apply, ite_eq_right hnot] at hw
  exact (localAction_single_change hn A i b a (Ne.symm hab)).symm.trans hw

theorem scaledBase_diag_constraints {n d : ℕ} (hn : 3 ≤ n) (A : Local n d)
    (hzero : scaledBase n d A = 0) :
    (∀ a, (∑ i : Fin n, A (i,a,a)) = 0) ∧
      (∀ w : Word n d, Far w → (∑ i : Fin n, A (i,w i,w i)) = 0) := by
  constructor
  · intro a
    let w : Word n d := fun _ => a
    have hnot : ¬ Far w := by
      intro h
      let i : Fin n := ⟨0, by omega⟩
      apply h i a
      rw [show Function.update w i a = w from Function.update_eq_self i w]
      exact ⟨a,rfl⟩
    have hw := congrFun hzero w
    change scaledBase n d A w = 0 at hw
    rw [scaledBase_apply, ite_eq_right hnot] at hw
    exact (localAction_constant_row (by omega) A a).symm.trans hw
  · intro w hw
    have hh := congrFun hzero w
    change scaledBase n d A w = 0 at hh
    rw [scaledBase_apply, ite_eq_left hw,
      localAction_diagonal_only _ _ (scaledBase_offDiagonal hn A hzero)] at hh
    simpa [farTensor, hw] using hh

theorem scaledBase_diag_constant {n d : ℕ} (hn : 3 ≤ n) (hbig : 4 ≤ n ∨ 3 ≤ d)
    (A : Local n d) (hzero : scaledBase n d A = 0) :
    ∀ i a b, A (i,a,a) = A (i,b,b) := by
  obtain ⟨hc,hf⟩ := scaledBase_diag_constraints hn A hzero
  by_cases hn' : 4 ≤ n
  · exact diagonal_rows_large_n hn' (fun i a => A (i,a,a)) hc hf
  · have he : n = 3 := by omega
    subst n
    exact diagonal_rows_three (by omega) (fun i a => A (i,a,a)) hc hf


end

end TensorNullity
