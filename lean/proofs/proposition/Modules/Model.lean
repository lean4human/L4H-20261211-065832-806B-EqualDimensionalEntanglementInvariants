import Mathlib

open Matrix
open scoped BigOperators Matrix

namespace TensorNullity

abbrev Word (n d : ℕ) := Fin n → Fin d
abbrev State (n d : ℕ) := Word n d → ℂ
abbrev LocalIndex (n d : ℕ) := Fin n × Fin d × Fin d
abbrev Local (n d : ℕ) := LocalIndex n d → ℂ

noncomputable def siteMap {n d : ℕ} (v : State n d) (i : Fin n) :
    (Fin d → ℂ) →ₗ[ℂ] State n d :=
  LinearMap.pi fun x : Word n d => ∑ a : Fin d,
    v (Function.update x i a) • (LinearMap.proj a : (Fin d → ℂ) →ₗ[ℂ] ℂ)

noncomputable def jointMap {n d : ℕ} (v : State n d) : State n d →ₗ[ℂ] Local n d :=
  LinearMap.pi fun row : LocalIndex n d => ∑ x : Word n d,
    if x row.1 = row.2.1 then
      v x • (LinearMap.proj (Function.update x row.1 row.2.2) : State n d →ₗ[ℂ] ℂ)
    else 0

noncomputable def actionMatrix {n d : ℕ} (v : State n d) :
    Matrix (Word n d) (LocalIndex n d) ℂ :=
  Matrix.of fun word row =>
    if word row.1 = row.2.2 then v (Function.update word row.1 row.2.1) else 0

noncomputable def localAction {n d : ℕ} (v : State n d) : Local n d →ₗ[ℂ] State n d :=
  (actionMatrix v).mulVecLin

theorem siteMap_apply {n d : ℕ} (v : State n d) (i : Fin n)
    (a : Fin d → ℂ) (x : Word n d) :
    siteMap v i a x = ∑ b : Fin d, v (Function.update x i b) * a b := by
  simp [siteMap, smul_eq_mul]

theorem jointMap_apply {n d : ℕ} (v y : State n d) (i : Fin n) (a b : Fin d) :
    jointMap v y (i,a,b) =
      ∑ x : Word n d, if x i = a then v x * y (Function.update x i b) else 0 := by
  simp only [jointMap, LinearMap.pi_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs <;> simp [smul_eq_mul]

theorem localAction_apply {n d : ℕ} (v : State n d) (A : Local n d) (word : Word n d) :
    localAction v A word =
      ∑ i : Fin n, ∑ a : Fin d, v (Function.update word i a) * A (i,a,word i) := by
  classical
  simp only [localAction, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, actionMatrix, Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (word i)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem jointMap_matrix {n d : ℕ} (v : State n d) :
    jointMap v = (actionMatrix v)ᵀ.mulVecLin := by
  classical
  apply LinearMap.ext
  intro y
  funext row
  rcases row with ⟨i,a,b⟩
  rw [jointMap_apply]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    actionMatrix, Matrix.of_apply, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x _ => Function.update x i b) ?_ ?_ ?_ ?_
  · intro x hx
    simp
  · intro x hx x' hx' hxx'
    have ha := (Finset.mem_filter.mp hx).2
    have ha' := (Finset.mem_filter.mp hx').2
    have he := congrArg (fun w : Word n d => Function.update w i a) hxx'
    have hx₀ : Function.update x i a = x := Function.update_eq_self_iff.mpr ha.symm
    have hx₀' : Function.update x' i a = x' := Function.update_eq_self_iff.mpr ha'.symm
    simpa only [Function.update_idem, hx₀, hx₀'] using he
  · intro z hz
    have hb := (Finset.mem_filter.mp hz).2
    refine ⟨Function.update z i a, by simp, ?_⟩
    rw [Function.update_idem, ← hb, Function.update_eq_self]
  · intro x hx
    have ha := (Finset.mem_filter.mp hx).2
    rw [Function.update_idem, ← ha, Function.update_eq_self]

theorem joint_rank_eq_action_rank {n d : ℕ} (v : State n d) :
    Module.finrank ℂ (LinearMap.range (jointMap v)) =
      Module.finrank ℂ (LinearMap.range (localAction v)) := by
  rw [jointMap_matrix]
  exact Matrix.rank_transpose (actionMatrix v)


end TensorNullity
