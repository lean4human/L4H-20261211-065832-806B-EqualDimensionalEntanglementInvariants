import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact ∀ (n d : ℕ) (hn : 2 ≤ n), 2 ≤ d →
    let Coordinates := Fin n → Fin d
    let State := Coordinates → ℂ
    let flat (v : State) (i : Fin n) : (Fin d → ℂ) →ₗ[ℂ] State :=
      LinearMap.pi fun (x : Coordinates) =>
        Finset.univ.sum fun (a : Fin d) =>
          v (Function.update x i a) •
            (LinearMap.proj a : (Fin d → ℂ) →ₗ[ℂ] ℂ)
    let joint (v : State) : State →ₗ[ℂ] ((Fin n × Fin d × Fin d) → ℂ) :=
      LinearMap.pi fun (row : Fin n × Fin d × Fin d) =>
        Finset.univ.sum fun (x : Coordinates) =>
          if x row.1 = row.2.1 then
            v x • (LinearMap.proj (Function.update x row.1 row.2.2) : State →ₗ[ℂ] ℂ)
          else 0
    let singleNullity (v : State) (i : Fin n) := Module.finrank ℂ (LinearMap.ker (flat v i))
    let principalNullity (v : State) :=
      if n = 2 then
        singleNullity v ⟨0, lt_of_lt_of_le (show (0 : ℕ) < 2 by decide) hn⟩
      else Module.finrank ℂ (LinearMap.ker (joint v))
    let expected := d ^ n + (n - 1) - n * d ^ 2
    (∀ v : State, expected ≤ principalNullity v) ∧
      ∃ v : State, (∀ i : Fin n, singleNullity v i = 0) ∧ principalNullity v = expected
