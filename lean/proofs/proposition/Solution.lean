import Target
import PerturbedRank
import SmallCases

open TensorNullity

theorem wishpool_solution : wishpool_target_prop := by
  intro n d hn hd
  dsimp only
  by_cases htwo : n = 2
  · subst n
    simp only
    have hexpected : d ^ 2 + (2 - 1) - 2 * d ^ 2 = 0 := by
      have hpos : 1 ≤ d ^ 2 := one_le_pow₀ (by omega)
      omega
    rw [hexpected]
    refine ⟨fun _ => Nat.zero_le _, constantTensor, ?_, ?_⟩
    · intro i
      change Module.finrank ℂ (LinearMap.ker (siteMap constantTensor i)) = 0
      rw [LinearMap.ker_eq_bot.mpr (constantTensor_site_injective (by omega) i), finrank_bot]
    · change Module.finrank ℂ (LinearMap.ker
        (siteMap (constantTensor : State 2 d) (0 : Fin 2))) = 0
      rw [LinearMap.ker_eq_bot.mpr (constantTensor_site_injective (by omega) _), finrank_bot]
  · simp only [ite_eq_right htwo]
    change (∀ v : State n d,
      d ^ n + (n - 1) - n * d ^ 2 ≤ Module.finrank ℂ (LinearMap.ker (jointMap v))) ∧
      ∃ v : State n d, (∀ i, Module.finrank ℂ (LinearMap.ker (siteMap v i)) = 0) ∧
        Module.finrank ℂ (LinearMap.ker (jointMap v)) = d ^ n + (n - 1) - n * d ^ 2
    let base : Fin n := ⟨0, by omega⟩
    let letter : Fin d := ⟨0, by omega⟩
    refine ⟨fun v => joint_nullity_lower v base letter, ?_⟩
    by_cases hbig : 4 ≤ n ∨ 3 ≤ d
    · exact joint_nullity_realized (by omega) hbig base letter
    · have he : n = 3 := by omega
      have hd' : d = 2 := by omega
      subst n
      subst d
      exact ⟨constantTensor, binary_three_nullities.1, by
        calc
          _ = 0 := binary_three_nullities.2
          _ = _ := by decide⟩
