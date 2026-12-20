import LocalRows

open scoped BigOperators

namespace TensorNullity

lemma jointMap_constantTensor_row {n d : ℕ} (y : State n d) (i : Fin n) (a b : Fin d) :
    jointMap constantTensor y (i,a,b) = y (Function.update (fun _ : Fin n => a) i b) := by
  classical
  rw [jointMap_apply]
  rw [Finset.sum_eq_single (fun _ : Fin n => a)]
  · simp [constantTensor_constant]
  · intro w _ hw
    by_cases ha : w i = a
    · have hnot : ¬ IsConstant w := by
        rintro ⟨c,hc⟩
        apply hw
        have hca : c = a := (congrFun hc i).symm.trans ha
        simpa [hca] using hc
      simp [ha, constantTensor, hnot]
    · simp [ha]
  · simp

theorem binary_three_joint_injective :
    Function.Injective (jointMap (constantTensor : State 3 2)) := by
  have hwords : ∀ w : Word 3 2,
      ∃ (i : Fin 3) (a b : Fin 2), w = Function.update (fun _ : Fin 3 => a) i b := by
    decide
  intro y z h
  funext w
  obtain ⟨i,a,b,rfl⟩ := hwords w
  have he := congrFun h (i,a,b)
  rwa [jointMap_constantTensor_row, jointMap_constantTensor_row] at he

theorem constantTensor_site_injective {n d : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    Function.Injective (siteMap (constantTensor : State n d) i) := by
  simpa using (siteMap_perturbation_injective (d := d) hn 0 i)

theorem binary_three_nullities :
    (∀ i, Module.finrank ℂ (LinearMap.ker (siteMap (constantTensor : State 3 2) i)) = 0) ∧
      Module.finrank ℂ (LinearMap.ker (jointMap (constantTensor : State 3 2))) = 0 := by
  constructor
  · intro i
    rw [LinearMap.ker_eq_bot.mpr (constantTensor_site_injective (by decide) i), finrank_bot]
  · rw [LinearMap.ker_eq_bot.mpr binary_three_joint_injective, finrank_bot]


end TensorNullity
