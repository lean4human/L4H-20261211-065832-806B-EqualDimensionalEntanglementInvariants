import PerturbedRows
import ScalarDirections

open Set
open scoped BigOperators

namespace TensorNullity

theorem scaledBase_gauge_injective {n d : ℕ} (hn : 3 ≤ n) (hbig : 4 ≤ n ∨ 3 ≤ d)
    (base : Fin n) (letter : Fin d) :
    Function.Injective ((scaledBase n d).domRestrict (Gauge base letter)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro A hz
  change scaledBase n d A.val = 0 at hz
  have hm := mem_gauge_iff.mp A.property
  obtain ⟨hs, _⟩ := scaledBase_diag_constraints hn A.val hz
  have hbase : A.val (base,letter,letter) = 0 := by
    have h := hs letter
    rwa [Finset.sum_eq_single base (fun i _ hi => hm i hi) (by simp)] at h
  apply Subtype.ext
  funext p
  rcases p with ⟨i,a,b⟩
  change A.val (i,a,b) = 0
  rcases eq_or_ne a b with rfl | hab
  · rw [scaledBase_diag_constant hn hbig A.val hz i a letter]
    rcases eq_or_ne i base with rfl | hi
    · exact hbase
    · exact hm i hi
  · exact scaledBase_offDiagonal hn A.val hz i a b hab

theorem exists_injective_perturbation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A B : E →ₗ[ℂ] F) (hA : Function.Injective A) :
    ∃ ε : ℂ, ε ≠ 0 ∧ Function.Injective (A + ε • B) := by
  let f : ℂ → E →L[ℂ] F := fun ε =>
    LinearMap.toContinuousLinearMap (A + ε • B)
  have hf_eq (ε : ℂ) : f ε =
      LinearMap.toContinuousLinearMap A + ε • LinearMap.toContinuousLinearMap B := by
    simp [f]
  have hf : Continuous f := by
    have he : f = fun ε => LinearMap.toContinuousLinearMap A +
        ε • LinearMap.toContinuousLinearMap B := funext hf_eq
    rw [he]
    exact continuous_const.add (continuous_id.smul continuous_const)
  have h0 : (0 : ℂ) ∈ f ⁻¹' {g : E →L[ℂ] F | Function.Injective g} := by
    change Function.Injective (f 0)
    simpa [hf_eq, LinearMap.coe_toContinuousLinearMap] using hA
  have hopen : IsOpen (f ⁻¹' {g : E →L[ℂ] F | Function.Injective g}) :=
    ContinuousLinearMap.isOpen_injective.preimage hf
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hopen 0 h0
  let ε : ℂ := ((r / 2 : ℝ) : ℂ)
  have hε : ε ≠ 0 := by
    dsimp [ε]
    exact_mod_cast (by positivity : 0 < r / 2).ne'
  have hmem : ε ∈ Metric.ball (0 : ℂ) r := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [ε]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hi := hball hmem
  change Function.Injective (f ε) at hi
  exact ⟨ε, hε, by simpa [f, LinearMap.coe_toContinuousLinearMap] using hi⟩

theorem joint_nullity_realized {n d : ℕ} (hn : 3 ≤ n) (hbig : 4 ≤ n ∨ 3 ≤ d)
    (base : Fin n) (letter : Fin d) :
    ∃ v : State n d, (∀ i, Module.finrank ℂ (LinearMap.ker (siteMap v i)) = 0) ∧
      Module.finrank ℂ (LinearMap.ker (jointMap v)) = d ^ n + (n - 1) - n * d ^ 2 := by
  let G := Gauge base letter
  obtain ⟨ε,hε,hinj⟩ := exists_injective_perturbation
    ((scaledBase n d).domRestrict G) ((scaledSlope n d).domRestrict G)
    (scaledBase_gauge_injective hn hbig base letter)
  let v : State n d := constantTensor + ε • farTensor
  have hv : Function.Injective ((localAction v).domRestrict G) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro A hA
    apply (injective_iff_map_eq_zero _).mp hinj
    exact scaledAction_zero hε A.val hA
  refine ⟨v, ?_, ?_⟩
  · intro i
    rw [LinearMap.ker_eq_bot.mpr (siteMap_perturbation_injective (by omega) ε i), finrank_bot]
  · have hr := LinearMap.finrank_range_of_inj hv
    rw [gauge_range, gauge_finrank, ← joint_rank_eq_action_rank] at hr
    have hk := (jointMap v).finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hk
    have hd : 1 ≤ d := by have := letter.isLt; omega
    have hnd : n ≤ n * d ^ 2 := by
      calc
        n = n * 1 := by simp
        _ ≤ n * d ^ 2 := Nat.mul_le_mul_left _ (one_le_pow₀ hd)
    omega


end TensorNullity
