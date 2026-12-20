import LocalRows

open scoped BigOperators

namespace TensorNullity

noncomputable def pickDiagonal {n d : ℕ} (base : Fin n) (letter : Fin d) :
    Local n d →ₗ[ℂ] ({i : Fin n // i ≠ base} → ℂ) :=
  LinearMap.pi fun i : {i : Fin n // i ≠ base} =>
    (LinearMap.proj (i.val, letter, letter) : Local n d →ₗ[ℂ] ℂ)

noncomputable abbrev Gauge {n d : ℕ} (base : Fin n) (letter : Fin d) :=
  LinearMap.ker (pickDiagonal base letter)

theorem mem_gauge_iff {n d : ℕ} {base : Fin n} {letter : Fin d} {A : Local n d} :
    A ∈ Gauge base letter ↔ ∀ i, i ≠ base → A (i,letter,letter) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i hi
    exact congrFun h ⟨i,hi⟩
  · intro h
    funext i
    exact h i.val i.property

theorem pickDiagonal_surj {n d : ℕ} (base : Fin n) (letter : Fin d) :
    Function.Surjective (pickDiagonal base letter) := by
  intro g
  refine ⟨fun p => if h : p.1 ≠ base then g ⟨p.1,h⟩ else 0, ?_⟩
  funext i
  simp [pickDiagonal, i.property]

theorem other_sites_card {n : ℕ} (base : Fin n) :
    Fintype.card {i : Fin n // i ≠ base} = n - 1 := by
  rw [Fintype.card_subtype_compl (fun i : Fin n => i = base), Fintype.card_fin]
  let : Unique {i : Fin n // i = base} :=
    { default := ⟨base, rfl⟩, uniq := fun i => Subtype.ext i.property }
  rw [Fintype.card_unique]

theorem gauge_finrank {n d : ℕ} (base : Fin n) (letter : Fin d) :
    Module.finrank ℂ (Gauge base letter) = n * d ^ 2 - (n - 1) := by
  have h := (pickDiagonal base letter).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (pickDiagonal_surj base letter), finrank_top,
    Module.finrank_pi, other_sites_card, Module.finrank_pi] at h
  change n - 1 + Module.finrank ℂ (Gauge base letter) = Fintype.card (LocalIndex n d) at h
  simp only [LocalIndex, Fintype.card_prod, Fintype.card_fin, ← pow_two] at h
  omega

def scalarLocal {n d : ℕ} (α : Fin n → ℂ) : Local n d :=
  fun p => if p.2.1 = p.2.2 then α p.1 else 0

theorem scalarLocal_action {n d : ℕ} (v : State n d) (α : Fin n → ℂ) (w : Word n d) :
    localAction v (scalarLocal α) w = v w * ∑ i, α i := by
  rw [localAction_diagonal_only v (scalarLocal α) (fun i a b hab => by simp [scalarLocal, hab])]
  simp [scalarLocal]

noncomputable def gaugeCorrection {n d : ℕ} (base : Fin n) (letter : Fin d)
    (A : Local n d) (i : Fin n) : ℂ :=
  if i = base then -(∑ j ∈ Finset.univ.erase base, A (j,letter,letter))
  else A (i,letter,letter)

theorem sum_gaugeCorrection {n d : ℕ} (base : Fin n) (letter : Fin d) (A : Local n d) :
    (∑ i, gaugeCorrection base letter A i) = 0 := by
  classical
  have he := Finset.sum_erase_add (Finset.univ : Finset (Fin n))
    (fun i => gaugeCorrection base letter A i) (Finset.mem_univ base)
  rw [← he]
  have hsum : (∑ i ∈ Finset.univ.erase base, gaugeCorrection base letter A i) =
      ∑ i ∈ Finset.univ.erase base, A (i,letter,letter) := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [gaugeCorrection, (Finset.mem_erase.mp hi).1]
  rw [hsum]
  simp [gaugeCorrection]

theorem gauge_range {n d : ℕ} (v : State n d) (base : Fin n) (letter : Fin d) :
    LinearMap.range ((localAction v).domRestrict (Gauge base letter)) =
      LinearMap.range (localAction v) := by
  apply le_antisymm
  · intro y
    rintro ⟨A, rfl⟩
    exact ⟨A.val, rfl⟩
  · intro y
    rintro ⟨A, rfl⟩
    let α := gaugeCorrection base letter A
    have hmem : A - scalarLocal α ∈ Gauge base letter := by
      rw [mem_gauge_iff]
      intro i hi
      simp [α, gaugeCorrection, scalarLocal, hi]
    refine ⟨⟨A - scalarLocal α, hmem⟩, ?_⟩
    change (localAction v) (A - scalarLocal α) = (localAction v) A
    rw [map_sub]
    have hzero : localAction v (scalarLocal α) = 0 := by
      funext w
      simp [scalarLocal_action, α, sum_gaugeCorrection]
    simp [hzero]

theorem joint_nullity_lower {n d : ℕ} (v : State n d) (base : Fin n) (letter : Fin d) :
    d ^ n + (n - 1) - n * d ^ 2 ≤ Module.finrank ℂ (LinearMap.ker (jointMap v)) := by
  have hr := LinearMap.finrank_range_le ((localAction v).domRestrict (Gauge base letter))
  rw [gauge_range, gauge_finrank, ← joint_rank_eq_action_rank] at hr
  have h := (jointMap v).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  have hd : 1 ≤ d := by have := letter.isLt; omega
  have hnd : n ≤ n * d ^ 2 := by
    calc
      n = n * 1 := by simp
      _ ≤ n * d ^ 2 := Nat.mul_le_mul_left _ (one_le_pow₀ hd)
  omega


end TensorNullity
