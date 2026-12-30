import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Level
import Mathlib.Logic.Equiv.Fintype

noncomputable section
namespace RamanujanBound.Lat
open scoped MatrixGroups
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {n j : ℕ}
  {A B A' B' : Lat O K n}

def rep (A : Lat O K n) : GL (Fin n) K := (MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) A).choose

@[simp] theorem rep_smul : A.rep • std O K n = A := (MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) A).choose_spec

variable (O K) in
theorem exists_perm (σ : Equiv.Perm (Fin n)) : ∃ g : GL (Fin n) K, ∀ μ, g • diag O K (μ ∘ σ) = diag O K μ := by
  obtain ⟨g, e⟩ := (Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)).surjective
    (LinearEquiv.funCongrLeft K K σ)
  have e (x : Fin n → K) : g • x = x ∘ σ := congr($e x)
  refine ⟨g⁻¹, fun μ => ?_⟩
  ext x
  simp only [mem_smul, inv_inv, e, mem_diag]
  exact σ.forall_congr fun _ => Iff.rfl

theorem exists_sl_eq {g : GL (Fin n) K} (h : (g • A).level = A.level) (B : Lat O K n) : ∃ γ : SL(n, K), γ • A = g • A ∧ γ • B = g • B := by
  obtain rfl | pos := n.eq_zero_or_pos
  · exact ⟨1, by simp [Subsingleton.elim g 1]⟩
  obtain ⟨u, e⟩ := exists_det O g
  rw [level_smul, add_eq_right] at h
  rw [h, neg_zero, zpow_zero, mul_one] at e
  obtain ⟨k, μ, rfl, rfl⟩ := exists_adapted A B
  let t := torus fun i => ((Pi.mulSingle ⟨0, pos⟩ u⁻¹ : Fin n → Oˣ) i).map (algebraMap O K).toMonoidHom
  have d : (g * k * t * k⁻¹).det = 1 := by
    simp only [t, map_mul, det_torus, ← map_prod, Fintype.prod_pi_mulSingle', map_inv, ← e, mul_inv_cancel_comm, mul_inv_cancel]
  obtain ⟨γ, e⟩ : ∃ γ : SL(n, K), γ.toGL = g * k * t * k⁻¹ := ⟨⟨_, congrArg Units.val d⟩, Units.ext rfl⟩
  exact ⟨γ, by simp only [sl_smul, e, ← diag_zero, mul_smul, inv_smul_smul, t, torus_unit_smul, and_self]⟩

variable [Finite (IsLocalRing.ResidueField O)]

theorem mem_up_iff_exists (l : j ≤ n) :
    B ∈ up j A ↔ ∃ g : GL (Fin n) K, g • std O K n = B ∧ g • diag O K (fun i : Fin n => if i < j then 1 else 0) = A := by
  have key (μ : Fin n → ℤ) : std O K n ∈ up j (diag O K μ) ↔ (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i ≤ 1) ∧ ∑ i, μ i = j := by
    simp [-diag_zero, ← diag_zero (O := O), mem_up, scale_diag, Pi.le_def, eq_neg_add_iff_add_eq]
  have card : (Finset.univ.filter fun i : Fin n => i < j).card = j := by rw [Fin.card_filter_val_lt]; omega
  refine ⟨fun m => ?_, ?_⟩
  · obtain ⟨g, μ, rfl, rfl⟩ := exists_adapted B A
    rw [smul_mem_up, key] at m
    have e (i) : μ i = if μ i = 1 then 1 else 0 := by grind
    have s := m.2.2
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_boole, Nat.cast_inj] at s
    let f : {i : Fin n // i < j} ≃ {i // μ i = 1} := Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, s, card])
    obtain ⟨k, h⟩ := exists_perm O K f.extendSubtype
    refine ⟨g * k, by simpa [mul_smul] using h 0, ?_⟩
    rw [mul_smul, ← h μ]
    congr 3 with i
    split_ifs with p
    exacts [(f.extendSubtype_mem i p).symm, ((e _).trans (ite_eq_right (f.extendSubtype_not_mem i p))).symm]
  · rintro ⟨g, rfl, rfl⟩
    rw [smul_mem_up, key, Finset.sum_boole, card]
    grind

theorem le_of_mem_up (h : B ∈ up j A) : j ≤ n := not_lt.1 fun l => by simp [up_of_lt l] at h

theorem exists_smul_pair (h : B ∈ up j A) (h' : B' ∈ up j A') : ∃ g : GL (Fin n) K, g • A = A' ∧ g • B = B' := by
  obtain ⟨g, rfl, rfl⟩ := (mem_up_iff_exists (le_of_mem_up h)).1 h
  obtain ⟨k, rfl, rfl⟩ := (mem_up_iff_exists (le_of_mem_up h)).1 h'
  exact ⟨k * g⁻¹, by simp [mul_smul]⟩

theorem exists_sl_pair (h : B ∈ up j A) (h' : B' ∈ up j A') (e : A'.level = A.level) : ∃ γ : SL(n, K), γ • A = A' ∧ γ • B = B' := by
  obtain ⟨g, rfl, rfl⟩ := exists_smul_pair h h'
  exact exists_sl_eq e B

end RamanujanBound.Lat
