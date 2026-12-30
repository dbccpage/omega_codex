import Gln.GaussianModel.Ramanujan.Lattice.ArithmeticGroup.UnitaryGroup
import Gln.GaussianModel.Ramanujan.Lattice.ArithmeticGroup.CMOrder

namespace RamanujanBound
open IsLocalRing
open scoped MatrixGroups

namespace Arith
open Lat
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] {n N : ℕ} {A B : Lat O K n}

theorem exists_balanced (e : A.level = B.level) : ∃ (g : GL (Fin n) K) (μ : Fin n → ℤ), g • std O K n = A ∧ g • diag O K μ = B ∧ ∑ i, μ i = 0 := by
  obtain ⟨g, μ, rfl, rfl⟩ := exists_adapted A B
  exact ⟨g, μ, rfl, rfl, by simpa [level_smul g (diag O K μ)] using e⟩

theorem exists_sl (e : A.level = B.level) : ∃ γ : SL(n, K), γ • A = B := by
  obtain ⟨g, μ, rfl, rfl, z⟩ := exists_balanced e
  let γ := g * torus (fun i => unifUnit O K ^ μ i) * g⁻¹
  have : γ.det = 1 := by
    have := map_prod (zpowersHom _ (unifUnit O K)) (fun i => .ofAdd (μ i)) .univ
    rw [← ofAdd_sum, z] at this
    simpa [γ, det_torus] using this.symm
  exact ⟨⟨γ, congr($this.1)⟩, (congrArg (· • g • std O K n) (Units.ext rfl : _ = γ)).trans (by simp [γ, mul_smul, diag])⟩

theorem scale_le_symm (e : A.level = B.level) (h : A.scale N ≤ B) : B.scale (n * N : ℕ) ≤ A := by
  obtain ⟨g, μ, rfl, rfl, z⟩ := exists_balanced e
  simp only [← smul_scale, ← diag_zero, scale_diag, Lat.smul_le_smul, diag_le_diag, Pi.le_def, Pi.zero_apply, add_zero] at h ⊢
  intro i
  have := Finset.single_le_sum (fun j _ => sub_nonneg.2 (h j)) (Finset.mem_univ i)
  simp [z] at this ⊢
  omega

theorem level_induction (P : Lat O K n → Prop) (step : ∀ A B, A.level = B.level → B ∈ Set.Icc (A.scale 1) (A.scale (-1)) → P A → P B)
    (e : A.level = B.level) (h : P A) : P B := by
  obtain ⟨g, μ, rfl, rfl, z⟩ := exists_balanced e
  rw [← diag_zero] at h
  cases n; · rwa [Subsingleton.elim μ 0]
  have move (ν i j) : P (g • diag O K ν) → P (g • diag O K (ν + (Pi.single i 1 - Pi.single j 1))) :=
    step _ _ (by simp [level_smul g (diag O K _), Finset.sum_add_distrib]) (by
      simp only [Set.mem_Icc, ← smul_scale, scale_diag, Lat.smul_le_smul, diag_le_diag, Pi.le_def, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      grind)
  have per (i) : Function.Periodic (fun ν => P (g • diag O K ν)) (Pi.single i 1 - Pi.single 0 1) :=
    fun ν => propext ⟨fun h => by simpa [add_assoc] using move _ 0 i h, move ν i 0⟩
  have := Finset.sum_induction (s := .univ) _ (Function.Periodic _) (fun _ _ => .add_period) (Function.periodic_with_period_zero _)
    fun i _ => (per i).zsmul (μ i)
  convert this.eq.mpr h
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, z, zero_smul, sub_zero]
  exact pi_eq_sum_univ' μ

theorem trace_mem {γ : SL(n, K)} (h : γ • A.scale N ≤ A) : unif O ^ N • γ.1.trace ∈ (algebraMap O K).range := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (GL (Fin n) K) (std O K n) A
  rw [← Lat.smul_le_smul (g := g⁻¹), inv_smul_smul, sl_smul, scale, ← mul_smul γ.toGL, ← mul_smul, ← mul_smul, smul_std_le] at h
  have : Matrix.trace _ ∈ _ := sum_mem fun i _ => h i i
  rw [Units.val_mul, Units.val_mul, Matrix.trace_units_conj'] at this
  simpa [Matrix.trace, Matrix.diagonal_pow, unifUnit, Algebra.smul_def, Finset.mul_sum, mul_comm] using this

theorem sl_smul_mem (γ : SL(n, K)) {a b} (h : B ∈ Set.Icc (A.scale a) (A.scale b)) : γ • B ∈ Set.Icc ((γ • A).scale a) ((γ • A).scale b) := by
  simpa [sl_smul, ← smul_scale]

variable [Finite (ResidueField O)] {Γ : Subgroup SL(n, K)}

theorem cocompact_level {S : Set (Lat O K n)} (fin : S.Finite) (h : ∀ g : SL(n, K), ∃ γ ∈ Γ, γ • g • std O K n ∈ S) (l : ℤ) :
    ∃ S : Finset (Lat O K n), ∀ A : Lat O K n, A.level = l → ∃ γ ∈ Γ, γ • A ∈ S := by
  by_cases! e : ∀ A : Lat O K n, A.level ≠ l; · simp [e]
  obtain ⟨B, rfl⟩ := e
  obtain ⟨a, u⟩ := exists_scale_le (std O K n) B
  obtain ⟨b, v⟩ := exists_scale_le B (std O K n)
  refine ⟨(fin.biUnion fun A _ => Set.finite_Icc (A.scale a) (A.scale (-b))).toFinset, fun A e => ?_⟩
  obtain ⟨g, rfl⟩ := exists_sl e.symm
  obtain ⟨γ, m, h⟩ := h g
  exact ⟨γ, m, (Set.Finite.mem_toFinset _).2 (Set.mem_biUnion h (sl_smul_mem γ (sl_smul_mem g ⟨u, scale_le_iff.1 v⟩)))⟩

theorem fg_of_cocompact {S : Set (Lat O K n)} (fin : S.Finite) (h : ∀ A : Lat O K n, A.level = 0 → ∃ γ ∈ Γ, γ • A ∈ S)
    (free : ∀ γ ∈ Γ, ∀ A : Lat O K n, γ • A = A → γ = 1) : Γ.FG := by
  wlog s : std O K n ∈ S
  · exact this (fin.insert (std O K n)) (by grind) free (.inl rfl)
  let X := ⋃ A ∈ S, ⋃ B ∈ S, {γ ∈ Γ | γ • B ∈ Set.Icc (A.scale 1) (A.scale (-1))}
  have mem {A B γ} (a : A ∈ S) (b : B ∈ S) (h) : γ ∈ Subgroup.closure X := Subgroup.subset_closure (Set.mem_biUnion a (Set.mem_biUnion b h))
  refine Γ.fg_iff.2 ⟨X, le_antisymm (by simp +contextual [X, Set.subset_def]) fun γ m => ?_, fin.biUnion fun A _ => fin.biUnion fun B _ =>
    .of_injOn (f := (· • B)) (fun _ h => h.2) (fun γ u δ v e => ?_) (Set.finite_Icc (A.scale 1) (A.scale (-1)))⟩
  · refine level_induction (A := std O K n) (B := γ • std O K n) (fun A => A.level = 0 → ∀ γ ∈ Γ, γ⁻¹ • A ∈ S → γ ∈ Subgroup.closure X)
      (fun A B e near ih z γ m b => ?_) (by simp) (fun _ γ m b => mem s b ⟨m, ?_⟩) (by simp) γ m (by simpa)
    · obtain ⟨δ, d, a⟩ := h A (e ▸ z)
      simpa using mul_mem (ih (e ▸ z) _ (inv_mem d) (by simpa)) (mem a b ⟨mul_mem d m, by simpa [mul_smul] using sl_smul_mem δ near⟩)
    · simpa using And.intro (scale_anti (A := std O K n) zero_le_one) (scale_anti (A := std O K n) (by decide : (-1 : ℤ) ≤ 0))
  · exact inv_mul_eq_one.1 (free _ (mul_mem (inv_mem u.1) v.1) B (by rw [mul_smul, inv_smul_eq_iff]; exact e.symm))

end Arith

theorem exists_cocompact (p : ℕ) [Fact p.Prime] (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Finite (ResidueField O)]
    [CharZero O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] [Field K] [Algebra O K] [IsFractionRing O K] (n N : ℕ) :
    ∃ Γ : Subgroup SL(n, K), Γ.FG ∧ (∀ γ ∈ Γ, ∀ i j, IsAlgebraic ℤ (γ i j)) ∧
      (∀ l : ℤ, ∃ S : Finset (Lat O K n), ∀ A : Lat O K n, A.level = l → ∃ γ ∈ Γ, γ • A ∈ S) ∧
      ∀ γ ∈ Γ, ∀ A : Lat O K n, A.scale N ≤ γ • A → γ = 1 := by
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
  obtain ⟨E⟩ := Arith.nonempty_cm p O K
  obtain ⟨M, ne, deep⟩ := E.exists_deep (n := n) (n * N + N)
  obtain ⟨S, fin, h⟩ := E.cocompact (n := n) ne
  have cover := Arith.cocompact_level fin h
  have far (γ) (m : γ ∈ E.Γ n M) (A : Lat O K n) (l : A.scale N ≤ γ • A) : γ = 1 := by
    refine deep γ m (Arith.trace_mem (A := A) ?_) (Arith.trace_mem (A := A) ?_)
    · exact Lat.smul_scale.trans_le ((Lat.scale_anti (by omega)).trans (Arith.scale_le_symm (Lat.level_sl_smul γ).symm l))
    · rw [← Lat.smul_le_smul (g := γ.toGL), ← Lat.sl_smul, smul_inv_smul]
      exact (Lat.scale_anti (by omega)).trans l
  obtain ⟨S, h⟩ := cover 0
  exact ⟨_, Arith.fg_of_cocompact S.finite_toSet h fun γ m A e => far γ m A (by simpa [e] using Lat.scale_anti (A := A) N.cast_nonneg),
    fun _ => E.algebraic, cover, far⟩

end RamanujanBound
