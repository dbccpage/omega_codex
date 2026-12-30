import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Matrix

namespace HomologyLatticeEndomorphisms
section homs
variable {K : Type} [Field K] {A B : AbelianVariety K}

lemma comm (A : AbelianVariety K) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

lemma hom_one : IsMonHom (1 : A.X ⟶ B.X) := by
  rw [Hom.one_def]; infer_instance

lemma hom_mul {φ ψ : A.X ⟶ B.X} (h : IsMonHom φ) (h' : IsMonHom ψ) : IsMonHom (φ * ψ) := by
  have := comm B
  rw [Hom.mul_def]; infer_instance

lemma hom_inv {φ : A.X ⟶ B.X} (h : IsMonHom φ) : IsMonHom φ⁻¹ := by
  have := comm B
  infer_instance

lemma hom_pow {φ : A.X ⟶ B.X} (h : IsMonHom φ) (n : ℕ) : IsMonHom (φ ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hom_one
  | succ n ih => rw [pow_succ]; exact hom_mul ih h

lemma hom_comp {C : AbelianVariety K} {φ : A.X ⟶ B.X} {ψ : B.X ⟶ C.X} (h : IsMonHom φ) (h' : IsMonHom ψ) : IsMonHom (φ ≫ ψ) :=
  inferInstance

lemma hom_id : IsMonHom (𝟙 A.X) := inferInstance
end homs

section tate
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety K}

lemma induces_unique (hc : St_coordinates) (hi : St_induced) {n : ℕ} {ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])}
    (S : TateModule A ρ) {φ : A.X ⟶ A.X} (h : IsMonHom φ) {f f' : (Fin n → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (Fin n → ℚ_[ℓ])}
    (hf : S.Induces S φ f) (hf' : S.Induces S φ f') : f = f' := by
  obtain ⟨T, e, he, -⟩ := (hc K ℓ A).2 _ ρ S
  have key : ∀ u : (Fin n → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] (Fin n → ℚ_[ℓ]), S.Induces S φ u →
      T.Induces T φ (LinearMap.toMatrix' (e.toLinearMap ∘ₗ u ∘ₗ e.symm.toLinearMap)) := by
    intro u hu x
    obtain ⟨a, rfl⟩ := e.surjective x
    rw [LinearMap.toMatrix'_mulVec, ← he, hu a, he]
    simp
  have h1 := (hi K ℓ A A T T φ h).1.unique (key f hf) (key f' hf')
  have h2 := LinearMap.toMatrix'.injective h1
  refine LinearMap.ext fun a => ?_
  have h3 := LinearMap.congr_fun h2 (e a)
  simpa using h3

lemma cast_inj {n : ℕ} {M M' : Matrix (Fin n) (Fin n) ℤ}
    (h : Matrix.toLin' (M.map (Int.cast : ℤ → ℚ_[ℓ])) = Matrix.toLin' (M'.map Int.cast)) : M = M' :=
  Matrix.map_injective Int.cast_injective (Matrix.toLin'.injective h)

lemma compare (hc : St_coordinates) (hi : St_induced) {n : ℕ} {ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])}
    (S : TateModule A ρ) (T : Tate ℓ A) : ∃ e : (Fin n → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (Fin T.N → ℚ_[ℓ]),
      (∀ a, T.p (.ofAdd (e a)) = S.point a) ∧ ∀ σ a, e (ρ σ a) = (T.ρ σ).val *ᵥ e a := by
  obtain ⟨T₀, e₀, he, hg⟩ := (hc K ℓ A).2 _ ρ S
  obtain ⟨⟨M, hM, -⟩, hMg, -⟩ := hi K ℓ A A T₀ T (𝟙 _) hom_id
  obtain ⟨M', hM', -⟩ := (hi K ℓ A A T T₀ (𝟙 _) hom_id).1
  have one : ∀ U : Tate ℓ A, U.Induces U (𝟙 _) 1 := fun U x => by simp
  have h1 : M * M' = 1 := by
    refine (hi K ℓ A A T T (𝟙 _) hom_id).1.unique (fun x => ?_) (one T)
    rw [← Matrix.mulVec_mulVec, hM, hM', Category.comp_id]
  have h2 : M' * M = 1 := by
    refine (hi K ℓ A A T₀ T₀ (𝟙 _) hom_id).1.unique (fun x => ?_) (one T₀)
    rw [← Matrix.mulVec_mulVec, hM', hM, Category.comp_id]
  refine ⟨e₀.trans (Matrix.toLin'OfInv h2 h1), fun a => ?_, fun σ a => ?_⟩
  · change T.p (.ofAdd (M *ᵥ e₀ a)) = _
    rw [hM, Category.comp_id, he]
  · change M *ᵥ e₀ (ρ σ a) = (T.ρ σ).val *ᵥ (M *ᵥ e₀ a)
    rw [hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hMg M hM]

omit [NumberField K] in
lemma continuous_of {n : ℕ} {ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])} (hρ : IsContinuous ρ) {N : ℕ}
    (R : GaloisGroup K →* GL (Fin N) ℚ_[ℓ]) (e : (Fin n → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (Fin N → ℚ_[ℓ]))
    (he : ∀ σ a, e (ρ σ a) = (R σ).val *ᵥ e a) : Continuous R := by
  have h1 : Continuous fun σ => (R σ).val := by
    refine continuous_matrix fun i j => ?_
    have := hρ (e.symm (Pi.single j 1)) (LinearMap.proj i ∘ₗ e.toLinearMap)
    refine this.congr fun σ => ?_
    simp [he]
  refine Units.continuous_iff.2 ⟨h1, ?_⟩
  refine (h1.comp continuous_inv).congr fun σ => ?_
  simp
end tate
end HomologyLatticeEndomorphisms

open HomologyLatticeEndomorphisms in
theorem lattice (hP : CitedAbelianVarietyFacts) (hC : ClassicalFacts) (hc : St_coordinates) (hi : St_induced) : St_lattice := by
  intro K _ _ A
  obtain ⟨g, r, hdim, hT⟩ := (hP K A).homology
  obtain ⟨ρ, S, -, hS⟩ := hT 2
  refine ⟨⟨g, r, hdim, fun φ ψ h h' hr => ?_, fun φ ψ h h' => ?_, fun φ ψ h h' => ?_, ?_, fun ℓ _ => ?_⟩⟩
  · rw [← mul_inv_eq_one]
    refine (hC K).torsion A A 2 _ Nat.prime_two (hom_mul h (hom_inv h')) fun y hy => ?_
    obtain ⟨a, rfl⟩ := (S.range y).2 hy
    rw [MonObj.comp_mul, GrpObj.comp_inv, hS φ h a, hS ψ h' a, hr, mul_inv_cancel]
  · apply cast_inj (ℓ := 2)
    refine induces_unique hc hi S (hom_mul h h') (hS _ (hom_mul h h')) fun a => ?_
    rw [MonObj.comp_mul, hS φ h a, hS ψ h' a, ← S.point_add, Matrix.map_add _ Int.cast_add, map_add, LinearMap.add_apply]
  · apply cast_inj (ℓ := 2)
    refine induces_unique hc hi S (hom_comp h h') (hS _ (hom_comp h h')) fun a => ?_
    have := Matrix.map_mul (L := r ψ) (M := r φ) (f := Int.castRingHom ℚ_[2])
    simp only [Int.coe_castRingHom] at this
    rw [← Category.assoc, hS φ h a, hS ψ h', this, Matrix.toLin'_mul, LinearMap.comp_apply]
  · apply cast_inj (ℓ := 2)
    refine induces_unique hc hi S hom_id (hS _ hom_id) fun a => ?_
    rw [Category.comp_id, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.toLin'_one, LinearMap.id_apply]
  · obtain ⟨ρ', S', hρ', hS'⟩ := hT ℓ
    refine ⟨⟨((hc K ℓ A).2 _ ρ' S').choose⟩, fun T => ?_⟩
    obtain ⟨e, he, hg⟩ := compare hc hi S' T
    refine ⟨continuous_of hρ' T.ρ e hg, e, fun φ h x => ?_⟩
    rw [he, he, hS' φ h x, Matrix.toLin'_apply]

namespace HomologyLatticeEndomorphisms
section ends
variable {K : Type} [Field K] {A : AbelianVariety K} (Λ : HomologyLattice A)

lemma r_one : Λ.r 1 = 0 := by
  have h := Λ.add 1 1 hom_one hom_one
  rw [_root_.mul_one] at h
  exact left_eq_add.1 h

lemma r_inv {φ : A.X ⟶ A.X} (h : IsMonHom φ) : Λ.r φ⁻¹ = -Λ.r φ := by
  have h' := Λ.add φ φ⁻¹ h (hom_inv h)
  rw [mul_inv_cancel, r_one] at h'
  exact (neg_eq_of_add_eq_zero_right h'.symm).symm

lemma r_pow {φ : A.X ⟶ A.X} (h : IsMonHom φ) (n : ℕ) : Λ.r (φ ^ n) = n • Λ.r φ := by
  induction n with
  | zero => rw [pow_zero, r_one, zero_smul]
  | succ n ih => rw [pow_succ, Λ.add _ _ (hom_pow h n) h, ih, succ_nsmul]

def order : Subring (Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℤ) where
  carrier := {M | ∃ φ, IsMonHom φ ∧ Λ.r φ = M}
  mul_mem' := by
    rintro _ _ ⟨φ, h, rfl⟩ ⟨ψ, h', rfl⟩
    exact ⟨ψ ≫ φ, hom_comp h' h, Λ.comp _ _ h' h⟩
  one_mem' := ⟨𝟙 _, hom_id, Λ.one⟩
  add_mem' := by
    rintro _ _ ⟨φ, h, rfl⟩ ⟨ψ, h', rfl⟩
    exact ⟨φ * ψ, hom_mul h h', Λ.add _ _ h h'⟩
  zero_mem' := ⟨1, hom_one, r_one Λ⟩
  neg_mem' := by
    rintro _ ⟨φ, h, rfl⟩
    exact ⟨φ⁻¹, hom_inv h, r_inv Λ h⟩

abbrev intMatrixToRat (n : ℕ) : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ := (Int.castRingHom ℚ).mapMatrix

lemma toQ_injective (n : ℕ) : Function.Injective (intMatrixToRat n) := fun _ _ h => Matrix.map_injective Int.cast_injective h

lemma mem_D_of {φ : A.X ⟶ A.X} (h : IsMonHom φ) : intMatrixToRat _ (Λ.r φ) ∈ Λ.D := Algebra.subset_adjoin ⟨φ, h, rfl⟩

lemma mem_D_of_smul {x} {m : ℕ} (hm : 0 < m) (h : m • x ∈ Λ.D) : x ∈ Λ.D := by
  have h' := Λ.D.smul_mem h (m : ℚ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul] at h'

lemma exists_of_mem_D {x} (hx : x ∈ Λ.D) : ∃ m : ℕ, 0 < m ∧ ∃ M ∈ order Λ, m • x = intMatrixToRat _ M := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨φ, h, rfl⟩ := hx
    exact ⟨1, one_pos, _, ⟨φ, h, rfl⟩, one_smul _ _⟩
  | algebraMap q =>
    refine ⟨q.den, q.den_pos, q.num, intCast_mem _ _, ?_⟩
    rw [map_intCast, ← map_nsmul, nsmul_eq_mul, Rat.den_mul_eq_num, map_intCast]
  | add x y _ _ hx hy =>
    obtain ⟨m, hm, M, hM, h⟩ := hx
    obtain ⟨n, hn, N, hN, h'⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, n • M + m • N, add_mem (nsmul_mem hM _) (nsmul_mem hN _), ?_⟩
    rw [map_add, map_nsmul, map_nsmul, ← h, ← h', smul_add, smul_smul, smul_smul, mul_comm n m]
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm, M, hM, h⟩ := hx
    obtain ⟨n, hn, N, hN, h'⟩ := hy
    refine ⟨m * n, Nat.mul_pos hm hn, M * N, mul_mem hM hN, ?_⟩
    rw [map_mul, ← h, ← h', smul_mul_smul_comm]

lemma mem_D_iff (x) : x ∈ Λ.D ↔ ∃ (m : ℕ) (φ : A.X ⟶ A.X), 0 < m ∧ IsMonHom φ ∧ m • x = (Λ.r φ).map Int.cast := by
  constructor
  · intro hx
    obtain ⟨m, hm, _, ⟨φ, h, rfl⟩, h'⟩ := exists_of_mem_D Λ hx
    exact ⟨m, φ, hm, h, h'⟩
  · rintro ⟨m, φ, hm, h, h'⟩
    exact mem_D_of_smul Λ hm (h' ▸ mem_D_of Λ h)

include Λ in
lemma exists_endRank : ∃ N, A.EndRank N := by
  let L : Submodule ℤ (Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℤ) := AddSubgroup.toIntSubmodule (order Λ).toAddSubgroup
  let e := (Module.finBasis ℤ L).equivFun.symm
  have hx : ∀ x, ∃ φ, IsMonHom φ ∧ Λ.r φ = (e x).1 := fun x => (e x).2
  choose b hb hr using hx
  refine ⟨_, MonoidHom.mk' (fun x => b x.toAdd) fun x y => ?_, fun x y h => ?_, fun f => ⟨?_, fun h => ?_⟩⟩
  · refine Λ.inj _ _ (hb _) (hom_mul (hb _) (hb _)) ?_
    rw [Λ.add _ _ (hb _) (hb _), hr, hr, hr, toAdd_mul, map_add, Submodule.coe_add]
  · have h' : Λ.r (b x.toAdd) = Λ.r (b y.toAdd) := congrArg Λ.r h
    rw [hr, hr] at h'
    exact Multiplicative.toAdd.injective (e.injective (Subtype.ext h'))
  · rintro ⟨x, rfl⟩
    exact hb _
  · refine ⟨.ofAdd (e.symm ⟨Λ.r f, f, h, rfl⟩), Λ.inj _ _ (hb _) h ?_⟩
    change Λ.r (b (e.symm _)) = _
    rw [hr, e.apply_symm_apply]

lemma eq_finrank {N : ℕ} (h : A.EndRank N) : N = Module.finrank ℚ Λ.D := by
  obtain ⟨b, hinj, hb⟩ := h
  have hh : ∀ x, IsMonHom (b x) := fun x => (hb _).1 ⟨x, rfl⟩
  let f₀ : (Fin N → ℤ) →+ Matrix (Fin (2 * Λ.g)) (Fin (2 * Λ.g)) ℚ :=
    AddMonoidHom.mk' (fun x => intMatrixToRat _ (Λ.r (b (.ofAdd x)))) fun x y => by
      rw [ofAdd_add, map_mul, Λ.add _ _ (hh _) (hh _), map_add]
  let f := f₀.toIntLinearMap
  have hf : ∀ x, f x = intMatrixToRat _ (Λ.r (b (.ofAdd x))) := fun _ => rfl
  have finj : Function.Injective f := fun x y hxy =>
    Multiplicative.ofAdd.injective (hinj (Λ.inj _ _ (hh _) (hh _) (toQ_injective _ hxy)))
  have li : LinearIndependent ℤ (f ∘ Pi.basisFun ℤ (Fin N)) :=
    (Pi.basisFun ℤ (Fin N)).linearIndependent.map' f (LinearMap.ker_eq_bot.2 finj)
  have li' : LinearIndependent ℚ (f ∘ Pi.basisFun ℤ (Fin N)) := (LinearIndependent.iff_fractionRing ℤ ℚ).1 li
  have sp : Submodule.span ℚ (Set.range (f ∘ Pi.basisFun ℤ (Fin N))) = Λ.D.toSubmodule := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact mem_D_of Λ (hh _)
    · intro x hx
      obtain ⟨m, hm, _, ⟨φ, h, rfl⟩, h'⟩ := exists_of_mem_D Λ hx
      obtain ⟨y, rfl⟩ := (hb φ).2 h
      have h1 : f y.toAdd ∈ Submodule.span ℚ (Set.range (f ∘ Pi.basisFun ℤ (Fin N))) := by
        rw [← (Pi.basisFun ℤ (Fin N)).sum_repr y.toAdd, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_zsmul]
        exact zsmul_mem (Submodule.subset_span (Set.mem_range_self (f := f ∘ Pi.basisFun ℤ (Fin N)) i)) _
      have h2 := Submodule.smul_mem _ (m : ℚ)⁻¹ h1
      rwa [hf, ofAdd_toAdd, ← h', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul] at h2
  have h3 := finrank_span_eq_card li'
  rw [sp, Fintype.card_fin] at h3
  exact h3.symm
end ends
end HomologyLatticeEndomorphisms

open HomologyLatticeEndomorphisms in
theorem end_free : St_end_free := by
  intro K _ _ A Λ
  refine ⟨fun N => ⟨eq_finrank Λ, fun h => ?_⟩, mem_D_iff Λ⟩
  obtain ⟨N', h'⟩ := exists_endRank Λ
  rwa [h, ← eq_finrank Λ h']

open HomologyLatticeEndomorphisms in
theorem division (hC : ClassicalFacts) : St_division := by
  intro K _ _ A Λ hA
  refine ⟨Nat.pos_of_ne_zero fun hg => hA.1 (Λ.inj _ _ hom_id hom_one ?_), fun x hx hx0 => ?_⟩
  · ext i
    exact absurd i.2 (by omega)
  obtain ⟨m, hm, _, ⟨φ, h, rfl⟩, h'⟩ := exists_of_mem_D Λ hx
  have hm' : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hφ : φ ≠ 1 := by
    rintro rfl
    rw [r_one, map_zero, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at h'
    exact h'.elim hm' hx0
  obtain ⟨hfin, hsurj⟩ := (hC K).isogeny A A φ hA hA h hφ
  obtain ⟨ψ, n, hψ, hn, -, hψφ⟩ := (hC K).inverse A A φ h hfin hsurj
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : intMatrixToRat _ (Λ.r φ) * intMatrixToRat _ (Λ.r ψ) = (n : ℚ) • 1 := by
    rw [← map_mul, ← Λ.comp _ _ hψ h, hψφ, r_pow Λ hom_id, Λ.one, map_nsmul, map_one, Nat.cast_smul_eq_nsmul]
  refine ⟨((n : ℚ)⁻¹ * m) • intMatrixToRat _ (Λ.r ψ), Λ.D.smul_mem (mem_D_of Λ hψ) _, ?_⟩
  rw [mul_smul_comm, mul_smul, ← smul_mul_assoc, Nat.cast_smul_eq_nsmul, h', h1, smul_smul, inv_mul_cancel₀ hn', one_smul]

end MainClauses.AbelianCuspForms
