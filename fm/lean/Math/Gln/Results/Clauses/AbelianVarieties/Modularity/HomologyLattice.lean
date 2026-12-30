import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates
import Gln.Results.Clauses.AbelianVarieties.TateModules.InducedMatrix

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry MonObj Matrix

namespace MainClauses.ArithmeticGeometry.AbelianModularity

open MainClauses.AbelianCuspForms

namespace Lattice

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] {A : AbelianVariety K} {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]

omit [NumberField K] in
theorem eq_of_points (T : Tate ℓ A) {f f' : V →ₗ[ℚ_[ℓ]] Fin T.N → ℚ_[ℓ]} (h : ∀ x, T.p (.ofAdd (f x)) = T.p (.ofAdd (f' x))) : f = f' := by
  refine LinearMap.ext fun x => funext fun i => sub_eq_zero.1 (by_contra fun ne => ?_)
  obtain ⟨y, hy⟩ := NormedField.exists_one_lt_norm ℚ_[ℓ]
  have := (T.ker (f ((y / (f x i - f' x i)) • x) - f' ((y / (f x i - f' x i)) • x))).1 (by rw [ofAdd_sub, map_div, h, div_self']) i
  rw [map_smul, map_smul, ← smul_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_mul_cancel₀ _ ne] at this
  exact hy.not_ge this

theorem exists_equiv {ρ : Representation ℚ_[ℓ] (GaloisGroup K) V} (S : TateModule A ρ) (T : Tate ℓ A) :
    ∃ e : V ≃ₗ[ℚ_[ℓ]] Fin T.N → ℚ_[ℓ], (∀ a, T.p (.ofAdd (e a)) = S.point a) ∧ ∀ σ a, e (ρ σ a) = (T.ρ σ).val *ᵥ e a := by
  obtain ⟨T₀, e, point, gal⟩ := (coordinates K ℓ A).2 V ρ S
  obtain ⟨⟨M, h, -⟩, comm, -⟩ := induced K ℓ A A T₀ T (𝟙 _) inferInstance
  obtain ⟨⟨M', h', -⟩, -⟩ := induced K ℓ A A T T₀ (𝟙 _) inferInstance
  have inv {T T' : Tate ℓ A} {M M'} (h : T.Induces T' (𝟙 _) M) (h' : T'.Induces T (𝟙 _) M') : M' * M = 1 :=
    toLin'.injective (eq_of_points T fun x => by rw [toLin'_apply, toLin'_apply, one_mulVec, ← mulVec_mulVec, h', h, Category.comp_id, Category.comp_id])
  refine ⟨e.trans (toLin'OfInv (inv h h') (inv h' h)), fun a => (h _).trans ((Category.comp_id _).trans (point a).symm), fun σ a => ?_⟩
  show M *ᵥ e _ = _ *ᵥ M *ᵥ e a
  rw [gal, mulVec_mulVec, mulVec_mulVec, comm M h]

end Lattice

open MainClauses.ArithmeticGeometry.AbelianModularity.Lattice

theorem lattice (h : Homology) (c : ClassicalFacts) : St_lattice := by
  intro K _ _ A
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  have mul {φ ψ : A.X ⟶ A.X} (_ : IsMonHom φ) (_ : IsMonHom ψ) : IsMonHom (φ * ψ) := by
    rw [Hom.mul_def]
    infer_instance
  obtain ⟨g, r, dim, all⟩ := h K A
  obtain ⟨ρ, S, -, act⟩ := all 2
  obtain ⟨T, e, point, -⟩ := (coordinates K 2 A).2 _ ρ S
  have ext {M M' : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ} (h : ∀ x, S.point (M.map (Int.castRingHom _) *ᵥ x) = S.point (M'.map (Int.castRingHom _) *ᵥ x)) : M = M' := by
    have := eq_of_points T (f := e ∘ₗ toLin' (M.map (Int.castRingHom _))) (f' := e ∘ₗ toLin' (M'.map (Int.castRingHom _))) fun x =>
      (point _).symm.trans ((h x).trans (point _))
    exact Matrix.map_injective (RingHom.injective_int _) (toLin'.injective (LinearMap.ext fun x => e.injective (LinearMap.congr_fun this x)))
  replace act (φ) (h : IsMonHom φ) (x) : S.point ((r φ).map (Int.castRingHom _) *ᵥ x) = S.point x ≫ φ := (act φ h x).symm
  refine ⟨⟨g, r, dim, fun φ ψ a b eq => mul_inv_eq_one.1 ((c K).torsion A A 2 _ Nat.prime_two (mul a inferInstance) fun y hy => ?_),
    fun φ ψ a b => ext fun x => ?_, fun φ ψ a b => ext fun x => ?_, ext fun x => ?_, fun ℓ _ => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := (S.range y).2 hy
    rw [comp_mul, GrpObj.comp_inv, ← act φ a, ← act ψ b, eq, mul_inv_cancel]
  · rw [Matrix.map_add _ (map_add _), add_mulVec, S.point_add, act _ (mul a b), act φ a, act ψ b, comp_mul]
  · rw [Matrix.map_mul, ← mulVec_mulVec, act _ inferInstance, act ψ b, act φ a, Category.assoc]
  · rw [Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, act _ inferInstance, Category.comp_id]
  obtain ⟨ρ, S, cont, act⟩ := all ℓ
  refine ⟨((coordinates K ℓ A).2 _ ρ S).nonempty, fun T => ?_⟩
  obtain ⟨e, point, gal⟩ := exists_equiv S T
  have val : Continuous fun σ => (T.ρ σ).val := continuous_matrix fun i j => by
    simpa [gal] using cont (e.symm (Pi.single j 1)) (LinearMap.proj i ∘ₗ e.toLinearMap)
  refine ⟨Units.continuous_iff.2 ⟨val, ?_⟩, e, fun φ h x => by rw [point, point]; exact (act φ h x).symm⟩
  simp only [← map_inv]
  exact val.comp continuous_inv

end MainClauses.ArithmeticGeometry.AbelianModularity
