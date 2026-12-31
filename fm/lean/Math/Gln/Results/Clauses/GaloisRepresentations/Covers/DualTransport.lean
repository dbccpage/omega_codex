import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.CoverRepresentations
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)
open Lift (U)
open Transfer (Grp)

theorem charpoly_eq {G ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {ρ : G → Matrix ι ι ℂ} {τ : G → Matrix κ κ ℂ} (h : Iso ρ τ) (g) :
    (ρ g).charpoly = (τ g).charpoly := by
  obtain ⟨X, Y, a, b, c⟩ := h
  have e : Fintype.card ι = Fintype.card κ := by
    have := trace_mul_comm X Y
    rw [a, b, trace_one, trace_one] at this
    exact_mod_cast this
  have := charpoly_mul_comm' (X * τ g) Y
  rw [← Matrix.mul_assoc, b, Matrix.one_mul, ← c, Matrix.mul_assoc, a, Matrix.mul_one, e] at this
  exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) this

def bar (n : ℕ) : U n →ₜ* U n where
  toFun a := UnitaryGroup.transpose a⁻¹
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [transpose_mul])
  continuous_toFun := (continuous_subtype_val.comp continuous_inv).matrix_transpose.subtype_mk _

theorem bar_bar {n : ℕ} (a : U n) : bar n (bar n a) = a := Subtype.ext (Matrix.ext fun _ _ => star_star _)

variable {D : Datum} {k : Fld} [NumberField k] {n m l : ℕ}

theorem unr (y : D.Z) {R : D.Z → Mat n} {v a} (h : D.Unr ((D.gal y : Qb →+* Qb).comp (inc k)) R v a) : D.Unr (inc k) (fun z => R (y * z * y⁻¹)) v a := by
  rintro p x σ m c ⟨w, w', i, j, e, d⟩
  have key (b : 𝓞 Qb) : D.gal y • b ∈ D.prime p (x * y⁻¹) ↔ b ∈ D.prime p x := by
    show D.gal (x * y⁻¹) • D.gal y • b ∈ D.P p ↔ D.gal x • b ∈ D.P p
    rw [← mul_smul, ← map_mul, inv_mul_cancel_right]
  refine .trans (congrArg (fun z => (R z).trace) ?_) (h p (x * y⁻¹) (D.gal y * σ * (D.gal y)⁻¹) m c ⟨fun a => (w a).trans (key _).symm, fun a => ?_, i, j, e, fun b => ?_⟩)
  · simp [Datum.loc, mul_assoc]
  · exact congrArg (D.gal y) ((congrArg σ ((D.gal y).symm_apply_apply _)).trans (w' a))
  · have := (key _).2 (d ((D.gal y)⁻¹ • b))
    rwa [smul_sub, smul_pow', smul_pow', smul_inv_smul, ← mul_smul, ← mul_smul] at this

variable {H : Type} [Group H] [TopologicalSpace H] (θ : Grp D k ≃ₜ* H)

def dualAlong (ρ : H →ₜ* U n) : Rep D k n := (bar n).comp (ρ.comp θ)

omit [NumberField k] in
theorem dualAlong_val (ρ : H →ₜ* U n) (z) : (dualAlong θ ρ z).val = (ρ (θ z)⁻¹).valᵀ := by rw [map_inv]; rfl

omit [NumberField k] in
theorem exists_dual_eq₂ (r : Rep D k n) : ∃ ρ, dualAlong θ ρ = r :=
  ⟨(bar n).comp (r.comp θ.symm), ContinuousMonoidHom.ext fun z => (bar_bar _).trans (congrArg r (θ.symm_apply_apply z))⟩

variable (O : OverField D k)
include O

theorem sum (ρ : H →ₜ* U n) : ∃! A, IsParameter A (dualAlong θ ρ) := by
  obtain ⟨e, he⟩ := (O.bijection n).sums
  exact ⟨_, (he _ _).1 (e.apply_symm_apply _), fun A p => congrArg Subtype.val (e.eq_symm_apply.2 ((he ⟨A, p.1, (O.bijection n).rank _ _ p⟩ _).2 p))⟩

theorem representation {A : Isob k} (u : AutomorphicTensorProduct.Unit A) (rk : AutomorphicTensorProduct.rank A = n) : ∃ ρ : H →ₜ* U n, ∀ ρ', IsParameter A (dualAlong θ ρ') ↔ ∃ a, ∀ u, ρ' u = a * ρ u * a⁻¹ := by
  obtain ⟨e, he⟩ := (O.bijection n).sums
  obtain ⟨r, hr⟩ := Quot.exists_rep (e ⟨A, u, rk⟩)
  obtain ⟨ρ, rfl⟩ := exists_dual_eq₂ θ r
  refine ⟨ρ, fun ρ' => ((he ⟨A, u, rk⟩ _).symm.trans ((Eq.congr_left hr.symm).trans ((O.bijection n).classes _ (dualAlong θ ρ')).1)).trans ⟨fun ⟨a, x⟩ => ⟨bar n a, fun u => ?_⟩, fun ⟨a, x⟩ => ⟨bar n a, fun z => ?_⟩⟩⟩
  · obtain ⟨z, rfl⟩ := θ.surjective u
    have := congrArg (bar n) (x z)
    rw [map_mul, map_mul, map_inv] at this
    exact (bar_bar _).symm.trans (this.trans (congrArg (fun t => _ * t * _) (bar_bar _)))
  · have := congrArg (bar n) (x (θ z))
    rwa [map_mul, map_mul, map_inv] at this

theorem roots {A B : Isob k} {ρ : H →ₜ* U n} {τ : H →ₜ* U m} {r : H →ₜ* U l} (a : IsParameter A (dualAlong θ ρ)) (b : IsParameter B (dualAlong θ τ)) (c : IsParameter (A + B) (dualAlong θ r)) (u) :
    (r u).val.charpoly.roots = (ρ u).val.charpoly.roots + (τ u).val.charpoly.roots := by
  have := charpoly_eq ((O.operations _ _ _ _ _ _ _ _ _ a b c).1.1 rfl) (θ.symm u⁻¹ : Grp D k)
  simp only [mat_coe, dualAlong_val, θ.apply_symm_apply, inv_inv, charpoly_fromBlocks_zero₁₂, charpoly_transpose] at this
  rw [this, Polynomial.roots_mul ((charpoly_monic _).mul (charpoly_monic _)).ne_zero]

theorem cuspidal (B : Base D) (C : Correspondence D) {A : Isob k} {ρ : H →ₜ* U n} (a : IsParameter A (dualAlong θ ρ)) :
    A.card = 1 ↔ 0 < n ∧ ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).val.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤ := by
  obtain ⟨τ, t⟩ := exists_dual_eq₂ θ (ρ.comp θ)
  obtain ⟨Y, y, -⟩ := sum θ O τ
  rw [t] at y
  have e : Y = AutomorphicTensorProduct.dualI A := (O.operations _ _ _ _ _ _ _ _ _ a a y).2.1.2 ⟨1, 1, one_mul _, one_mul _, fun z => by
    rw [Matrix.mul_one, Matrix.one_mul]
    beta_reduce
    by_cases c : z ∈ (Gal k).comap D.gal
    · lift z to Grp D k using c
      rw [mat_coe, ← Subgroup.coe_inv, mat_coe, dualAlong_val, map_inv θ, inv_inv]
      rfl
    · rw [(on_mat _).off _ c, (on_mat _).off _ (mt inv_mem_iff.1 c), transpose_zero]⟩
  have c : Y.card = A.card := e ▸ Multiset.card_map ..
  refine c ▸ (((C k).2 n _ (isRep_mat _ B)).2 Y y.1 (((O.bijection n).characters _ _).1.1 y).2).1.trans (and_congr_right fun _ => forall_congr' fun V => imp_congr_left
    ⟨fun i g => ?_, fun i g j => ?_⟩)
  · obtain ⟨z, rfl⟩ := θ.surjective g
    have := i z ((Transfer.Global.mem B _).2 z.2)
    rwa [mat_coe] at this
  · rw [mat_coe _ ⟨g, (Transfer.Global.mem B _).1 j⟩]
    exact i _

end MainClauses.ArithmeticGeometry.CoverRepresentations
