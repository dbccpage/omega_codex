import Gln.Results.Clauses.GaloisRepresentations.LGroup.Statement
import Gln.Results.Clauses.GaloisRepresentations.LGroup.GeometricMatrixCoefficients

set_option autoImplicit false

open NumberField Matrix

noncomputable section
namespace MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations
open CharactersWithLocalConditions (Fld Gal)

namespace Coef

theorem gal_apply {F : Fld} (c : Qb ≃ₐ[F] AlgebraicClosure F) (g : Gal(AlgebraicClosure F/F)) (x : Qb) : (gal c g : GQ) x = c.symm (g (c x)) := rfl

theorem gal_le {k K : Fld} (h : k ≤ K) : Gal K ≤ Gal k := IntermediateField.fixingSubgroup_antitone h

theorem exists_res {k K : Fld} (h : k ≤ K) (c : Qb ≃ₐ[k] AlgebraicClosure k) (j : Qb ≃ₐ[K] AlgebraicClosure K) :
    ∃ res, IsRestriction h res ∧ ∀ g, (gal c (res g) : GQ) = gal j g := by
  let res := (gal c).symm.toMonoidHom.comp ((Subgroup.inclusion (gal_le h)).comp (gal j).toMonoidHom)
  have e (g) : (gal c (res g) : GQ) = gal j g := congrArg Subtype.val ((gal c).apply_symm_apply _)
  refine ⟨res, ⟨c.symm.toRingEquiv.trans j.toRingEquiv, fun x => ?_, fun g x => ?_⟩, e⟩
  · exact (congrArg j (c.symm.commutes x)).trans (j.commutes (IntermediateField.inclusion h x))
  · obtain ⟨y, rfl⟩ := c.surjective x
    show j (c.symm (res g (c y))) = g (j (c.symm (c y)))
    rw [← gal_apply, e, gal_apply, j.apply_symm_apply, c.symm_apply_apply]

theorem smul_one {k K : Fld} {γ : Gal k} (m : (γ : GQ) ∈ Gal K) : γ • ((1 : Gal k) : Emb k K) = (1 : Gal k) := by
  refine (QuotientGroup.eq.2 ?_ : ((1 : Gal k) : Emb k K) = (γ * 1 : Gal k)).symm
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.one_mem _)) (Subgroup.mul_mem _ (Subgroup.mem_subgroupOf.2 m) (Subgroup.one_mem _))

variable {k : Fld} [NumberField k] {s m ℓ : ℕ} [Fact ℓ.Prime] {E : Fin s → Fld} [∀ i, NumberField (E i)] {n : Fin s → ℕ}
  (c : Qb ≃ₐ[k] AlgebraicClosure k) {j : ∀ i, Qb ≃ₐ[E i] AlgebraicClosure (E i)} (σ : PadicAlgCl ℓ ≃+* ℂ) {ρ : Admissible (PadicAlgCl ℓ) k E n}
  {τ : ∀ i, Rep (E i) ℓ (n i)}

omit [NumberField k] [∀ i, NumberField (E i)] in
theorem left_mul (a b : Gal k) (i t) : (ρ.1 (a * b)).left i t = (ρ.1 a).left i t * (ρ.1 b).left i (a⁻¹ • t) := by
  rw [map_mul, SemidirectProduct.mul_left, ρ.2]
  rfl

theorem left_mem (h : ∀ i, k ≤ E i) (ent : HasEntries j ρ τ) (good : ∀ i, IsGeometric (τ i) ∧ IsSemisimple (τ i)) (i t a b) :
    (fun g => ((ρ.1 (gal c g)).left i t).val a b) ∈ coefficients k ℓ ∧ (fun g => ((ρ.1 (gal c g)).left i t)⁻¹.val a b) ∈ coefficients k ℓ := by
  obtain ⟨res, rs, e⟩ := exists_res (h i) c (j i)
  let Ψ (g : Gal(AlgebraicClosure k/k)) : GL (Fin (n i)) (PadicAlgCl ℓ) := (ρ.1 (gal c g)).left i (1 : Gal k)
  have eq (y x) : Ψ (res y * x) = τ i y * Ψ x := by
    have mem : (((gal c (res y))⁻¹ : Gal k) : GQ) ∈ Gal (E i) := inv_mem (e y ▸ (gal (j i) y).2)
    show (ρ.1 (gal c (res y * x))).left i _ = _
    rw [map_mul, left_mul, smul_one mem, ← ent i y _ (e y)]
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective t
  obtain ⟨u, rfl⟩ : ∃ u, v = (gal c u)⁻¹ := ⟨(gal c).symm v⁻¹, by
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext (_root_.inv_inv (v : GQ)).symm⟩
  have val (g) : (ρ.1 (gal c g)).left i ((gal c u)⁻¹ : Gal k) = (Ψ u)⁻¹ * Ψ (u * g) := by
    rw [eq_inv_mul_iff_mul_eq]
    show _ = (ρ.1 (gal c (u * g))).left i _
    rw [map_mul, left_mul, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  simp only [val, _root_.mul_inv_rev, _root_.inv_inv, Units.val_mul]
  constructor
  · exact mul_entry (A := fun _ => (Ψ u)⁻¹.val) (B := fun g => (Ψ (u * g)).val) (fun _ _ => const_mem _)
      (equivariant_mem rs (good i).1 (good i).2 (fun g => (Ψ g).val) (fun y x => by rw [eq, Units.val_mul]) u) a b
  · refine mul_entry (A := fun g => (Ψ (u * g))⁻¹.val) (B := fun _ => (Ψ u).val) (fun p q => ?_) (fun _ _ => const_mem _) a b
    exact equivariant_mem rs (DualFunctionalEquation.st_geometric _ ℓ _ _ (good i).1) (Dict.isSemisimple_dual (good i).2) (fun g => (Ψ g)⁻¹.valᵀ)
      (fun y x => by rw [eq, _root_.mul_inv_rev, Units.val_mul, transpose_mul, DualFunctionalEquation.dual_val_eq, map_inv]) u q p

omit [∀ i, NumberField (E i)] in
theorem right_mem {r : ComplexLGroup k E n →* GL (Fin m) ℂ} (alg : IsAlgebraicLGroupRep r) (p q) :
    (fun g => σ.symm ((r ⟨1, gal c g⟩).val p q)) ∈ coefficients k ℓ := by
  obtain ⟨N, fin, triv⟩ := alg.1
  have : NumberField (k ⊔ N : Fld) := ⟨⟩
  have : Algebra.IsAlgebraic (k ⊔ N : Fld) Qb := .tower_top (K := ℚ) _
  have : IsAlgClosure (k ⊔ N : Fld) Qb := ⟨inferInstance, inferInstance⟩
  obtain ⟨j⟩ := Dict.nonempty_equiv (k ⊔ N : Fld) Qb
  obtain ⟨res, rs, e⟩ := exists_res le_sup_left c j
  have := equivariant_mem (ℓ := ℓ) (n := m) rs FunctorialOperations.Galois.geometric_one semisimple_one (fun g => (r ⟨1, gal c g⟩).val.map σ.symm) (fun y x => by
    have mul : (⟨1, gal c (res y * x)⟩ : ComplexLGroup k E n) = ⟨1, gal c (res y)⟩ * ⟨1, gal c x⟩ := by
      rw [map_mul]
      exact map_mul SemidirectProduct.inr _ _
    rw [mul, map_mul, triv _ (e y ▸ gal_le le_sup_right (gal j y).2), one_mul, MonoidHom.one_apply, Units.val_one, Matrix.one_mul]) 1 p q
  simpa only [one_mul, map_apply] using this

end Coef

open Coef in
theorem geometric (R : Representations) (_ : Shapiro) : Geometric := by
  intro k _ s E _ h ℓ _ c j σ n ρ τ ent
  refine ⟨fun all i => ?_, fun good m r alg => of_coefficients fun p q => ?_⟩
  · obtain ⟨⟨r, std⟩, -, each⟩ := R k s E h n i
    obtain ⟨g, ss⟩ := all _ r ((each _ r).1 std).2.1
    obtain ⟨res, rs, e⟩ := exists_res (h i) c (j i)
    obtain ⟨b, hb⟩ := std
    refine of_coefficients fun p q => ?_
    have val (y) : (τ i y).val p q = (((composite c σ ρ r).comp res) y).val (b ((1 : Gal k), p)) (b ((1 : Gal k), q)) := by
      show _ = σ.symm ((r (toComplex σ.toRingHom (ρ.1 (gal c (res y))))).val _ _)
      rw [hb, if_pos, ent i y _ (e y)]
      · exact (σ.symm_apply_apply _).symm
      · refine smul_one ?_
        show ((ρ.1 (gal c (res y))).right : GQ) ∈ _
        rw [ρ.2, e]
        exact (gal (j i) y).2
    simp only [val]
    exact entry_mem (System.isGeometric_restrict rs g) (System.isSemisimple_restrict rs ss) _ _
  · let a (g : Gal(AlgebraicClosure k/k)) : ComplexDualGroup k E n := (toComplex σ.toRingHom (ρ.1 (gal c g))).left
    have val (g) : (composite c σ ρ r g).val p q = ((r ⟨a g, 1⟩).val.map σ.symm * (r ⟨1, gal c g⟩).val.map σ.symm) p q := by
      have mul : toComplex σ.toRingHom (ρ.1 (gal c g)) = ⟨a g, 1⟩ * ⟨1, gal c g⟩ := by
        refine (SemidirectProduct.inl_left_mul_inr_right _).symm.trans ?_
        rw [show (toComplex σ.toRingHom (ρ.1 (gal c g))).right = gal c g from ρ.2 _]
        rfl
      rw [← Matrix.map_mul, ← Units.val_mul, ← map_mul, ← mul]
      rfl
    simp only [val]
    refine mul_entry (A := fun g => (r ⟨a g, 1⟩).val.map σ.symm) (B := fun g => (r ⟨1, gal c g⟩).val.map σ.symm) (fun p q => ?_) (right_mem c σ alg) p q
    refine Algebra.adjoin_induction (p := fun φ _ => (fun g => σ.symm (φ (a g))) ∈ coefficients k ℓ) ?_ (fun z => const_mem (σ.symm z))
      (fun _ _ _ _ x y => ?_) (fun _ _ _ _ x y => ?_) (alg.2 p q)
    · rintro _ ⟨i, t, b, d, rfl | rfl⟩
      · convert (left_mem c h ent good i t b d).1 using 2
        exact σ.symm_apply_apply _
      · convert (left_mem c h ent good i t b d).2 using 2
        exact σ.symm_apply_apply _
    · simp only [Pi.add_apply, map_add]
      exact add_mem x y
    · simp only [Pi.mul_apply, map_mul]
      exact mul_mem x y

end MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
