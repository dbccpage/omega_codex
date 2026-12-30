import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.RealExponents
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.GeometricDual
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Polynomial
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Dict
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (Isob satI)
open GeneralLinearForms.MainStatements₂ (Shifted IsLAlgebraic₂ GaloisRep Arithmetic monic)
open MainClauses.ArithmeticGeometry.DualFunctionalEquation (dual_val_eq)

section
variable {G F : Type} [Group G] [Field F] {n : ℕ} {τ : G →* GL (Fin n) F}

theorem dual_dual (τ : G →* GL (Fin n) F) : dual (dual τ) = τ :=
  MonoidHom.ext fun g => Units.ext (by rw [dual_val_eq, dual_val_eq, inv_inv, transpose_transpose])

theorem stable_orthogonal {W : Submodule F (Fin n → F)} (h : ∀ g, ∀ v ∈ W, (τ g).val *ᵥ v ∈ W) (g) :
    ∀ v ∈ (Matrix.toBilin' 1).orthogonal W, (dual τ g).val *ᵥ v ∈ (Matrix.toBilin' 1).orthogonal W := fun v hv x hx => by
  have e : Matrix.toBilin' 1 _ v = 0 := hv _ (h g⁻¹ x hx)
  show Matrix.toBilin' 1 x _ = 0
  rw [Matrix.toBilin'_apply', one_mulVec] at e ⊢
  rw [dual_val_eq, dotProduct_mulVec, vecMul_transpose, e]

theorem isSemisimple_dual (h : IsSemisimple τ) : IsSemisimple (dual τ) := fun W st => by
  have st' := stable_orthogonal st
  rw [dual_dual] at st'
  obtain ⟨W', a, c⟩ := h _ st'
  refine ⟨_, stable_orthogonal a, ?_⟩
  have nd : (Matrix.toBilin' (1 : Matrix (Fin n) (Fin n) F)).Nondegenerate := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)
  have dis : Disjoint W ((Matrix.toBilin' 1).orthogonal W') := Submodule.disjoint_def.2 fun x p q => by
    refine dotProduct_eq_zero x fun y => ?_
    obtain ⟨u, hu, u', hu', rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top.ge (Submodule.mem_top (x := y)))
    have e : Matrix.toBilin' 1 x u = 0 := hu x p
    have e' : Matrix.toBilin' 1 u' x = 0 := q u' hu'
    rw [Matrix.toBilin'_apply', one_mulVec] at e e'
    rw [dotProduct_add, e, dotProduct_comm, e', add_zero]
  refine ⟨dis, codisjoint_iff.2 (Submodule.eq_top_of_disjoint _ _ ?_ dis)⟩
  have e := Submodule.finrank_add_eq_of_isCompl c
  have e1 := LinearMap.BilinForm.finrank_orthogonal nd W
  have e2 := LinearMap.BilinForm.finrank_orthogonal nd W'
  have := W.finrank_le
  omega
end

variable {k : Fld} [NumberField k] {ℓ d : ℕ} [Fact ℓ.Prime] {r : GaloisRep k (PadicAlgCl ℓ) d} {j : PadicAlgCl ℓ ≃+* ℂ} {P : Shifted k} {A : Isob k}

omit [NumberField k] in
theorem charpoly_dual_inv (g) : (dual r.toMonoidHom g⁻¹).val.charpoly = (r g).val.charpoly := by
  rw [dual_val_eq, inv_inv, charpoly_transpose]
  rfl

theorem matches_dual (s : SameSatakeAsShifted P A) (h : GeneralLinearForms.MainStatements₂.Matches j r P) : Matches j (dual r.toMonoidHom) A := by
  filter_upwards [s, h, hecke_ae A] with v e p u
  refine ⟨u, fun 𝔓 max lies g acts => ?_⟩
  rw [charpoly_dual_inv, (p 𝔓 max.isPrime lies g).2 acts, Polynomial.map_map,
    show j.toRingHom.comp (j.symm : ℂ →+* PadicAlgCl ℓ) = RingHom.id ℂ from RingHom.ext j.apply_symm_apply, Polynomial.map_id, e]
  exact roots_multiset_prod_X_sub_C _

theorem matches_of_dual (geo : IsGeometric r.toMonoidHom) (s : SameSatakeAsShifted P A) (h : Matches j (dual r.toMonoidHom) A) : GeneralLinearForms.MainStatements₂.Matches j r P := by
  have unr := (geo.ramified.preimage (f := IsDedekindDomain.HeightOneSpectrum.asIdeal) fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext).compl_mem_cofinite
  filter_upwards [s, h, unr] with v e p no 𝔓 prime lies g
  have := v.isMaximal
  have max : 𝔓.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal 𝔓 v.asIdeal
  refine ⟨fun i => by_contra fun ne => no ⟨𝔓, max, lies, g, i, ne⟩, fun acts => ?_⟩
  have q := p.2 𝔓 max lies g acts
  rw [charpoly_dual_inv, e] at q
  rw [← q, monic, prod_multiset_X_sub_C_of_monic_of_roots_card_eq ((charpoly_monic _).map _) IsAlgClosed.card_roots_eq_natDegree, Polynomial.map_map,
    show (j.symm : ℂ →+* PadicAlgCl ℓ).comp j.toRingHom = RingHom.id _ from RingHom.ext j.symm_apply_apply, Polynomial.map_id]

theorem nonempty_equiv (K L : Type) [Field K] [Field L] [Algebra K L] [IsAlgClosure K L] : Nonempty (L ≃ₐ[K] AlgebraicClosure K) :=
  ⟨IsAlgClosure.equiv K _ _⟩

theorem reciprocityFor (j : PadicAlgCl ℓ ≃+* ℂ) : ∃ i : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k, IsobaricReciprocityFor i j :=
  have : Algebra.IsAlgebraic k CharactersWithLocalConditions.Qb := .tower_top (K := ℚ) k
  have : IsAlgClosure k CharactersWithLocalConditions.Qb := ⟨inferInstance, inferInstance⟩
  (nonempty_equiv k CharactersWithLocalConditions.Qb).elim fun i => ⟨i, isobaricReciprocity.2 k i ℓ j⟩

theorem isGeometric_of_matches (ss : IsSemisimple r.toMonoidHom) (alg : IsLAlgebraic A) (h : Matches j (dual r.toMonoidHom) A) : IsGeometric r.toMonoidHom := by
  obtain ⟨i, R⟩ := reciprocityFor (k := k) j
  obtain rfl := IsobaricReciprocityDirectSums.rank_eq h
  obtain ⟨ρ, g, s, m⟩ := R.galois A alg
  have val : Continuous fun x => (dual r.toMonoidHom x).val := by
    rw [funext (dual_val_eq r.toMonoidHom)]
    exact (Units.continuous_val.comp (r.continuous.comp continuous_inv)).matrix_transpose
  have cont : Continuous (dual r.toMonoidHom) := Units.continuous_iff.2 ⟨val, by
    simp only [← map_inv]
    exact val.comp continuous_inv⟩
  obtain ⟨T, hT⟩ := (R.representation_unique _ ρ _ A g.1 s cont (isSemisimple_dual ss) m).1 h
  rw [← dual_dual r.toMonoidHom]
  refine DualFunctionalEquation.st_geometric k ℓ _ _ (IsobaricReciprocityDirectSums.SemiGeo.isGeometric_of_sum (ι := Unit) (τ := fun _ => ρ) (fun _ => T.val) (fun _ => T⁻¹.val)
    ((Fintype.sum_unique _).trans T.mul_inv) (fun _ x => ?_) fun _ => g)
  rw [hT, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]

theorem s_adic (E : ∀ (F : Type) [Field F] [NumberField F], GeneralLinearForms.MainStatements₂.OverField F) (D : MainClauses.ArithmeticGeometry.AutomorphicFormDictionary) (k : Fld) [NumberField k] :
    AdicRepresentations k := by
  intro ℓ _ d r ss
  have S := s_shifts E D k
  obtain ⟨⟨j⟩, N⟩ := (E k).reciprocity ℓ
  refine ⟨⟨fun a => ?_, fun g => ?_⟩, fun j P A s alg => ⟨matches_dual s, fun h =>
    matches_of_dual (isGeometric_of_matches ss (((S.2.2 P A).2 s).2.1 alg) h) s h⟩⟩
  · obtain ⟨P, ⟨alg, m⟩, -⟩ := (N j).toAutomorphic d r a
    obtain ⟨A, s, -⟩ := S.1 P
    exact isGeometric_of_matches ss (((S.2.2 P A).2 s).2.1 alg) (matches_dual s m)
  · obtain ⟨i, R⟩ := reciprocityFor (k := k) j
    obtain ⟨A, alg, h⟩ := R.automorphic d _ (DualFunctionalEquation.st_geometric k ℓ d _ g) (isSemisimple_dual ss)
    obtain ⟨P, s, -⟩ := S.2.1 A
    have m := matches_of_dual g s h
    obtain ⟨d', r', ⟨-, a, e, V, int, d'', r'', tr⟩, ss', m'⟩ := (N j).toGalois P (((S.2.2 P A).2 s).2.2 alg)
    obtain rfl : d = d' := (IsobaricReciprocityDirectSums.rank_eq h).symm.trans (IsobaricReciprocityDirectSums.rank_eq (matches_dual s m'))
    obtain ⟨T, hT⟩ := (N j).unique d r r' P ss ss' m m'
    refine ⟨m.mono fun v p => ⟨_, p⟩, a, e, V, int, d'', r'', fun σ => ?_⟩
    rw [tr, hT, Units.val_mul, Units.val_mul, trace_units_conj]

end MainClauses.ArithmeticGeometry.Dict
