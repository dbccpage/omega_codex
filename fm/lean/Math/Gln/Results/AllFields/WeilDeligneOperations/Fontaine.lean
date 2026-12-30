import Gln.Results.AllFields.WeilDeligneOperations.LocalStatement
import Gln.Results.AllFields.WeilDeligneOperations.PeriodMatrices
import Gln.Results.Clauses.AutomorphicForms.Functoriality.WeilDeligneOperations
import Gln.Functoriality.SmallRank.AutomorphicForms.CMFields.GlobalInduction
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.UnramifiedAwayFromEll
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.Geometric

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Matrix Kronecker FontaineMazurTheory FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields ReciprocityAllWeights.LocalGlobalCompatibility
open scoped Pointwise

namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Qb)
open MainClauses.ArithmeticGeometry.FunctorialOperations (ComplexWeilDeligne Rep IsComplexWeilDeligneOf st_wd)

namespace PeriodMatrices

theorem iso_symm {x : Pt} {n : ℕ} {V U : ComplexWeilDeligne x n} (h : V.Iso U) : U.Iso V :=
  let ⟨X, a, b⟩ := h
  ⟨X⁻¹, SemiconjBy.units_inv_symm_left a, fun w => SemiconjBy.units_inv_symm_left (b w)⟩

theorem exists_sum {x : Pt} {n m : ℕ} (V : ComplexWeilDeligne x n) (V' : ComplexWeilDeligne x m) : ∃ T, IsWeilDeligneSum V V' T := by
  let f : Mat n ℂ × Mat m ℂ →* Mat (n + m) ℂ :=
    ⟨⟨fun a => reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.1 0 0 a.2), by simp⟩, fun a b => by
      simp only [reindex_apply, submatrix_mul_equiv, blocks_mul, Prod.fst_mul, Prod.snd_mul]⟩
  have smul (c : ℂ) (a) : f (c • a) = c • f a := by
    have : fromBlocks (c • a.1) 0 0 (c • a.2) = c • fromBlocks a.1 0 0 a.2 := by rw [fromBlocks_smul, smul_zero, smul_zero]
    exact congrArg (reindex finSumFinEquiv finSumFinEquiv) this
  refine ⟨⟨f.comp (V.ρ.prod V'.ρ), f (V.N, V'.N), ?_, ?_, fun w => ?_⟩, fun _ => rfl, rfl⟩
  · obtain ⟨N, k, h⟩ := V.smooth
    obtain ⟨N', k', h'⟩ := V'.smooth
    obtain ⟨M, g, -, a, b⟩ := exists_normal_gal_le_gal k k'
    exact ⟨M, g, fun w i j => (congrArg f (Prod.ext (h w i (a j)) (h' w i (b j)))).trans f.map_one⟩
  · obtain ⟨a, h⟩ := V.nil
    obtain ⟨b, h'⟩ := V'.nil
    refine ⟨a + b, ?_⟩
    rw [← map_pow, Prod.pow_mk, pow_add, pow_add, h, h', zero_mul, mul_zero, ← zero_smul ℂ (f 0), ← smul, zero_smul]
    rfl
  · change f _ * _ = _ • (_ * f _)
    rw [← map_mul, ← map_mul, ← smul]
    exact congrArg f (Prod.ext (V.rel w) (V'.rel w))

variable {F : Fld} [NumberField F] {i : Qb ≃ₐ[F] AlgebraicClosure F} {ℓ n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Rep F ℓ n} {v : AutomorphicTensorProduct.Pl F}

theorem fontaine (mem : (ℓ : 𝓞 F) ∈ v.asIdeal) {V} (h : IsComplexWeilDeligneOf i σ ρ v V) :
    ∃ U, IsFontaine (ptV F v) (matrixOf (ρ.comp i.autCongr.toMonoidHom)) U ∧ V = U.map σ.toRingHom :=
  h.imp fun _ k => ⟨(k.1.resolve_left fun a => a.1 mem).2, k.2⟩

variable (g : IsGeometric ρ) {V : WeilDeligneRep₂ (ptV F v).k (ptV F v).P (PadicAlgCl ℓ) n} (h : IsFontaine (ptV F v) (matrixOf (ρ.comp i.autCongr.toMonoidHom)) V)
include g h

theorem exists_basis : ∃ e : Qb →+* PadicAlgCl ℓ, (∀ z : CharactersWithLocalConditions.Zb, z ∈ (ptV F v).P ↔ ‖e z‖ < 1) ∧
    ∃ Z Z', Basis (x := ptV F v) (matrixOf (ρ.comp i.autCongr.toMonoidHom)) V.ρ V.N e Z Z' := by
  have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
  have cont : Continuous (ρ.comp i.autCongr.toMonoidHom) := g.continuous.comp (Character.Euler.continuous_autCongr i)
  have dR : DeRham.Kummer.CoefficientsIn (ℓ := ℓ) ⊤ (ρ.comp i.autCongr.toMonoidHom) := fun e φ v => by
    obtain ⟨f, mem, eq⟩ := g.deRham.coefficientsIn (e.comp i.symm.toRingEquiv.toRingHom) φ v
    exact ⟨f, mem, fun g s k => eq g _ fun x => by simpa using k (i.symm x)⟩
  obtain ⟨e, along, Z, Z', k, inv⟩ := exists_hasMatrices cont dR h one_ne_zero
  exact ⟨e, along, Z, Z', inv, k.smooth.mono fun g p => by rw [Acts, weil_zero, up_one, mul_one]; exact p, (one_smul ..).symm.trans k.der_eq, k.weil_eq⟩

theorem has {ρ' : Rep F ℓ n} (iso : ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic ρ ρ') : Has (x := ptV F v) (matrixOf (ρ'.comp i.autCongr.toMonoidHom)) V.ρ V.N := by
  obtain ⟨e, along, Z, Z', k⟩ := exists_basis g h
  obtain ⟨T, hT⟩ := iso
  refine k.move along (one_smul ..).symm T (fun s m => ?_) fun w => ⟨w, by group, rfl⟩
  obtain ⟨a, rfl⟩ := exists_restrict (F := F) m
  rw [inv_one, one_mul, mul_one, matrixOf_restrict, matrixOf_restrict, MonoidHom.comp_apply, hT, ← Units.val_mul, inv_mul_cancel_right]
  rfl

theorem has_restriction {K : Fld} [NumberField K] (j : Qb ≃ₐ[K] AlgebraicClosure K) {le : F ≤ K} {res} (t : IsRestriction le res) {w : AutomorphicTensorProduct.Pl K} {s}
    (o : Ov (ptV F v) (ptV K w) s) {c : (ptV K w).W → (ptV F v).W} (hc : ∀ a, (c a).val = s⁻¹ * a * s) :
    Has (x := ptV K w) (matrixOf ((ρ.comp res).comp j.autCongr.toMonoidHom)) (fun a => V.ρ (c a)) V.N := by
  obtain ⟨e, along, Z, Z', k⟩ := exists_basis g h
  obtain ⟨J, base, comm⟩ := t
  obtain ⟨s, rfl⟩ := exists_restrict (F := F) o.mem
  obtain ⟨t, ht⟩ : ∃ t : Gal(Qb/F), ∀ z, j (t z) = J (i z) :=
    ⟨.ofRingEquiv (f := i.toRingEquiv.trans (J.trans j.symm.toRingEquiv)) fun a => j.symm_apply_eq.2
      ((congrArg J (i.commutes a)).trans ((base a).trans (j.commutes _).symm)), fun z => j.apply_symm_apply _⟩
  refine k.move along o.eq (ρ.comp i.autCongr.toMonoidHom (t⁻¹ * s)) (fun a m => ?_) fun a => ⟨c a, hc a, rfl⟩
  obtain ⟨b, hb⟩ := exists_restrict (F := F) (s := a) fun z => m ⟨z, le z.2⟩
  obtain ⟨a, rfl⟩ := exists_restrict (F := K) m
  have eq : res (j.autCongr a) = i.autCongr (t⁻¹ * b * t) := AlgEquiv.ext fun z => J.injective <| by
    obtain ⟨z, rfl⟩ := i.surjective z
    rw [comm, ← ht]
    change j (a.restrictScalars ℚ (j.symm (j (t z)))) = J (i (t.symm (b.restrictScalars ℚ (t (i.symm (i z))))))
    rw [← ht, AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, hb]
  rw [matrixOf_restrict, ← hb]
  refine .trans ?_ (congrArg (_ * ·) (matrixOf_restrict (s⁻¹ * b * s)).symm)
  rw [show (ρ.comp res).comp j.autCongr.toMonoidHom a = ρ.comp i.autCongr.toMonoidHom (t⁻¹ * b * t) from congrArg ρ eq, ← Units.val_mul, ← Units.val_mul,
    ← map_mul, ← map_mul, show t⁻¹ * b * t * (t⁻¹ * s) = t⁻¹ * s * (s⁻¹ * b * s) by group]

end PeriodMatrices
open PeriodMatrices

theorem aboveEll : Above := by
  intro F _ i ℓ n _ σ ρ v V g mem p
  obtain ⟨V, h, rfl⟩ := fontaine mem p
  have refl {m : ℕ} (τ : Rep F ℓ m) : ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic τ τ := ⟨1, fun _ => by simp⟩
  have zero := σ.toRingHom.map_zero
  refine ⟨fun ρ' U iso q => ?_, fun m ρ' τ V' U g' t p' q => ?_, fun m ρ' τ V' U g' t p' q => ?_, fun U q => ?_, fun K _ j le res w U t o q => ?_⟩
  · obtain ⟨U, hU, rfl⟩ := fontaine mem q
    exact iso_symm ((has g h iso).iso (fun _ _ => rfl) hU _ (fun _ => rfl) rfl)
  · obtain ⟨U, hU, rfl⟩ := fontaine mem q
    obtain ⟨V', h', rfl⟩ := fontaine mem p'
    obtain ⟨T, k⟩ := exists_sum (V.map σ.toRingHom) (V'.map σ.toRingHom)
    refine ⟨T, k, (((has g h (refl ρ)).sum (has g' h' (refl ρ'))).reindex finSumFinEquiv).iso (fun s m => ?_) hU _
      (fun w => (k.1 w).trans (congrArg (reindex _ _) (map_blocks zero ..).symm)) (k.2.trans (congrArg (reindex _ _) (map_blocks zero ..).symm))⟩
    obtain ⟨a, rfl⟩ := exists_restrict (F := F) m
    simp only [matrixOf_restrict]
    exact t _
  · obtain ⟨U, hU, rfl⟩ := fontaine mem q
    obtain ⟨V', h', rfl⟩ := fontaine mem p'
    obtain ⟨T, k, -⟩ := st_wd.tensor _ _ _ (V.map σ.toRingHom) (V'.map σ.toRingHom)
    have kron (a : Mat n (PadicAlgCl ℓ)) (b : Mat m (PadicAlgCl ℓ)) : a.map σ.toRingHom ⊗ₖ b.map σ.toRingHom = (a ⊗ₖ b).map σ.toRingHom :=
      Matrix.ext fun _ _ => (σ.toRingHom.map_mul ..).symm
    have mono : V.N.map σ.toRingHom ⊗ₖ 1 + 1 ⊗ₖ V'.N.map σ.toRingHom = (V.N ⊗ₖ (1 : Mat m (PadicAlgCl ℓ)) + (1 : Mat n (PadicAlgCl ℓ)) ⊗ₖ V'.N).map σ.toRingHom := by
      rw [Matrix.map_add _ (map_add _), ← kron, ← kron, Matrix.map_one _ zero (map_one _), Matrix.map_one _ zero (map_one _)]
    refine ⟨T, k, (((has g h (refl ρ)).tensor (has g' h' (refl ρ'))).reindex finProdFinEquiv).iso (fun s m => ?_) hU _
      (fun w => (k.1 w).trans (congrArg (reindex _ _) (kron ..))) (k.2.trans (congrArg (reindex _ _) mono))⟩
    obtain ⟨a, rfl⟩ := exists_restrict (F := F) m
    simp only [matrixOf_restrict]
    exact t _
  · obtain ⟨U, hU, rfl⟩ := fontaine mem q
    obtain ⟨T, k, -⟩ := st_wd.dual _ _ (V.map σ.toRingHom)
    have M := isExtended_matrixOf (ρ.comp i.autCongr.toMonoidHom)
    refine ⟨T, k, ((has g h (refl ρ)).dual (fun s m => by rw [← M.mul _ (inv_mem m) _ m, inv_mul_cancel, M.one])
      fun w => by rw [← map_mul, mul_inv_cancel, map_one]).iso (fun s m => ?_) hU _ k.1 (k.2.trans (Matrix.ext fun _ _ => (σ.toRingHom.map_neg _).symm))⟩
    obtain ⟨a, rfl⟩ := exists_restrict (F := F) m
    refine (matrixOf_restrict a).trans (.trans ?_ (congrArg transpose (matrixOf_restrict a⁻¹).symm))
    rw [map_inv]
    rfl
  · have mem' : (ℓ : 𝓞 K) ∈ w.asIdeal := by
      have := Ideal.mem_comap.1 (o.ge mem)
      rwa [map_natCast] at this
    obtain ⟨U, hU, rfl⟩ := fontaine mem' q
    obtain ⟨T, k, -⟩ := st_wd.restriction _ _ _ _ (V.map σ.toRingHom) (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o)
    choose c hc eq using k.1
    exact ⟨T, k, (has_restriction g h j t (AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o) hc).iso (fun _ _ => rfl) hU _ eq k.2⟩

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
