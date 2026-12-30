import Gln.Results.AllFields.WeilDeligneOperations.EquivariantPeriodMatrices
import Gln.Results.AllFields.WeilDeligneOperations.SubquotientsAboveEllStatement
import Gln.Results.AllFields.WeilDeligneOperations.Fontaine
import Gln.Results.AllFields.WeilDeligneOperations.SubquotientsAwayFromEll

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix FontaineMazurTheory FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields ReciprocityAllWeights.LocalGlobalCompatibility

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
open AutomorphicRepresentationsGL (PlaceLiesOver₆)
open WeilDeligneTheory PeriodMatrices
open CharactersWithLocalConditions (Fld Qb)
open MainClauses.ArithmeticGeometry.FunctorialOperations (ComplexWeilDeligne Rep IsComplexWeilDeligneOf IsWeilDeligneRestriction st_wd)

variable {k F : Fld} [NumberField k] [NumberField F] {i : Qb ≃ₐ[F] AlgebraicClosure F} {c : Qb ≃ₐ[k] AlgebraicClosure k} {ℓ n m : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Rep F ℓ n}

theorem subquotient_above (g : IsGeometric ρ) {v : AutomorphicTensorProduct.Pl F} (mem : (ℓ : 𝓞 F) ∈ v.asIdeal) : SubquotientAt i σ ρ v := fun m τ V U sub wV wU => by
  obtain ⟨V, hV, rfl⟩ := fontaine mem wV
  obtain ⟨U, hU, rfl⟩ := fontaine mem wU
  obtain ⟨e, P, s, one, k⟩ := exists_matrices sub
  obtain ⟨d, ι, π, rfl, inv⟩ := exists_factor (e := e) (by simpa only [map_one, Units.val_one, one_mul] using (k 1).1)
  replace k (a) : ι * (π * ((ρ a).val * ι)) = (ρ a).val * ι ∧ P * ((ρ a).val * ι) = (τ a).val * (P * ι) := by
    simpa only [Matrix.mul_assoc, inv, Matrix.mul_one] using (k a).imp (congrArg (· * ι)) (congrArg (· * ι))
  obtain ⟨ω, hω⟩ : ∃ ω : Rep F ℓ d, ∀ a, (ω a).val = π * ((ρ a).val * ι) := ⟨MonoidHom.toHomUnits
    { toFun a := π * ((ρ a).val * ι)
      map_one' := by rw [map_one, Units.val_one, Matrix.one_mul, inv]
      map_mul' a b := by rw [Matrix.mul_assoc, Matrix.mul_assoc, (k b).1, map_mul, Units.val_mul, Matrix.mul_assoc] }, fun _ => rfl⟩
  have geo {l : ℕ} {χ : Rep F ℓ l} {A : Matrix (Fin l) (Fin n) _} {B : Matrix (Fin n) (Fin l) _} (h : ∀ a, (χ a).val = A * ((ρ a).val * B)) : IsGeometric χ := MainClauses.ArithmeticGeometry.FunctorialOperations.Galois.geometric_image
    ⟨⟨⟨fun X => A * (X * B), fun _ _ => by rw [Matrix.add_mul, Matrix.mul_add]⟩, fun _ _ => (congrArg (A * ·) (Matrix.smul_mul ..)).trans (Matrix.mul_smul ..)⟩, h⟩ g
  obtain ⟨Ω, hΩ⟩ := IsobaricReciprocityDirectSums.st_exists F i ℓ d ω (geo hω) v
  obtain ⟨e, along, Y, Y', b⟩ := exists_basis (geo hω) (hΩ.resolve_left fun a => a.1 mem).2
  have hom {l : ℕ} {χ : Rep F ℓ l} {T} (g : IsGeometric χ) (h : IsFontaine (ptV F v) (matrixOf (χ.comp i.autCongr.toMonoidHom)) T) {A : Matrix (Fin l) (Fin d) _} (comm : ∀ a, (χ a).val * A = A * (ω a).val) :=
    (has g h (ρ' := χ) ⟨1, fun _ => by simp⟩ e along).imp fun Z => Exists.imp fun Z' z => And.intro z.inv (z.hom along b (P := A) (fun a o => by
      obtain ⟨a, rfl⟩ := exists_restrict (F := F) o
      rw [matrixOf_restrict, matrixOf_restrict]
      exact comm _) (fun w => by rw [← map_mul, mul_inv_cancel, map_one]) fun w => by rw [← map_mul, inv_mul_cancel, map_one])
  obtain ⟨Z, Z', z, const, N₁, ρ₁⟩ := hom g hV (A := ι) fun a => by rw [hω, (k a).1]
  obtain ⟨S, hS⟩ := exists_left_value z b.inv inv const
  obtain ⟨Q, Q', z', const', N₂, ρ₂⟩ := hom (geo (χ := τ) (A := P) (B := ι * (π * s)) fun a => by
    rw [← Matrix.mul_assoc _ ι, ← Matrix.mul_assoc P, (k a).2, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc ι, one, mul_one]) hU (A := P * ι) fun a => by
    rw [hω, Matrix.mul_assoc, (k a).1, (k a).2]
  obtain ⟨R, hR⟩ := exists_right_value z' b.inv (P' := π * s) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc ι, one]) const'
  generalize (Z' * up ι * Y).map (value ℓ) = X, (Q' * up (P * ι) * Y).map (value ℓ) = X' at *
  have back (y) : ((X' * S).map σ.toRingHom).mulVecLin (X.map σ.toRingHom *ᵥ y) = X'.map σ.toRingHom *ᵥ y := by
    rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_assoc, hS, Matrix.mul_one]
  have push {A : Matrix (Fin n) (Fin n) _} {B : Matrix (Fin m) (Fin m) _} {C : Matrix (Fin d) (Fin d) _} (p : A * X = X * C) (q : B * X' = X' * C) (y) : A.map σ.toRingHom *ᵥ X.map σ.toRingHom *ᵥ y ∈ LinearMap.range (X.map σ.toRingHom).mulVecLin ∧
      ((X' * S).map σ.toRingHom).mulVecLin (A.map σ.toRingHom *ᵥ X.map σ.toRingHom *ᵥ y) = B.map σ.toRingHom *ᵥ ((X' * S).map σ.toRingHom).mulVecLin (X.map σ.toRingHom *ᵥ y) := by
    rw [back, mulVec_mulVec, mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, p, q, Matrix.map_mul (M := C), Matrix.map_mul (M := C), ← mulVec_mulVec, ← mulVec_mulVec]
    exact ⟨⟨_, rfl⟩, back _⟩
  refine ⟨LinearMap.range (X.map σ.toRingHom).mulVecLin, ((X' * S).map σ.toRingHom).mulVecLin, eq_top_iff.2 fun y _ => ⟨_, ⟨R.map σ.toRingHom *ᵥ y, rfl⟩, (back _).trans ?_⟩, ?_⟩
  · rw [mulVec_mulVec, ← Matrix.map_mul, hR, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec]
  · rintro _ ⟨y, rfl⟩
    exact ⟨push N₁ N₂ y, fun w => push (ρ₁ w) (ρ₂ w) y⟩

theorem induced_above (g : IsGeometric ρ) {h : k ≤ F} {v : AutomorphicTensorProduct.Pl k} (mem : (ℓ : 𝓞 k) ∈ v.asIdeal) : InducedAt i σ ρ h v := inducedAt g fun c res r m τ ind U V hV wU => by
  obtain ⟨U, hU, rfl⟩ := fontaine mem wU
  obtain ⟨A, p, -⟩ := (result.2.2.2.2.2.1 F i ℓ n σ ρ g).1
  obtain ⟨e, along, Z, Z', b⟩ := exists_basis ((((result.2.2.2.2.2.2 F i ℓ n σ ρ A p).2.2.2.2.2.2.1 k c h).2 res r).2 m τ ind).2.1 hU
  obtain ⟨ι, eqv, span⟩ := exists_unit (System.Induce.injective r.choose_spec.2) ind
  obtain ⟨θ, move⟩ := exists_mover (i := i) (c := c) r
  let τ' := τ.comp c.autCongr.toMonoidHom
  let ρ' := ρ.comp i.autCongr.toMonoidHom
  have mul (p q) (X : Matrix (Fin m) (Fin n) (PadicAlgCl ℓ)) : (τ' p).val * ((τ' q).val * X) = (τ' (p * q)).val * X := by rw [map_mul, Units.val_mul, Matrix.mul_assoc]
  have key (p : Gal(Qb/F)) (q : Gal(Qb/k)) (e : q.restrictScalars ℚ = p.restrictScalars ℚ) (z) : (τ' (z * (q * θ))).val * ι = (τ' (z * θ)).val * ι * (ρ' p).val := by
    have : (τ' (θ⁻¹ * q * θ)).val * ι = ι * (ρ' p).val := (congrArg (fun a => (τ a).val * ι) (move p q e).symm).trans (eqv (i.autCongr p))
    rw [Matrix.mul_assoc, ← this, mul, show z * θ * (θ⁻¹ * q * θ) = z * (q * θ) by group]
  have each (w) : ∃ (s : Gal(Qb/k)) (Y Y' : Matrix (Fin n) (Fin n) (PeriodRing ℓ)), PlaceLiesOver₆ h v w → let C := Z' * up ((τ' (s⁻¹ * θ)).val * ι) * Y; let j := (C.map (value ℓ)).map σ.toRingHom
      (∃ T : ComplexWeilDeligne (ptV F w) m, IsWeilDeligneRestriction (mv (ptV k v) (ptV F w)) (U.map σ.toRingHom) T ∧ T.N * j = j * (V w).N ∧ ∀ g, T.ρ g * j = j * (V w).ρ g) ∧
      s.restrictScalars ℚ = mv (ptV k v) (ptV F w) ∧ Y * Y' = 1 ∧ ∀ a b, C a b ∈ constants ℓ := by
    by_cases o : PlaceLiesOver₆ h v w
    swap
    · exact ⟨1, 0, 0, fun k => absurd k o⟩
    have mem' : (ℓ : 𝓞 F) ∈ w.asIdeal := by
      have := Ideal.mem_comap.1 (o.ge mem)
      rwa [map_natCast] at this
    obtain ⟨W, hW, eq⟩ := fontaine mem' (hV w)
    have ov := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
    obtain ⟨s, hs⟩ := exists_restrict (F := k) ov.mem
    obtain ⟨T, tT, -⟩ := st_wd.restriction _ _ _ _ (U.map σ.toRingHom) ov
    choose κ hκ val using tT.1
    obtain ⟨e', along', b'⟩ := b.restrict along ov.eq hκ
    obtain ⟨Y, Y', y⟩ := has g hW (ρ' := ρ) ⟨1, fun _ => by simp⟩ e' along'
    obtain ⟨const, N, act⟩ := b'.hom along' y (P := (τ' (s⁻¹ * θ)).val * ι) (fun a o => by
        obtain ⟨q, hq⟩ := exists_restrict (F := k) (s := a) fun z => o ⟨z, h z.2⟩
        obtain ⟨a, rfl⟩ := exists_restrict (F := F) o
        rw [matrixOf_restrict, ← key a q hq, ← hq, ← hs]
        refine (congrArg (· * _) (matrixOf_restrict (s⁻¹ * q * s))).trans ((mul ..).trans ?_)
        rw [show s⁻¹ * q * s * (s⁻¹ * θ) = s⁻¹ * (q * θ) by group])
      (fun w => by rw [← map_mul, show κ w * κ w⁻¹ = 1 from Subtype.ext (by rw [Subgroup.coe_mul, hκ, hκ, Subgroup.coe_inv, Subgroup.coe_one]; group), map_one])
      fun w => by rw [← map_mul, inv_mul_cancel, map_one]
    refine ⟨s, Y, Y', fun _ => ⟨⟨T, tT, ?_, fun a => ?_⟩, hs, y.inv, const⟩⟩
    · rw [tT.2, eq]
      exact Matrix.map_mul.symm.trans ((congrArg (Matrix.map · σ.toRingHom) N).trans Matrix.map_mul)
    · rw [val, eq]
      exact Matrix.map_mul.symm.trans ((congrArg (Matrix.map · σ.toRingHom) (act a)).trans Matrix.map_mul)
  choose s Y Y' hj using each
  refine ⟨_, fun w o => (hj w o).1, eq_top (n := n) σ _ fun u zero => ?_⟩
  have col (p) : ∃ w, PlaceLiesOver₆ h v w ∧ ∃ (φ : (ptV k v).W) (B : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) (q : Fin n),
      ∀ a, (matrixOf τ' φ * ((τ' ((s w)⁻¹ * θ)).val * ι) * B) a q = (1 : Matrix (Fin m) (Fin m) (PadicAlgCl ℓ)) a p := by
    obtain ⟨d, q, e⟩ := span p
    obtain ⟨d, rfl⟩ : ∃ d', c.autCongr (d' * θ) = d := ⟨c.autCongr.symm d * θ⁻¹, by rw [inv_mul_cancel_right, MulEquiv.apply_symm_apply]⟩
    obtain ⟨w, o, φ, gal⟩ := double_coset h v (restrict_mem d)
    obtain ⟨f, hf⟩ := exists_restrict (F := F) gal
    obtain ⟨t, ht⟩ := exists_restrict (F := k) (mem_gal φ)
    refine ⟨w, o, φ, (ρ' f).val, q, fun a => .trans ?_ (e a)⟩
    rw [← ht, matrixOf_restrict, mul, ← mul_assoc, ← key f (s w * t⁻¹ * d) (by
      change (s w).restrictScalars ℚ * (t.restrictScalars ℚ)⁻¹ * d.restrictScalars ℚ = _
      rw [ht, (hj w o).2.1, hf]), show t * (s w)⁻¹ * (s w * t⁻¹ * d * θ) = d * θ by group]
    rfl
  choose w o φ B q col using col
  have M := isExtended_matrixOf τ'
  refine b.span along M.mul M.one (fun p => (hj _ (o p)).2.2.1) (fun p => (hj _ (o p)).2.2.2) col fun p a => zero _ ?_
  rw [Matrix.map_mul]
  exact le_iSup₂_of_le (w p) (o p) (le_iSup_of_le a le_rfl)

theorem moreAbove : SubquotientsInductionsAboveEll := fun _ _ _ _ _ _ _ _ g => ⟨fun _ => subquotient_above g, fun _ _ _ _ => induced_above g⟩

end MainClauses.ArithmeticGeometry.Rest.WeilDeligneOperations₂
