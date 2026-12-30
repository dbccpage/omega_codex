import Gln.Results.AllFields.BlockLifts.IndependenceOfSplitting
import Gln.Results.Clauses.GaloisRepresentations.LGroup.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.BlockLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob)
open SatakeAux

section
variable {R : Type} [Field R] {k : Fld} {s : ℕ} {E : Fin s → Fld} {n : Fin s → ℕ} (σ : R ≃+* ℂ)
def fromComplex : ComplexLGroup k E n →* LGroupOver R k E n where
  toFun a := ⟨fun i t => GeneralLinearGroup.map σ.symm.toRingHom (a.left i t), a.right⟩
  map_one' := SemidirectProduct.ext (funext₂ fun _ _ => map_one (GeneralLinearGroup.map σ.symm.toRingHom)) rfl
  map_mul' _ _ := SemidirectProduct.ext (funext₂ fun _ _ => map_mul (GeneralLinearGroup.map σ.symm.toRingHom) _ _) rfl

theorem to_from (a : ComplexLGroup k E n) : toComplex σ.toRingHom (fromComplex σ a) = a :=
  SemidirectProduct.ext (funext₂ fun _ _ => Units.ext (Matrix.ext fun _ _ => σ.apply_symm_apply _)) rfl

theorem from_to (a : LGroupOver R k E n) : fromComplex σ (toComplex σ.toRingHom a) = a :=
  SemidirectProduct.ext (funext₂ fun _ _ => Units.ext (Matrix.ext fun _ _ => σ.symm_apply_apply _)) rfl
end

theorem attached (sp : Splittings) (B : BuzzardGee) : Attached := fun k _ s E _ h ℓ _ c j σ A n => by
  refine ⟨fun ρ ⟨τ, _, co⟩ => ⟨(((sp k s E h).2 A).1 n).2 fun i => (co i).exact.choose_spec.rank, fun S =>
    (B k _ _ (fun _ => h _) ℓ c _ σ _).1 _ fun b => ⟨fun π m => (co _).algebraic π (Multiset.mem_of_le (S.isSplitting.le b) m), rank_twist ..⟩⟩, fun S ρ' att => ?_⟩
  let ρ₀ : Admissible (PadicAlgCl ℓ) k E n := ⟨(fromComplex σ).comp (S.β.comp ((toComplex σ.toRingHom).comp ρ'.1)), fun g => (S.isBlockEmbedding.right _).trans (ρ'.2 g)⟩
  have e (g) : toComplex σ.toRingHom (ρ₀.1 g) = S.β (toComplex σ.toRingHom (ρ'.1 g)) := to_from σ _
  have geo := (((B k _ _ (fun _ => h _) ℓ c _ σ _).2 ρ').2 _ att).2.1
  replace B := (B k s E h ℓ c j σ n).2 ρ₀
  obtain ⟨A', att', -⟩ := B.1 fun m r alg => by
    rw [show composite c σ ρ₀ r = composite c σ ρ' (r.comp S.β) from MonoidHom.ext fun g => congrArg (fun a => GeneralLinearGroup.map σ.symm.toRingHom (r a)) (e _)]
    exact geo m _ (S.isBlockEmbedding.algebraic alg)
  suffices A' = A from ⟨ρ₀, e, (B.2 A (this ▸ att')).2.2.1⟩
  obtain ⟨τ, en, co⟩ := att'
  obtain ⟨τ', en', co'⟩ := att
  have key {F : Fld} [NumberField F] (le : k ≤ F) {j : Qb ≃ₐ[F] AlgebraicClosure F} {N : ℕ} {τ : FunctorialOperations.Rep F ℓ N} {Y : Isob F} (co : Corresponds j σ τ Y) (φ : Gal k → GL (Fin N) (PadicAlgCl ℓ))
      (en : ∀ g (γ : Gal k), (γ : GQ) = gal j g → τ g = φ γ) : ∀ᶠ w in cofinite, ∀ (g : Gal k) d, (g : GQ) ∈ (ptV F w).W →
        (GeneralLinearGroup.map σ.toRingHom (φ g)).val.trace = characterAt Y (ptV F w).P g d := by
    filter_upwards [good co (R := (GeneralLinearGroup.map σ.toRingHom).comp (τ.comp (gal j).symm.toMonoidHom)) fun g =>
      congrArg (fun a => (τ a).val.map σ) ((gal j).symm_apply_apply g)] with w gd g d m
    have q := ((weil.le (ptV F w)).2 m).2
    rw [← en _ g (congrArg Subtype.val ((gal j).apply_symm_apply ⟨_, q⟩).symm)]
    exact gd.char ⟨_, q⟩ d m
  refine funext fun i => eq_of_recF ?_
  have each (b : {b // S.p b = i}) : ∀ᶠ w in cofinite, ∀ (g : Gal k) d, (g : GQ) ∈ (ptV (E i) w).W →
      ((toComplex σ.toRingHom (ρ'.1 g)).left b (1 : Gal k)).val.trace = characterAt ((S.f b).map (normTwist (S.x b))) (ptV (E i) w).P g d := by
    obtain ⟨b, rfl⟩ := b
    exact key (h _) (co' b) _ (en' b)
  filter_upwards [key (h i) (co i) _ (en i), eventually_all.2 each] with w a b
  refine characters.1 _ _ _ fun g m d => (characterAt_ptV _ w g d).symm.trans (.trans ?_ (characterAt_ptV _ w g d))
  let γ : Gal k := ⟨g, k.fixingSubgroup_le (h i) ((weil.le (ptV (E i) w)).2 m).2⟩
  refine (a γ d m).symm.trans ((congrArg (fun y : ComplexLGroup k E n => (y.left i (1 : Gal k)).val.trace) (e γ)).trans ?_)
  rw [S.isBlockEmbedding.trace_block, S.isSplitting.sum (fun _ B => characterAt B (ptV (E i) w).P g d) (fun _ => characterAt_zero ..) fun _ _ _ => characterAt_add ..]
  exact Finset.sum_congr rfl fun j q => b ⟨j, (Finset.mem_filter.1 q).2⟩ γ d m

theorem satake (at' : Attached) (sa : LGroupGaloisRepresentations.Satake) : Satake := fun k _ s E _ h ℓ _ c j σ A n S ρ att => by
  obtain ⟨ρ', att'⟩ := ((at' k s E h ℓ c j σ A n).1 ρ att).2 S
  obtain ⟨ρ₀, e, q⟩ := (at' k s E h ℓ c j σ A n).2 S ρ' att'
  obtain ⟨a, one, q⟩ := (q ρ).1 att
  filter_upwards [sa k _ _ (fun _ => h _) ℓ c _ σ S.f S.x ρ' S.isSplitting.1 att', eventually_all.2 fun i => (BaseChangeAndInduction.ev_ov' (h := h i)).1 (SolubleTowers.LocalFactorInductivity₂.ram_ae (h i))] with v H ram
  refine ⟨fun g m => ?_, fun l => ?_⟩
  · have e' : toComplex σ.toRingHom (ρ'.1 g) = ⟨1, g⟩ :=
      SemidirectProduct.ext (funext₂ fun b y => (congrArg (fun z => GeneralLinearGroup.map σ.toRingHom (z b y)) (H.1 g m)).trans (map_one _)) (ρ'.2 g)
    have e₀ : ρ₀.1 g = ⟨1, g⟩ := by
      rw [← from_to σ (ρ₀.1 g), e, e', S.isBlockEmbedding.galois]
      exact SemidirectProduct.ext (funext₂ fun _ _ => map_one (GeneralLinearGroup.map σ.symm.toRingHom)) rfl
    have comm : a * ⟨1, g⟩ = ⟨1, g⟩ * a := SemidirectProduct.ext (funext₂ fun i y => by
      obtain ⟨u, w, rfl, e, o⟩ := exists_rep (h i) v y
      have m' : (u : GQ)⁻¹ * g * u ∈ LocalInertiaGroup (E i) (ptV (E i) w).P := Subgroup.relIndex_eq_one.1 (ram i w e) (o.memI.2 (by
        rw [show (u : GQ)⁻¹⁻¹ * ((u : GQ)⁻¹ * g * u) * (u : GQ)⁻¹ = g by group]; exact m))
      show a.left i u * 1 = 1 * a.left i (g⁻¹ • (u : Emb k (E i)))
      rw [(FunctorialityConsequences.fix_iff g u u).2 m'.2, mul_one, one_mul]) (by
      rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, one, mul_one, one_mul])
    rw [q, e₀, comm, mul_inv_cancel_right]
  obtain ⟨b, one', H⟩ := H.2 l
  refine ⟨toComplex σ.toRingHom a * S.β b, ?_, fun g => ?_⟩
  · rw [SemidirectProduct.mul_right, S.isBlockEmbedding.right, one', mul_one]
    exact one
  · rw [q, map_mul, map_mul, map_inv, e, H, map_mul, map_mul, map_inv]
    group

theorem corresponds_iso {F : Fld} [NumberField F] {c : Qb ≃ₐ[F] AlgebraicClosure F} {ℓ m : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {τ τ' : FunctorialOperations.Rep F ℓ m} {Y : Isob F}
    (q : ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic τ τ') (a : Corresponds c σ τ Y) : Corresponds c σ τ' Y :=
  have ⟨x, y⟩ := of_isomorphic q a.geometric a.semisimple
  (((exactLifts.2.2.1 F c ℓ σ).2 _ _ x y).2 _).2
    (((isobaricReciprocity.2 F c ℓ σ).representation_unique _ τ τ' Y a.geometric.continuous a.semisimple x.continuous y a.weak).2 q)

theorem functorial (at' : Attached) (fu : LGroupGaloisRepresentations.Functorial) (C : ComplexLifts) (al : Algebraic) : Functorial := fun k _ s E _ h ℓ _ c j σ A n S ρ att m r alg => by
  obtain ⟨ρ', att'⟩ := ((at' k s E h ℓ c j σ A n).1 ρ att).2 S
  obtain ⟨ρ₀, e, q⟩ := (at' k s E h ℓ c j σ A n).2 S ρ' att'
  obtain ⟨a, -, q⟩ := (q ρ).1 att
  have alg' := S.isBlockEmbedding.algebraic alg
  obtain ⟨lift, irr, -⟩ := fu k _ _ (fun _ => h _) ℓ c _ σ S.f S.x ρ' S.isSplitting.1 att' m _ alg'
  let T := GeneralLinearGroup.map σ.symm.toRingHom (r (toComplex σ.toRingHom a))
  have iso (g) : composite c σ ρ r g = T * composite c σ ρ' (r.comp S.β) g * T⁻¹ := by
    show GeneralLinearGroup.map σ.symm.toRingHom (r (toComplex σ.toRingHom (ρ.1 (gal c g)))) = _
    simp only [q, map_mul, map_inv, e]
    rfl
  have key (Y) : Corresponds c σ (composite c σ ρ r) Y ↔ IsComplexLift S.f S.x (r.comp S.β) Y :=
    .trans ⟨corresponds_iso ⟨T⁻¹, fun g => by rw [iso]; group⟩, corresponds_iso ⟨T, iso⟩⟩ (lift Y)
  refine ⟨key, irr, fun w Y z y => ?_⟩
  obtain ⟨wt, ex⟩ := ((key Y).2 y).exact
  obtain ⟨-, ⟨r₀, form⟩, -, C⟩ := ((C k _ _ S.f fun b => ⟨h _, S.isSplitting.1 b⟩).2.2.2 S.x).2 m _ ((al k _ _ (fun _ => h _) _ m _).1 alg')
  obtain ⟨Y₀, y₀, -, -, rfl, -⟩ := (C Y y).2 r₀ (-(w / 2)) form fun u => (z u).trans (by push_cast; ring_nf)
  refine ex.congr_weight fun π mem => Int.cast_injective (α := ℝ) ?_
  have := weight y₀.1 ex π mem
  linarith

theorem result : Result :=
  have ⟨_, _, _, al, _, _, _, B, sa, fu, _⟩ := lGroups.2
  have ⟨_, _, _, _, _, C, ag, _⟩ := exactLifts.2
  have sp := splittings ag
  have at' := attached sp B
  ⟨embeddings, sp, lifts C al sp, at', satake at' sa, functorial at' fu C al⟩

end SectionsAndComplements.Close.BlockLifts
