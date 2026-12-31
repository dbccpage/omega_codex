import Gln.Results.AllFields.TensorInduction.IsobaricSums

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.TensorInduction₂
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (Isob dualI twI)
open BaseChangeAndInduction (cjI)
open Ex Function
open BaseChangeAndInduction (pE)

variable {k K : Fld} [NumberField k] [NumberField K] {ℓ m : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {c c' : Qb ≃ₐ[k] AlgebraicClosure k} {j : Qb ≃ₐ[K] AlgebraicClosure K} {B : Isob K} {Y : Isob k}

theorem of_iso {τ τ' : FunctorialOperations.Rep k ℓ m} (a : Corresponds c σ τ Y) (q : ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic τ τ') : Corresponds c' σ τ' Y := by
  obtain ⟨x, y⟩ := of_isomorphic q a.geometric a.semisimple
  exact (((exactLifts.2.2.1 k c' ℓ σ).2 _ _ x y).2 _).2 (((isobaricReciprocity.2 k c ℓ σ).representation_unique _ τ τ' Y a.geometric.continuous a.semisimple x.continuous y a.weak).2 q)

variable (S : PrimeCharacterConditions) (h : k ≤ K)
include S h

theorem attached {ρ : Admissible (PadicAlgCl ℓ) k (fun _ : Fin 1 => K) fun _ => AutomorphicTensorProduct.rank B} (a : IsAttached (fun _ => j) σ ρ fun _ => B) {r : _ →* GL (Fin m) ℂ} (as : IsAsai r 0 1) :
    Corresponds c σ (composite c' σ ρ r) Y ↔ IsTensorInduction k 1 B Y := by
  have alg : IsLAlgebraic B := a.elim fun _ a => (a.2 0).algebraic
  have BG := lGroups.2.2.2.2.2.2.2.2.1
  obtain ⟨s, b, f, x, v, u, hv, tr, -⟩ := levi S k 1 (fun _ => K) (fun _ => h) fun _ => B
  obtain ⟨ρ₀, a₀⟩ := (BG k s (fun _ => K) (fun _ => h) ℓ c' (fun _ => j) σ fun i => AutomorphicTensorProduct.rank (f i)).1 (fun i => (f i).map (normTwist (x i)))
    fun i => ⟨fun π p => alg π (Multiset.mem_of_le (u i).2.2 p), rank_twist ..⟩
  obtain ⟨ρ₁, -, a₁, key⟩ := lGroupsMore.2.2.2.1 k s (fun _ => K) (fun _ => h) ℓ c' (fun _ => j) σ f x ρ₀ (fun i => (u i).1) a₀ 1 (fun _ => K) _ v (fun _ => j) (fun _ => h) hv
  replace a₁ := (a₁ _).2 tr
  have iso {ρ ρ' : Admissible (PadicAlgCl ℓ) k (fun _ : Fin 1 => K) fun _ => AutomorphicTensorProduct.rank B} (a : IsAttached (fun _ => j) σ ρ fun _ => B) (a' : IsAttached (fun _ => j) σ ρ' fun _ => B) :
      ReciprocityAllWeights.GaloisAwayFromEll.Isomorphic (composite c' σ ρ r) (composite c' σ ρ' r) := by
    obtain ⟨z, -, e⟩ := ((((BG k 1 (fun _ => K) (fun _ => h) ℓ c' (fun _ => j) σ _).2 ρ).2 _ a).2.2.1 ρ').1 a'
    let F := (GeneralLinearGroup.map σ.symm.toRingHom).comp (r.comp (toComplex σ.toRingHom))
    refine ⟨F z, fun g => ?_⟩
    show F (ρ'.1 (gal c' g)) = F z * F (ρ.1 (gal c' g)) * (F z)⁻¹
    rw [e, map_mul, map_mul, map_inv]
  refine Iff.trans ⟨fun y => of_iso y (iso a a₁), fun y => of_iso y (iso a₁ a)⟩ ((key m r Y (((LGroupGaloisRepresentations.representations k 1 (fun _ => K) (fun _ => h) _ 0).2.2 m r).2 1 as).2.1).trans ?_)
  exact afterTransfers S k 1 (fun _ => K) (fun _ => h) _ 0 1 m r as s _ f x v _ (fun i => ⟨h, (u i).1⟩) hv tr Y

theorem weights {ρ : FunctorialOperations.Rep K ℓ (AutomorphicTensorProduct.rank B)} {τ : FunctorialOperations.Rep k ℓ m} (co : Corresponds j σ ρ B) (cτ : Corresponds c σ τ Y) (y : IsTensorInduction k 1 B Y) (e : Qb →+* PadicAlgCl ℓ) :
    let P (a : Emb k K → Fin (AutomorphicTensorProduct.rank B) → ℤ) := ∀ t, Weights j ρ (e.comp ((t.out : GQ) : Qb →+* Qb)) (Finset.univ.val.map (a t))
    (∃ a, P a) ∧ ∀ a, P a → Weights c τ e (∑ᶠ p : Emb k K → Fin (AutomorphicTensorProduct.rank B), {∑ᶠ t, a t (p t)}) := by
  intro P
  obtain ⟨s, m, f, x, β, r, hf, hβ, tr, as, y⟩ := unpack S h y
  obtain ⟨-, L, ⟨l⟩, -⟩ := exactLifts.2.2.2.2.2.2.1 k s (fun _ => K) f hf
  obtain ⟨e', ε, w, lies, key⟩ := CocharAux.exists_over k (σ.toRingHom.comp e)
  obtain ⟨l, rfl⟩ := CocharAux.exists_parameters L l w e' lies
  have wt (t : Gal k) (a) : Weights j ρ (e.comp ((t : GQ) : Qb →+* Qb)) a ↔ a.map (Int.cast : ℤ → ℂ) = (pE B (along (l.e w) t K)).map fun q : ℤ × ℂ => -(q.2 + ε * q.1 / 2) :=
    (FunctorialOperations.st_weights _ j ℓ _ σ _ _ co _ a).trans (by rw [← key]; rfl)
  have val (t : Emb k K) (u) : ((β (normTwistComplex x l w u)).left 0 t).val.trace = ((pE B (along (l.e w) t.out K)).map fun q => chC q.1 q.2 u).sum := by
    have := (tr l 0 t.out).2.2 w u
    rwa [QuotientGroup.out_eq'] at this
  refine ⟨?_, fun a ha => (FunctorialOperations.st_weights k c ℓ _ σ _ Y cτ e _).2 (.trans ?_ (key k Y 1).symm)⟩
  · refine Classical.axiomOfChoice (r := fun (t : Emb k K) (a : Fin (AutomorphicTensorProduct.rank B) → ℤ) => Weights j ρ (e.comp ((t.out : GQ) : Qb →+* Qb)) (Finset.univ.val.map a)) fun t => ?_
    obtain ⟨z, own, -⟩ := (co.exact.choose_spec.weights (e.comp ((t.out : GQ) : Qb →+* Qb))).1
    have a := congrArg Multiset.card ((wt _ z).1 own)
    have b : ((β (normTwistComplex x l w 1)).left 0 t).val.trace = ((pE B (along (l.e w) t.out K)).map fun q => Arch.ch q 1).sum := val t 1
    rw [show normTwistComplex x l w 1 = 1 by simp [normTwistComplex, Std.central_zero], map_one, show ((1 : RestrictionOfScalarsLGroup k K (AutomorphicTensorProduct.rank B)).left 0 t).val = 1 from rfl] at b
    simp only [map_one, trace_one, Multiset.map_const', Multiset.sum_replicate, nsmul_one, Nat.cast_inj] at b
    rw [Multiset.card_map, Multiset.card_map, ← b] at a
    obtain ⟨p, rfl, -⟩ := FunctorialOperations.Galois.exists_enum (fun _ => ()) (fun _ : Fin (AutomorphicTensorProduct.rank B) => ()) Finset.univ z (by
      rw [Multiset.map_const', Multiset.map_const', a]
      rfl)
    exact ⟨p, own⟩
  choose p hp hq using fun t => FunctorialOperations.Galois.exists_enum _ _ _ _ (((wt _ _).1 (ha t)).symm.trans (Multiset.map_map ..))
  have eq : pE Y w.embedding = Finset.univ.val.map fun z : Emb k K → Fin (AutomorphicTensorProduct.rank B) => ∑ t, p t (z t) := Arch.complex_parameter_eq_of_character_eq _ _ fun u => by
    have prod (T : Finset (Emb k K)) (q : Emb k K → ℤ × ℂ) : chC (∑ t ∈ T, q t).1 (∑ t ∈ T, q t).2 u = ∏ t ∈ T, chC (q t).1 (q t).2 u := by
      induction T using Finset.induction_on with
      | empty => simp [chC]
      | insert t T n ih => rw [Finset.sum_insert n, Finset.prod_insert n, Prod.fst_add, Prod.snd_add, Arch.chC_add, ih]
    refine ((y l).2.2 w u).symm.trans ((((((LGroupGaloisRepresentations.representations k 1 (fun _ => K) (fun _ => h) _ 0).2.2 m r).2 1 as).2.2.2 (β (normTwistComplex x l w u))).1 fun t => ?_).trans ?_)
    · rw [hβ.1, show (normTwistComplex x l w u).right = 1 from (mul_one _).trans (l.isInf w u).1, one_smul]
    · simp only [finprod_eq_prod_of_fintype, val, hp, Multiset.map_map, comp_def, prod]
      exact Fintype.prod_sum fun t b => chC (p t b).1 (p t b).2 u
  rw [lies, eq, finsum_eq_sum_of_fintype, Finset.sum_eq_multiset_sum, ← comp_def singleton, ← Multiset.map_map, Multiset.sum_map_singleton, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [comp_def, finsum_eq_sum_of_fintype, Prod.fst_sum, Prod.snd_sum, Int.cast_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun t _ => (hq t _ (Finset.mem_univ _)).symm

attribute [local instance 2000] Group.toDivisionMonoid

omit S [NumberField k] in
theorem exists_cocycle {n : ℕ} {ρ : FunctorialOperations.Rep K ℓ n} (co : Corresponds j σ ρ B) {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure k/k)} (rs : IsRestriction h res) :
    ∃ (c' : Qb ≃ₐ[k] AlgebraicClosure k) (η : _ ⧸ res.range ≃ Emb k K) (ρ' : Admissible (PadicAlgCl ℓ) k (fun _ : Fin 1 => K) fun _ => n),
    IsAttached (fun _ => j) σ ρ' (fun _ => B) ∧ ∀ g, (g ∈ res.range ↔ (gal c' g : GQ) ∈ Gal K) ∧ ∀ x, η (g⁻¹ • x) = (gal c' g)⁻¹ • η x ∧
      ∃ z, res z = x.out⁻¹ * g * (g⁻¹ • x).out ∧ (ρ'.1 (gal c' g)).left 0 (η x) = ρ z := by
  obtain ⟨J, hJ, hr⟩ := rs
  have inj := System.Induce.injective hr
  obtain ⟨c', e⟩ : ∃ c' : Qb ≃ₐ[k] AlgebraicClosure k, ∀ g, (gal c' (res g) : GQ) = gal j g :=
    ⟨AlgEquiv.ofRingEquiv (f := j.toRingEquiv.trans J.symm) fun x => J.symm_apply_eq.2 ((j.commutes (IntermediateField.inclusion h x)).trans (hJ x).symm), fun g => AlgEquiv.ext fun x => by
      rw [Coef.gal_apply, Coef.gal_apply]
      exact congrArg j.symm ((hr g _).trans (congrArg g (J.apply_symm_apply _)))⟩
  have mem (g) : g ∈ res.range ↔ (gal c' g : GQ) ∈ Gal K := by
    refine ⟨?_, fun o => ⟨(gal j).symm ⟨_, o⟩, (gal c').injective (Subtype.ext (by rw [e, MulEquiv.apply_symm_apply]))⟩⟩
    rintro ⟨z, rfl⟩
    rw [e]
    exact (gal j z).2
  obtain ⟨η, hη⟩ : ∃ η : _ ⧸ res.range ≃ Emb k K, ∀ g : Gal(AlgebraicClosure k/k), η g = gal c' g := ⟨Quotient.congr (gal c').toEquiv fun a b => by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, mem, map_mul, map_inv]
    rfl, fun _ => rfl⟩
  have act (g : Gal(AlgebraicClosure k/k)) (x) : η (g⁻¹ • x) = (gal c' g)⁻¹ • η x := QuotientGroup.induction_on x fun x => by
    rw [MulAction.Quotient.smul_coe, hη, hη, smul_eq_mul, map_mul, map_inv, MulAction.Quotient.smul_coe, smul_eq_mul]
  have ex (g : Gal(AlgebraicClosure k/k)) (x : _ ⧸ res.range) : ∃ z, res z = x.out⁻¹ * g * (g⁻¹ • x).out := by
    rw [mul_assoc]
    refine (QuotientGroup.eq (s := res.range)).1 ?_
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_coe, QuotientGroup.out_eq', QuotientGroup.out_eq', smul_inv_smul]
  choose z hz using ex
  obtain ⟨ρ', val⟩ : ∃ ρ' : Admissible (PadicAlgCl ℓ) k (fun _ : Fin 1 => K) fun _ => n, ∀ g i x, (ρ'.1 (gal c' g)).left i (η x) = ρ (z g x) := by
    refine ⟨⟨.mk' (fun γ => ⟨fun _ t => ρ (z ((gal c').symm γ) (η.symm t)), γ⟩) fun γ γ' => SemidirectProduct.ext (funext₂ fun i t => ?_) rfl, fun _ => rfl⟩, fun g i x => ?_⟩
    · obtain ⟨g, rfl⟩ := (gal c').surjective γ
      obtain ⟨x, rfl⟩ := η.surjective t
      show ρ (z ((gal c').symm (gal c' g * γ')) (η.symm (η x))) = ρ (z ((gal c').symm (gal c' g)) (η.symm (η x))) * ρ (z ((gal c').symm γ') (η.symm ((gal c' g)⁻¹ • η x)))
      rw [← act, map_mul, MulEquiv.symm_apply_apply, η.symm_apply_apply, η.symm_apply_apply, ← map_mul]
      refine congrArg ρ (inj ?_)
      rw [map_mul, hz, hz, hz, _root_.mul_inv_rev, mul_smul]
      group
    · show ρ (z ((gal c').symm (gal c' g)) (η.symm (η x))) = _
      rw [MulEquiv.symm_apply_apply, η.symm_apply_apply]
  refine ⟨c', η, ρ', ?_, fun g => ⟨mem g, fun x => ⟨act g x, _, hz g x, val g 0 x⟩⟩⟩
  obtain ⟨κ, hκ⟩ := (QuotientGroup.eq (s := res.range)).1 (QuotientGroup.out_eq' ((1 : Gal(AlgebraicClosure k/k)) : _ ⧸ res.range))
  refine ⟨fun _ => ρ.comp (MulAut.conj κ).toMonoidHom, fun i g γ q => ?_, fun _ => of_iso co ⟨ρ κ, fun g => by rw [← map_inv, ← map_mul, ← map_mul]; rfl⟩⟩
  obtain rfl : γ = gal c' (res g) := Subtype.ext (q.trans (e g).symm)
  rw [← map_one (gal c'), ← hη, val]
  refine congrArg ρ (inj ?_)
  have fix : (res g)⁻¹ • ((1 : Gal(AlgebraicClosure k/k)) : _ ⧸ res.range) = (1 : Gal(AlgebraicClosure k/k)) := by
    rw [MulAction.Quotient.smul_coe]
    exact QuotientGroup.eq.2 ⟨g, by simp⟩
  rw [hz, fix]
  show res (κ * g * κ⁻¹) = _
  rw [map_mul, map_mul, map_inv, hκ, mul_one, inv_inv]

section
variable {n : ℕ} {ρ : FunctorialOperations.Rep K ℓ n} (co : Corresponds j σ ρ B) {res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure k/k)} (rs : IsRestriction h res)
omit S
include co rs

theorem exists_entries : ∃ (c' : Qb ≃ₐ[k] AlgebraicClosure k) (η : _ ⧸ res.range ≃ Emb k K) (ρ' : Admissible (PadicAlgCl ℓ) k (fun _ : Fin 1 => K) fun _ => n),
    IsAttached (fun _ => j) σ ρ' (fun _ => B) ∧ ∀ (m : ℕ) (r : RestrictionOfScalarsLGroup k K n →* GL (Fin m) ℂ) (b : _ ≃ Fin m), (∀ a p q, (r a).val (b p) (b q) = LGroupRepresentations.tens 0 a p q) → ∀ g p q,
      (composite c' σ ρ' r g).val (b p) (b q) = ∏ᶠ x, extend res (fun s => (ρ s).val (p (η x)) (q (η (g⁻¹ • x)))) 0 (x.out⁻¹ * g * (g⁻¹ • x).out) := by
  obtain ⟨c', η, ρ', att, all⟩ := exists_cocycle h co rs
  refine ⟨c', η, ρ', att, fun m r b hb g p q => ?_⟩
  let _ := Fintype.ofEquiv _ η.symm
  show σ.symm ((r (toComplex σ.toRingHom (ρ'.1 (gal c' g)))).val _ _) = _
  rw [hb, finprod_eq_prod_of_fintype]
  show σ.symm (∏ t, σ (((ρ'.1 (gal c' g)).left 0 t).val (p t) (q ((ρ'.1 (gal c' g)).right⁻¹ • t)))) = _
  rw [← map_prod, σ.symm_apply_apply, ← η.prod_comp, ρ'.2]
  refine Finset.prod_congr rfl fun x _ => ?_
  obtain ⟨act, z, hz, val⟩ := (all g).2 x
  rw [val, ← hz, (System.Induce.injective rs.choose_spec.2).extend_apply, act]

theorem exists_induced : ∃ τ : FunctorialOperations.Rep k ℓ (n ^ k.relfinrank K), IsTensorInduced res ρ τ := by
  obtain ⟨c', η, ρ', -, ent⟩ := exists_entries h co rs
  obtain ⟨r, b, hb⟩ := LGroupRepresentations.exists_rep (LGroupRepresentations.tens (k := k) (E := fun _ : Fin 1 => K) (n := fun _ => n) 0) (m := n ^ k.relfinrank K)
    (by rw [Fintype.card_fun, LGroupRepresentations.card_emb h, Fintype.card_fin])
  refine ⟨composite c' σ ρ' r, (η.arrowCongr (.refl _)).trans b, fun g p q => (ent _ r b hb g (p ∘ η.symm) (q ∘ η.symm)).trans ?_⟩
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem exists_composite {τ : FunctorialOperations.Rep k ℓ m} (t : IsTensorInduced res ρ τ) : ∃ (c' : Qb ≃ₐ[k] AlgebraicClosure k) (ρ' : Admissible (PadicAlgCl ℓ) k (fun _ : Fin 1 => K) fun _ => n)
    (r : _ →* GL (Fin m) ℂ), IsAttached (fun _ => j) σ ρ' (fun _ => B) ∧ IsAsai r 0 1 ∧ composite c' σ ρ' r = τ := by
  obtain ⟨c', η, ρ', att, ent⟩ := exists_entries h co rs
  obtain ⟨b, hb⟩ := t
  obtain ⟨b', e⟩ : ∃ b' : (Emb k K → Fin n) ≃ Fin m, ∀ p, b' p = b (p ∘ η) := ⟨(η.symm.arrowCongr (.refl _)).trans b, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : RestrictionOfScalarsLGroup k K n →* GL (Fin m) ℂ, ∀ a p q, (r a).val (b' p) (b' q) = LGroupRepresentations.tens 0 a p q :=
    ⟨((reindexAlgEquiv ℂ ℂ b').toMulEquiv.toMonoidHom.comp (LGroupRepresentations.tens (k := k) (E := fun _ : Fin 1 => K) (n := fun _ => n) 0)).toHomUnits, fun a p q => by
      show LGroupRepresentations.tens 0 a (b'.symm (b' p)) (b'.symm (b' q)) = _
      rw [b'.symm_apply_apply, b'.symm_apply_apply]⟩
  refine ⟨c', ρ', r, att, ⟨b', fun a p q => ?_⟩, MonoidHom.ext fun g => Units.ext (Matrix.ext fun p q => ?_)⟩
  · rw [hr, Units.val_one, Int.cast_one, ite_self, one_mul, finprod_eq_prod_of_fintype]
    rfl
  · obtain ⟨p, rfl⟩ := b'.surjective p
    obtain ⟨q, rfl⟩ := b'.surjective q
    rw [ent _ r b' hr, e, e, hb]
    simp only [Function.comp_apply]
end

omit h in
theorem galois : Galois := fun K _ j ℓ n _ σ ρ B co k _ c h => by
  obtain rfl : AutomorphicTensorProduct.rank B = n := co.exact.choose_spec.rank
  refine ⟨System.exists_restriction h, fun res rs => ⟨exists_induced h co rs, fun m τ t => ?_⟩⟩
  obtain ⟨c', ρ', r, att, as, rfl⟩ := exists_composite h co rs t
  obtain ⟨Y, y⟩ := (iff_character (B := B) S h as rfl).1
  exact ⟨fun _ => attached S h att as, weights S h co ((attached S h att as).2 y) y⟩

end MainClauses.ArithmeticGeometry.Rest.TensorInduction₂
