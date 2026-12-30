import Gln.Results.Clauses.GaloisRepresentations.LGroup.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Matrix

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.InducedRepresentationBlocks
open MainClauses.ArithmeticGeometry
open System.Induce (ext ext_res ext_mul ext_of_notMem)

section
variable {H G E : Type} [Group H] [Group G] [Field E] {r n : ℕ} {res : H →* G} (ρ : H →* GL (Fin r) E) (e : (G ⧸ res.range) × Fin r ≃ Fin n)

def blocks (u v : G ⧸ res.range → G) (g : G) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => ext res ρ ((u (e.symm i).1)⁻¹ * g * v (e.symm j).1) (e.symm i).2 (e.symm j).2

theorem blocks_mul (inj : Function.Injective res) (u v : G ⧸ res.range → G) {w : G ⧸ res.range → G} (hw : ∀ x, (w x : G ⧸ res.range) = x) (g h : G) :
    blocks ρ e u w g * blocks ρ e w v h = blocks ρ e u v (g * h) := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨⟨x, a⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨y, b⟩, rfl⟩ := e.surjective j
  have : Finite (G ⧸ res.range) := .of_injective (fun z => e (z, a)) fun _ _ k => congrArg Prod.fst (e.injective k)
  have := Fintype.ofFinite (G ⧸ res.range)
  rw [mul_apply, ← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single ((h * v y : G) : G ⧸ res.range)]
  · obtain ⟨s, hs⟩ := QuotientGroup.eq.1 (hw ((h * v y : G) : G ⧸ res.range))
    simp only [blocks, of_apply, e.symm_apply_apply]
    rw [← mul_apply, mul_assoc _ h, ← hs, ext_res inj, ← ext_mul inj, hs]
    congr 1
    group
  · intro z _ k
    simp only [blocks, of_apply, e.symm_apply_apply]
    rw [ext_of_notMem (u := (w z)⁻¹ * h * v y) fun m => k ((hw z).symm.trans (QuotientGroup.eq.2 (mul_assoc _ h _ ▸ m)))]
    simp
  · simp

theorem blocks_one (inj : Function.Injective res) {w : G ⧸ res.range → G} (hw : ∀ x, (w x : G ⧸ res.range) = x) : blocks ρ e w w 1 = 1 := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨⟨x, a⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨y, b⟩, rfl⟩ := e.surjective j
  simp only [blocks, of_apply, e.symm_apply_apply, mul_one]
  by_cases k : x = y
  · subst k
    rw [inv_mul_cancel, ← map_one res, ext_res inj, map_one, Units.val_one]
    simp [one_apply]
  · rw [ext_of_notMem fun m => k ((hw x).symm.trans ((QuotientGroup.eq.2 m).trans (hw y))), Matrix.zero_apply,
      one_apply_ne fun m => k (congrArg Prod.fst (e.injective m))]

variable {ρ} {H' G' : Type} [Group H'] [Group G'] {res' : H' →* G'} {τ : G →* GL (Fin n) E}

theorem induced_move (inj : Function.Injective res) (α : H' ≃* H) (β : G' ≃* G) (c : ∀ s, β (res' s) = res (α s)) (h : IsInduced res ρ τ) :
    ∃ τ' : G' →* GL (Fin n) E, IsInduced res' (ρ.comp α.toMonoidHom) τ' ∧ ∃ T, ∀ g, τ' g = T * τ.comp β.toMonoidHom g * T⁻¹ := by
  obtain ⟨e, he⟩ := h
  have inj' : Function.Injective res' := fun a b k => α.injective (inj ((c a).symm.trans ((congrArg β k).trans (c b))))
  have mem (z) : z ∈ res'.range ↔ β z ∈ res.range :=
    ⟨fun ⟨s, k⟩ => ⟨α s, k ▸ (c s).symm⟩, fun ⟨s, k⟩ => ⟨α.symm s, β.injective (by rw [c, α.apply_symm_apply, k])⟩⟩
  have ex (z) : ext res ρ (β z) = ext res' (ρ.comp α.toMonoidHom) z := by
    by_cases k : z ∈ res'.range
    · obtain ⟨s, rfl⟩ := k
      rw [c, ext_res inj, ext_res inj']
      rfl
    · rw [ext_of_notMem k, ext_of_notMem (mt (mem z).2 k)]
  let q : G' ⧸ res'.range ≃ G ⧸ res.range := Quotient.congr β.toEquiv fun a b =>
    QuotientGroup.leftRel_apply.trans (((mem _).trans (by rw [map_mul, map_inv]; rfl)).trans QuotientGroup.leftRel_apply.symm)
  let u (x : G ⧸ res.range) : G := β (q.symm x).out
  have hu (x) : (u x : G ⧸ res.range) = x := (congrArg q (QuotientGroup.out_eq' (q.symm x))).trans (q.apply_symm_apply x)
  have ho (x : G ⧸ res.range) : (x.out : G ⧸ res.range) = x := QuotientGroup.out_eq' x
  have val (g) : (τ g).val = blocks ρ e Quotient.out Quotient.out g := Matrix.ext fun i j => by
    obtain ⟨⟨x, a⟩, rfl⟩ := e.surjective i
    obtain ⟨⟨y, b⟩, rfl⟩ := e.surjective j
    simp only [blocks, of_apply, e.symm_apply_apply]
    exact he g x y a b
  let T : GL (Fin n) E := ⟨blocks ρ e u Quotient.out 1, blocks ρ e Quotient.out u 1,
    by rw [blocks_mul ρ e inj _ _ ho, mul_one, blocks_one ρ e inj hu], by rw [blocks_mul ρ e inj _ _ hu, mul_one, blocks_one ρ e inj ho]⟩
  refine ⟨(MulAut.conj T).toMonoidHom.comp (τ.comp β.toMonoidHom), ⟨(q.prodCongr (.refl _)).trans e, fun g x y a b => ?_⟩, T, fun _ => rfl⟩
  change (blocks ρ e u Quotient.out 1 * (τ (β g)).val * blocks ρ e Quotient.out u 1) (e (q x, a)) (e (q y, b)) = ext res' (ρ.comp α.toMonoidHom) _ a b
  rw [val, blocks_mul ρ e inj _ _ ho, blocks_mul ρ e inj _ _ ho, one_mul, mul_one, ← ex, map_mul, map_mul, map_inv]
  simp only [blocks, of_apply, e.symm_apply_apply, u, q.symm_apply_apply]
end

theorem sum_emb {l k L F M : Type} [Field l] [Field k] [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F] [AddCommMonoid M] {i : l →+* k} {s : l ≃+* L} {σ : k ≃+* F}
    (c : ∀ a, σ (i a) = algebraMap L F (s a)) (E : AlgebraicClosure L →+* ℂ) (f : (k →+* ℂ) → M) (S : Finset (k →+* ℂ))
    (hS : ∀ τ, τ ∈ S ↔ τ.comp i = E.comp ((algebraMap L _).comp s.toRingHom)) :
    ∑ t : F →ₐ[L] AlgebraicClosure L, f (E.comp (t.toRingHom.comp σ.toRingHom)) = ∑ τ ∈ S, f τ := by
  refine Finset.sum_bij (fun t _ => E.comp (t.toRingHom.comp σ.toRingHom)) (fun t _ => (hS _).2 (RingHom.ext fun a => congrArg E ((congrArg t (c a)).trans (t.commutes _))))
    (fun t _ t' _ k => AlgHom.ext (σ.surjective.forall.2 fun a => E.injective (RingHom.congr_fun k a))) (fun φ m => ?_) fun _ _ => rfl
  letI : Algebra L ℂ := (E.comp (algebraMap L _)).toAlgebra
  let E' : AlgebraicClosure L →ₐ[L] ℂ := ⟨E, fun _ => rfl⟩
  let φ' : F →ₐ[L] ℂ := ⟨φ.comp σ.symm.toRingHom, s.surjective.forall.2 fun a =>
    (congrArg φ ((congrArg σ.symm (c a).symm).trans (σ.symm_apply_apply _))).trans (RingHom.congr_fun ((hS φ).1 m) a)⟩
  obtain ⟨t, e⟩ := ((Fintype.bijective_iff_injective_and_card fun t : F →ₐ[L] AlgebraicClosure L => E'.comp t).2
    ⟨fun t t' k => AlgHom.ext fun a => E.injective (AlgHom.congr_fun k a), by rw [AlgHom.card, AlgHom.card]⟩).2 φ'
  exact ⟨t, Finset.mem_univ t, RingHom.ext fun a => (AlgHom.congr_fun e (σ a)).trans (congrArg φ (σ.symm_apply_apply a))⟩

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {i : CharactersWithLocalConditions.Qb ≃ₐ[k] AlgebraicClosure k} {ℓ n : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ ρ' : FunctorialOperations.Rep k ℓ n} {A B : AutomorphicTensorProduct.Isob k}

theorem conj (q : ∃ T, ∀ g, ρ' g = T * ρ g * T⁻¹) (c : FunctorialOperations.Corresponds i σ ρ A) : FunctorialOperations.Corresponds i σ ρ' A :=
  have x := LGroupGaloisRepresentations.of_isomorphic q c.geometric c.semisimple
  (((exactLifts.2.2.1 k i ℓ σ).2 _ _ x.1 x.2).2 _).2 (IsobaricReciprocityDirectSums.matches_of_isomorphic c.weak q)

theorem conj_iff (q : ∃ T, ∀ g, ρ' g = T * ρ g * T⁻¹) : FunctorialOperations.Corresponds i σ ρ A ↔ FunctorialOperations.Corresponds i σ ρ' A :=
  ⟨conj q, conj (q.elim fun T e => ⟨T⁻¹, fun g => by rw [e]; group⟩)⟩

theorem form_unique (a : FunctorialOperations.Corresponds i σ ρ A) (b : FunctorialOperations.Corresponds i σ ρ B) : A = B := ((exactLifts.2.2.1 k i ℓ σ).2 _ _ a.1 a.2).1.unique a b

theorem pure_model (c : FunctorialOperations.Corresponds i σ ρ A) (w : ℤ) :
    IsPure σ (ρ.comp i.autCongr.toMonoidHom) w ↔ ∀ π ∈ A, (π.f.twAbs (-(-(w : ℝ) / 2) : ℝ)).Unitary := by
  have e : (ρ.comp i.autCongr.toMonoidHom).comp i.autCongr.symm.toMonoidHom = ρ := MonoidHom.ext fun g => congrArg ρ (i.autCongr.apply_symm_apply g)
  have g : IsGeometric ((ρ.comp i.autCongr.toMonoidHom).comp i.autCongr.symm.toMonoidHom) := e.symm ▸ c.geometric
  obtain ⟨wt, x⟩ := c.exact
  have u (π) (m : π ∈ A) : (π.f.twAbs ((wt π : ℂ) / 2)).Unitary := by
    obtain ⟨π₀, u, eq, -⟩ := x.tempered π m
    have : π.f.twAbs ((wt π : ℂ) / 2) = π₀ := Subtype.ext (by rw [AutomorphicRepresentationsGL.Cusp.twAbs_val, eq])
    exact this ▸ u.2
  rw [show ((-(-(w : ℝ) / 2) : ℝ) : ℂ) = w / 2 by push_cast; ring]
  refine ⟨fun p π m => (PureGeometricRepresentations.st_members PureGeometricRepresentations.st_geo LocalLanglandsTheory.compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ k i ℓ σ n _ A wt g x).2.1 w p π m ▸ u π m,
    fun p => DualFunctionalEquation.isPure_of_exact i LocalLanglandsTheory.compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ g x fun π m => ?_⟩
  have := CyclicBaseChange.ExponentSymmetry.x_zero LocalLanglandsTheory.compatibilityPrerequisites_holds.inn _ π.2 (p π m) (wt π / 2 - w / 2) (by
    rw [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, show (w : ℂ) / 2 + ((wt π / 2 - w / 2 : ℝ) : ℂ) = wt π / 2 by push_cast; ring]
    exact u π m)
  exact Int.cast_injective (α := ℝ) (by linarith)

end SectionsAndComplements.Close.FunctorialLifts.InducedRepresentationBlocks
