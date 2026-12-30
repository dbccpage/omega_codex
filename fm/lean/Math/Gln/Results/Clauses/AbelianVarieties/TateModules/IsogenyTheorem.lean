import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Filter Matrix Polynomial
open scoped Classical

namespace VFree

section algebra
variable {G k : Type} [Field k] {m m' n n' : ℕ}

theorem intertwiner {t : G → GL (Fin m) k} {t' : G → GL (Fin m') k} {r : G → GL (Fin n) k} {r' : G → GL (Fin n') k}
    (hs : Semisimple r) (h : Embeds t r) (h' : Embeds t' r') (he : Equivalent t t') (hm : 0 < m) :
    ∃ u : Matrix (Fin n') (Fin n) k, u ≠ 0 ∧ ∀ g, u * (r g).val = (r' g).val * u := by
  obtain ⟨j, hj, hjg⟩ := h
  obtain ⟨j', hj', hjg'⟩ := h'
  obtain ⟨e, he⟩ := he
  obtain ⟨W, hW, hc⟩ := hs (LinearMap.range j) (by
    rintro g _ ⟨x, rfl⟩
    exact ⟨_, hjg g x⟩)
  let q := LinearMap.linearProjOfIsCompl W j hj hc
  have hq : ∀ g y, q ((r g).val *ᵥ y) = (t g).val *ᵥ q y := by
    intro g y
    obtain ⟨⟨_, x, rfl⟩, w, rfl, -⟩ := Submodule.existsUnique_add_of_isCompl hc y
    have h1 : q ((r g).val *ᵥ (w : Fin n → k)) = 0 := LinearMap.linearProjOfIsCompl_apply_right' W j hj hc _ (hW g _ w.2)
    have h2 : q (w : Fin n → k) = 0 := LinearMap.linearProjOfIsCompl_apply_right' W j hj hc _ w.2
    have h3 : ∀ z, q (j z) = z := LinearMap.linearProjOfIsCompl_apply_left W j hj hc
    rw [Matrix.mulVec_add, map_add, map_add, h1, h2, ← hjg, h3, h3, add_zero, add_zero]
  let f : (Fin n → k) →ₗ[k] (Fin n' → k) := j' ∘ₗ e.toLinearMap ∘ₗ q
  have hf : ∀ y, f y = j' (e (q y)) := fun _ => rfl
  refine ⟨LinearMap.toMatrix' f, fun h0 => ?_, fun g => ?_⟩
  · have h1 : f = 0 := LinearMap.toMatrix'.injective (by rw [h0, map_zero])
    have h2 : f (j 1) = 0 := by rw [h1]; rfl
    rw [hf, LinearMap.linearProjOfIsCompl_apply_left W j hj hc, map_eq_zero_iff _ hj', map_eq_zero_iff _ e.injective] at h2
    exact one_ne_zero (congrFun h2 ⟨0, hm⟩)
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun y => ?_
    simp only [Matrix.toLin'_mul, LinearMap.comp_apply, Matrix.toLin'_toMatrix', Matrix.toLin'_apply]
    rw [hf, hf, hq, he, hjg']

theorem semisimple_of_irreducible {t : G → GL (Fin m) k} (h : Irreducible t) : Semisimple t := by
  intro V hV
  rcases h.2 V hV with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, fun g x hx => ?_, isCompl_top_bot⟩
    rw [(Submodule.mem_bot k).1 hx, Matrix.mulVec_zero]
    exact Submodule.zero_mem _

theorem trace_of_isomorphic {r r' : G → GL (Fin n) k} (h : Isomorphic r r') (g : G) : (r g).val.trace = (r' g).val.trace := by
  obtain ⟨A, hA⟩ := h
  rw [hA g, Units.val_mul, Units.val_mul, Matrix.trace_units_conj]
end algebra

variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime]

theorem embeds_of_constituent {A : AbelianVariety K} {lam : A.Centre → PadicAlgCl ℓ} {d n : ℕ} {t : Rep K ℓ n} (h : Constituent A lam d t) :
    ∃ T : Tate ℓ A, Embeds t T.bar := by
  obtain ⟨hd, -, T, j, hj, hjg, -⟩ := h
  let a : Fin d := ⟨0, hd⟩
  refine ⟨T, j ∘ₗ LinearMap.single (PadicAlgCl ℓ) (fun _ => Fin n → PadicAlgCl ℓ) a, hj.comp (Pi.single_injective (M := fun _ => Fin n → PadicAlgCl ℓ) a), fun σ x => ?_⟩
  refine Eq.trans ?_ (hjg σ (Pi.single a x))
  refine congrArg j (funext fun b => ?_)
  by_cases hb : b = a
  · subst hb
    simp
  · simp [Pi.single_eq_of_ne hb]

theorem polynomial_sum {r : ℕ} (β : Fin r → System K) (v : Place K) :
    ∏ i, polynomial (β i) 1 v = ((∑ i, β i v).map fun z => X - C ((√(v.asIdeal.absNorm : ℝ) : ℂ) ^ 1 * z)).prod := by
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  rfl

theorem sum_of_constituents (hblock : St_block_sum) (hsection : St_section) (hindex : St_index) (κ : PadicAlgCl ℓ →+* ℂ) {r : ℕ} (P : Fin r → Pair K ℂ)
    (β : Fin r → System K) (h : ∀ i, MatchesSystem (P i) (β i)) :
    ∃ (ψ : ∀ i, (P i).E →+* PadicAlgCl ℓ) (n d : Fin r → ℕ) (t : ∀ i, Rep K ℓ (n i)) (N : ℕ) (R : Rep K ℓ N),
      (∀ i, κ.comp (ψ i) = (P i).E.subtype ∧ Constituent (P i).A ((P i).lam (ψ i)) (d i) (t i)) ∧ Semisimple R ∧
      (∀ σ, (R σ).val.trace = ∑ i, (t i σ).val.trace) ∧
      ∀ᶠ v in cofinite, ∃ Q, HasPolynomial R v Q ∧ Q.map κ = ((∑ i, β i v).map fun z => X - C ((√(v.asIdeal.absNorm : ℝ) : ℂ) ^ 1 * z)).prod := by
  choose ψ hψ using fun i => hsection ℓ κ (P i).E (hindex K (P i)).1
  choose Q hQ hm using h
  choose n d t hc ht using fun i => hm i ℓ (ψ i)
  obtain ⟨hex, hprop⟩ := hblock (GaloisGroup K) (PadicAlgCl ℓ) (Fin r) n
  obtain ⟨R, hR⟩ := hex t
  obtain ⟨-, hss, -, hg⟩ := hprop _ R _ hR
  refine ⟨ψ, n, d, t, _, R, fun i => ⟨hψ i, hc i⟩, hss fun i => semisimple_of_irreducible (hc i).2.1, fun σ => (hg σ).2.1, ?_⟩
  filter_upwards [eventually_all.2 hQ, eventually_all.2 ht] with v h1 h2
  refine ⟨∏ i, (Q i v).map (ψ i), fun 𝔓 hp hl σ => ⟨fun hσ => (hg σ).2.2.2 fun i => (h2 i 𝔓 hp hl σ).1 hσ, fun hσ => ?_⟩, ?_⟩
  · rw [(hg σ).1]
    exact Finset.prod_congr rfl fun i _ => (h2 i 𝔓 hp hl σ).2 hσ
  · rw [← polynomial_sum, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_map, hψ i, h1 i]

omit [NumberField K] in
theorem induces_zero {A B : AbelianVariety K} (S : Tate ℓ A) (T : Tate ℓ B) : S.Induces T 1 0 := fun x => by
  rw [MonObj.comp_one, Matrix.zero_mulVec, ofAdd_zero, map_one]

theorem exists_hom (hhom : St_hom_tate) (hinduced : St_induced) {A B : AbelianVariety K} (S : Tate ℓ A) (T : Tate ℓ B) {u : Matrix (Fin T.N) (Fin S.N) (PadicAlgCl ℓ)}
    (hu : u ≠ 0) (hug : ∀ σ, u * (S.bar σ).val = (T.bar σ).val * u) : ∃ f : A.X ⟶ B.X, IsMonHom f ∧ f ≠ 1 := by
  by_contra hno
  refine hu ((Submodule.mem_bot (PadicAlgCl ℓ)).1 (Submodule.span_le.2 ?_ (hhom K ℓ A B S T u hug)))
  rintro _ ⟨f, M, hf, hM, rfl⟩
  have h1 : f = 1 := by
    by_contra h1
    exact hno ⟨f, hf, h1⟩
  have h0 : S.Induces T f 0 := by
    rw [h1]
    exact induces_zero S T
  rw [(hinduced K ℓ A B S T f hf).1.unique hM h0, Matrix.map_zero _ (map_zero _)]
  exact Submodule.zero_mem _

omit [NumberField K] in
theorem apply_lam {κ : PadicAlgCl ℓ →+* ℂ} {P : Pair K ℂ} {ψ : P.E →+* PadicAlgCl ℓ} (h : κ.comp ψ = P.E.subtype) (e : P.A.Centre) : κ (ψ (P.toImageField e)) = P.φ e := by
  rw [← RingHom.comp_apply, h]
  rfl

theorem transport (hconst : St_transport_constituent) {κ : PadicAlgCl ℓ →+* ℂ} {P P' : Pair K ℂ} (hiso : P.Isogenous P') {ψ : P.E →+* PadicAlgCl ℓ}
    (h : κ.comp ψ = P.E.subtype) {n d : ℕ} {t : Rep K ℓ n} (hc : Constituent P.A (P.lam ψ) d t) :
    ∃ lam : P'.A.Centre → PadicAlgCl ℓ, Constituent P'.A lam d t ∧ ∀ e, κ (lam e) = P'.φ e := by
  obtain ⟨hE, htr⟩ := hconst K P P' hiso
  have hκ : ∀ a : P.E, κ (ψ a) = a := fun a => by
    rw [← RingHom.comp_apply, h]
    rfl
  have hex : ∃ ψ' : P'.E →+* PadicAlgCl ℓ, κ.comp ψ' = P'.E.subtype := by
    rw [← hE]
    exact ⟨ψ, h⟩
  obtain ⟨ψ', h'⟩ := hex
  have hκ' : ∀ a : P'.E, κ (ψ' a) = a := fun a => by
    rw [← RingHom.comp_apply, h']
    rfl
  exact ⟨P'.lam ψ', htr ℓ ψ ψ' n d t (fun a a' haa => κ.injective (by rw [hκ, hκ', haa])) hc, apply_lam h'⟩

theorem pair_eq (hdistinct : St_distinct) {κ : PadicAlgCl ℓ →+* ℂ} {P P' : Pair K ℂ} (hA : P.A = P'.A) {lam : P.A.Centre → PadicAlgCl ℓ}
    {lam' : P'.A.Centre → PadicAlgCl ℓ} (h : ∀ e, κ (lam e) = P.φ e) (h' : ∀ e, κ (lam' e) = P'.φ e) {n n' d d' : ℕ} {t : Rep K ℓ n} {t' : Rep K ℓ n'}
    (hc : Constituent P.A lam d t) (hc' : Constituent P'.A lam' d' t') (he : Equivalent t t') : P = P' := by
  obtain ⟨A, _, φ, _, _, _⟩ := P
  obtain ⟨A', _, φ', _, _, _⟩ := P'
  obtain rfl : A = A' := hA
  obtain rfl : lam = lam' := hdistinct K ℓ A lam lam' n n' d d' t t' hc hc' he
  obtain rfl : φ = φ' := funext fun e => (h e).symm.trans (h' e)
  rfl

end VFree

theorem isogeny (hclassical : ClassicalFacts) (hhom : St_hom_tate) (hpair : St_transport_pair) (hconst : St_transport_constituent) (hdistinct : St_distinct)
    (hfaltings : St_faltings) (hinduced : St_induced) : St_isogeny := by
  intro K _ _ ℓ _ κ P P' ψ ψ' n n' d d' t t' hψ hψ' hc hc' he
  obtain ⟨T, hT⟩ := VFree.embeds_of_constituent hc
  obtain ⟨T', hT'⟩ := VFree.embeds_of_constituent hc'
  obtain ⟨u, hu, hug⟩ := VFree.intertwiner (hfaltings K ℓ P.A T).1 hT hT' he hc.2.1.1
  obtain ⟨f, hf, hf1⟩ := VFree.exists_hom hhom hinduced T T' hu hug
  obtain ⟨hfin, hsurj⟩ := (hclassical K).isogeny P.A P'.A f P.simple P'.simple hf hf1
  obtain ⟨P'', hA, hiso⟩ := hpair K P P'.A f P'.simple hf hfin hsurj
  obtain ⟨lam, hc'', hlam⟩ := VFree.transport hconst hiso hψ hc
  rw [← VFree.pair_eq hdistinct hA hlam (VFree.apply_lam hψ') hc'' hc' he]
  exact hiso

theorem free (hdet : FrobeniusDetermines) (hisogeny : St_isogeny) (hblock : St_block_sum) (hsection : St_section) (hindex : St_index)
    (hsplit : IntegralRep.St_split_unique) (hembedding : IntegralRep.St_embedding) (hfrobenius : IntegralRep.St_frobenius) (hplaces : IntegralRep.St_places) :
    St_free := by
  intro K _ _ r r' P P' β β' h h' hsum
  obtain ⟨κ⟩ := (hembedding 2).1
  obtain ⟨ψ, n, d, t, N, R, hc, hs, htr, hp⟩ := VFree.sum_of_constituents hblock hsection hindex κ P β h
  obtain ⟨ψ', n', d', t', N', R', hc', hs', htr', hp'⟩ := VFree.sum_of_constituents hblock hsection hindex κ P' β' h'
  have hboth : ∀ᶠ v in cofinite, ∃ Q, HasPolynomial R v Q ∧ HasPolynomial R' v Q := by
    filter_upwards [hp, hp', hsum] with v ⟨Q, h1, h2⟩ ⟨Q', h1', h2'⟩ h3
    have hQ : Q = Q' := Polynomial.map_injective κ κ.injective (by rw [h2, h2', h3])
    exact ⟨Q, h1, hQ ▸ h1'⟩
  have hN : N = N' := by
    have := (hplaces K).infinite
    obtain ⟨v, Q, h1, h2⟩ := hboth.exists
    obtain ⟨⟨𝔓, h𝔓⟩, hσ, -⟩ := hfrobenius K v
    obtain ⟨σ, hσ⟩ := hσ 𝔓 h𝔓
    have h3 := congrArg natDegree (((h1 𝔓 h𝔓.1 h𝔓.2 σ).2 hσ).trans ((h2 𝔓 h𝔓.1 h𝔓.2 σ).2 hσ).symm)
    simpa [Matrix.charpoly_natDegree_eq_dim] using h3
  subst hN
  have hiso := hdet K 2 N R R' hs hs' hboth
  obtain ⟨e, he⟩ := hsplit (GaloisGroup K) (PadicAlgCl 2) (Fin r) (Fin r') n n' (fun i => (Units.coeHom _).comp (t i).toMonoidHom)
    (fun i => (Units.coeHom _).comp (t' i).toMonoidHom) (fun i => (hc i).2.2.1) (fun i => (hc' i).2.2.1)
    fun σ => (htr σ).symm.trans ((VFree.trace_of_isomorphic hiso σ).trans (htr' σ))
  exact ⟨e, fun i => hisogeny K 2 κ (P i) (P' (e i)) (ψ i) (ψ' (e i)) _ _ _ _ (t i) (t' (e i)) (hc i).1 (hc' (e i)).1 (hc i).2 (hc' (e i)).2 (he i)⟩

end MainClauses.AbelianCuspForms
