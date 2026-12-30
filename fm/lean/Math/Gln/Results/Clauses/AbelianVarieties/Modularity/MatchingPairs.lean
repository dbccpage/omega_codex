import Gln.Results.Clauses.AbelianVarieties.Modularity.CuspForms
import Gln.Results.Clauses.EllipticCurves.Modularity.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open NumberField Filter Polynomial Matrix

namespace MainClauses.ArithmeticGeometry.AbelianModularity

open MainClauses.AbelianCuspForms (Pair WeightForm Rep Constituent MatchesSystem HasPolynomial polynomial St_constituent_unique St_schur)
open CharactersWithLocalConditions (Fld Qb)
open AutomorphicTensorProduct (CF Isob satI)

variable {k : Fld} [NumberField k] {ℓ n d : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {t : Rep k ℓ n} {π : CF k} {P : Pair k ℂ}

omit [NumberField k] in
theorem map_back (Q : P.E[X]) : (Q.map (σ.symm.toRingHom.comp P.E.subtype)).map σ.toRingHom = Q.map P.E.subtype := by
  rw [Polynomial.map_map]
  exact congrArg Q.map (RingHom.ext fun a => σ.apply_symm_apply _)

theorem roots_iff (π : CF k) (Q : RamanujanSelberg.Pl k → ℂ[X]) (α) (h : ∀ᶠ v in cofinite, Q v = polynomial α 1 v) :
    (∀ᶠ v in cofinite, (Q v).roots = satI {motivic π} v) ↔ α =ᶠ[cofinite] satI {π} := by
  refine eventually_congr ?_
  filter_upwards [h, sat_motivic π] with v e s
  rw [e, s, polynomial_eq, roots_multiset_prod_X_sub_C]
  exact (Multiset.map_injective (mul_right_injective₀ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (one_pos.trans (Dict.one_lt_q v))).ne'))).eq_iff

theorem isIntegral_coeff {p : ℂ[X]} (monic : p.Monic) (int : ∀ α ∈ p.roots, IsIntegral ℤ α) : ∀ n, IsIntegral ℤ (p.coeff n) := by
  rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic monic]
  refine Multiset.prod_induction (fun p : ℂ[X] => ∀ n, IsIntegral ℤ (p.coeff n)) _ (fun a b ha hb n => ?_) (fun n => ?_) fun a mem n => ?_
  · rw [coeff_mul]
    exact IsIntegral.sum _ fun c _ => (ha _).mul (hb _)
  · simp [coeff_one, apply_ite, isIntegral_one, isIntegral_zero]
  · obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 mem
    rw [coeff_sub]
    exact .sub (by simp [coeff_X, apply_ite, isIntegral_one, isIntegral_zero]) (by simp [coeff_C, apply_ite, isIntegral_zero, int α hα])

theorem automorphic_of (system : St_system) (weil : MainClauses.AbelianCuspForms.St_system) (pure : MainClauses.AbelianCuspForms.St_pure) (P : Pair k ℂ) [NumberField P.E] : ∃ π, Belongs P π := by
  obtain ⟨α, -, h, w, -⟩ := weil k P
  obtain ⟨Q, hQ, all⟩ := id h
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨n, d, t, con, has⟩ := all 2 (σ.symm.toRingHom.comp P.E.subtype)
  have mem := isMember c (semisimple_of con.2.1) has
  obtain ⟨B, U, D, l, each⟩ := system k P.E P.E.subtype n Q (((pure k α P.E Q inferInstance hQ).1 w).mono fun v p => ⟨fun i => by
    have := isIntegral_coeff (p.1.map P.E.subtype) (fun z hz => (p.2 _ z hz).1) i
    rw [coeff_map] at this
    exact (isIntegral_algHom_iff P.E.subtype.toIntAlgHom P.E.subtype.injective).1 this, fun e z hz => (p.2 e z hz).2⟩) 2 _ _ mem
  have g := (each 2 c σ _ _ (fun a => σ.apply_symm_apply _) mem).main
  have geo := g.geometric
  have m := g.satake
  rw [back] at geo m
  obtain ⟨ρ, rfl⟩ := Multiset.card_eq_one.1 (card_eq_one c con.2.1 geo m)
  obtain ⟨π, one, rfl⟩ := (st_members k).2 2 σ n _ _ g.compatible (fun e h hw => hw.unique (g.factors.weights e) ▸ l.hodge _) ρ (Multiset.mem_singleton_self _)
  refine ⟨π, one, (matchesSystem_congr ((roots_iff π _ α hQ).1 ?_)).1 h⟩
  simpa only [map_back] using (matches_iff has).1 m

theorem nonempty_of (ell : Elliptic.Modularity) (k : Fld) [NumberField k] : ∃ π : CF k, IsWeightOne π := by
  classical
  obtain ⟨B, U, D, f, l, ⟨c⟩, all⟩ := ell k (WeierstrassCurve.ofJ 0)
  obtain ⟨⟨σ⟩, ⟨ρ, tate⟩, side⟩ := all 2
  obtain ⟨⟨R, ss⟩, each⟩ := (side c σ ρ tate).semisimplification
  have real := (each R ss).2.1
  obtain ⟨x, mem⟩ := Multiset.exists_mem_of_ne_zero (s := B) fun e => by
    have := l.rank
    rw [e] at this
    exact absurd this (show (0 : ℕ) ≠ 2 by norm_num)
  refine ((st_members k).2 2 σ 2 R B real.compatible (fun e h hw a ha => ?_) x mem).imp fun _ => And.left
  rw [hw.unique (real.factors.weights e), l.hodge] at ha
  simpa using ha

theorem equivalent {n' : ℕ} {t' : Rep k ℓ n'} {B : Isob k} (irr : MainClauses.AbelianCuspForms.Irreducible t) (irr' : MainClauses.AbelianCuspForms.Irreducible t')
    (m : Matches σ (dual t.toMonoidHom) B) (m' : Matches σ (dual t'.toMonoidHom) B) : MainClauses.AbelianCuspForms.Equivalent t' t := by
  obtain ⟨c⟩ := Etale.nonempty_equiv k
  obtain rfl : n' = n := (IsobaricReciprocityDirectSums.rank_eq m').symm.trans (IsobaricReciprocityDirectSums.rank_eq m)
  replace m := DualFunctionalEquation.matches_dual LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m
  replace m' := DualFunctionalEquation.matches_dual LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal m'
  rw [Dict.dual_dual] at m m'
  obtain ⟨M, hM⟩ := ((isobaricReciprocity.2 k c ℓ σ).representation_unique _ _ _ _ t'.continuous (semisimple_of irr') t.continuous (semisimple_of irr) m').1 m
  refine ⟨Matrix.toLinearEquiv' M.val M.invertible, fun g x => ?_⟩
  show M.val *ᵥ (t' g).val *ᵥ x = (t g).val *ᵥ M.val *ᵥ x
  rw [mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun y : GL _ _ => y.val *ᵥ x) (eq_mul_inv_iff_mul_eq.1 (hM g)).symm

variable (uniq : St_constituent_unique) (schur : St_schur)
include uniq schur

theorem hasPolynomial {n' d' : ℕ} {t' : Rep k ℓ n'} {lam v Q} (h : Constituent P.A lam d t) (h' : Constituent P.A lam d' t') (p : HasPolynomial t v Q) :
    HasPolynomial t' v Q := fun 𝔓 prime lies g =>
  have e := ((schur _ _ _ _ t t').2.2 ((uniq k ℓ _ _ _ _ _ t t' h).1 d' h').2).2.2.2 g
  (p 𝔓 prime lies g).imp (fun a i => e.2.2 (a i)) fun a f => e.1.symm.trans (a f)

theorem Belongs.matches (h : Belongs P π) (con : Constituent P.A (fun e => σ.symm (P.φ e)) d t) : Matches σ (dual t.toMonoidHom) {motivic π} := by
  obtain ⟨Q, hQ, all⟩ := h.2
  obtain ⟨n', d', t', con', has⟩ := all ℓ (σ.symm.toRingHom.comp P.E.subtype)
  refine (matches_iff (has.mono fun v => hasPolynomial uniq schur con' con)).2 ?_
  simpa only [map_back] using (roots_iff π _ _ hQ).2 .rfl

theorem Belongs.rank (h : Belongs P π) (con : Constituent P.A (fun e => σ.symm (P.φ e)) d t) : n = π.rk :=
  (IsobaricReciprocityDirectSums.rank_eq (h.matches uniq schur con)).symm.trans ((congrArg Multiset.sum (Multiset.map_singleton ..)).trans (Multiset.sum_singleton _))

theorem Belongs.isogenous (move : MainClauses.AbelianCuspForms.St_transport) (iso : MainClauses.AbelianCuspForms.St_isogeny) (h : Belongs P π) (P' : Pair k ℂ) : Belongs P' π ↔ P.Isogenous P' := by
  refine ⟨fun h' => ?_, fun i => ⟨h.1, move k P P' _ i h.2⟩⟩
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨_, -, all⟩ := h.2
  obtain ⟨_, -, all'⟩ := h'.2
  obtain ⟨n, d, t, con, -⟩ := all 2 (σ.symm.toRingHom.comp P.E.subtype)
  obtain ⟨n', d', t', con', -⟩ := all' 2 (σ.symm.toRingHom.comp P'.E.subtype)
  exact iso k 2 σ.toRingHom P P' _ _ n n' d d' t t' (RingHom.ext fun _ => σ.apply_symm_apply _) (RingHom.ext fun _ => σ.apply_symm_apply _) con con'
    (equivalent con'.2.1 con.2.1 (h'.matches uniq schur con') (h.matches uniq schur con))

theorem pairs_of (system : St_system) (field : ∀ (k : Fld) [NumberField k] (P : Pair k ℂ), NumberField P.E) : MatchingPairs := fun k _ P π h => by
  have := field k P
  obtain ⟨Q, hQ, all⟩ := h.2
  obtain ⟨c₀⟩ := Etale.nonempty_equiv k
  obtain ⟨σ₀⟩ := Etale.nonempty_ringEquiv 2
  obtain ⟨n, d₀, t₀, con₀, has₀⟩ := all 2 (σ₀.symm.toRingHom.comp P.E.subtype)
  have m₀ := h.matches uniq schur con₀
  refine ⟨this, ?_, fun π' h' => motivic_injective (Multiset.singleton_inj.1 (IsobaricReciprocityDirectSums.form_unique (h'.matches uniq schur con₀) m₀))⟩
  obtain rfl := h.rank uniq schur con₀
  have weil : IsWeil Q := by
    obtain ⟨M, _, _, j, W, w, has⟩ := st_weil k 2 σ₀ _ t₀ π con₀.2.1 h.1 m₀
    filter_upwards [w, has, has₀] with v w a b
    have e := polynomial_unique a b
    generalize σ₀.symm.toRingHom.comp P.E.subtype = ψ at e
    refine ⟨fun i => (isIntegral_algHom_iff ψ.toIntAlgHom ψ.injective).1 ?_, fun ι z hz => ?_⟩
    · have := map_isIntegral_int j (w.1 i)
      rwa [← coeff_map, e, coeff_map] at this
    · obtain ⟨s, hs⟩ := Projector.exists_ringEquiv ψ ι
      refine w.2 (s.toRingHom.comp j) z ?_
      rwa [← Polynomial.map_map, e, Polynomial.map_map, show s.toRingHom.comp ψ = ι from RingHom.ext hs]
  have mem₀ := isMember c₀ (semisimple_of con₀.2.1) has₀
  obtain ⟨B, U, D, l, each⟩ := system k P.E P.E.subtype _ Q weil 2 _ _ mem₀
  have g₀ := (each 2 c₀ σ₀ _ _ (fun a => σ₀.apply_symm_apply _) mem₀).main
  obtain rfl : B = {motivic π} := IsobaricReciprocityDirectSums.form_unique (back c₀ t₀.toMonoidHom ▸ g₀.satake) m₀
  refine ⟨U, D, l, fun τ => ?_, fun ℓ _ σ => ?_⟩
  · obtain ⟨ι, rfl⟩ := (Factor.embeddings k).1 2 σ₀ τ
    exact inf_eq g₀.compatible (g₀.factors.weights ι)
  obtain ⟨n, d, t₁, con₁, has₁⟩ := all ℓ (σ.symm.toRingHom.comp P.E.subtype)
  obtain rfl := h.rank uniq schur con₁
  refine ⟨d, ⟨t₁, con₁⟩, fun n d' t con => ⟨h.rank uniq schur con, ((uniq k ℓ _ _ _ _ _ t₁ t con₁).1 d' con).1⟩, fun c t con => ?_⟩
  have m := h.matches uniq schur con
  have geo := (exact c con.2.1 h.1 m).1
  have m' := (Etale.matches_singleton π.2).1 m
  have a := Collection.Top.reciprocity.2.2.2.2.2 Collection.Top.reciprocity.1 k c ℓ σ _ _ _ π.2 geo m'
  exact ⟨each ℓ c σ _ _ (fun a => σ.apply_symm_apply _) (isMember c (semisimple_of con.2.1) (has₁.mono fun v => hasPolynomial uniq schur con₁ con)), a.1, a.2,
    Collection.Top.semistablePlaces k c ℓ σ _ _ _ π.2 geo m'⟩

theorem correspondence_of (pairs : MatchingPairs) (T : MainClauses.AbelianCuspForms.CorrespondenceAllNumberFields) (k : Fld) [NumberField k] : Correspondence k := by
  obtain ⟨e, he⟩ := (T k).bijection
  obtain ⟨down, up, same⟩ := forms k
  have aut (P : Pair k ℂ) : ∃ π, Belongs P π := by
    obtain ⟨f, hf⟩ := (e (Quot.mk _ P)).exists_rep
    obtain ⟨π, s, -⟩ := down f
    exact ⟨π, ((same f π s).2.2 P).1 ((he P f).1 hf.symm)⟩
  have mot (π : CF k) (h : IsWeightOne π) : ∃ P, Belongs P π := by
    obtain ⟨f, s⟩ := (up π).1 h
    obtain ⟨P, hP⟩ := (e.symm (Quot.mk _ f)).exists_rep
    exact ⟨P, ((same f π s).2.2 P).1 ((he P f).1 (by rw [hP, e.apply_symm_apply]))⟩
  refine ⟨fun P => (aut P).imp fun π h => ⟨h, (pairs k P π h).2.2⟩, mot, fun P P' π h => ?_, fun P π h => (pairs k P π h).2.1, fun P π h => ?_,
    fun P ℓ _ σ c n d t ι w con hw => ?_, fun ℓ _ σ c n t irr => ⟨fun ⟨P, d, con⟩ => ?_, fun ⟨geo, pure, range⟩ => ?_⟩⟩
  · obtain ⟨f, s⟩ := (up π).1 h.1
    rw [← (same f π s).2.2, ← he, ← (he P f).2 (((same f π s).2.2 P).2 h), e.injective.eq_iff, eq_comm, Quot.eq, (T k).equivalence.eqvGen_iff]
  · obtain ⟨π', h'⟩ := aut P.bar
    obtain ⟨f, s⟩ := (up π).1 h.1
    obtain ⟨f', s'⟩ := (up π').1 h'.1
    obtain rfl : π' = contragredient π := Multiset.singleton_inj.1 (Dict.isobaric_unique (by
      filter_upwards [(T k).dual P f f' (((same f π s).2.2 P).2 h) (((same f' π' s').2.2 _).2 h'), s.2, s'.2, sat_dual π] with v a b c d
      rw [c, a, d, b]))
    exact h'
  · obtain ⟨π, h⟩ := aut P
    obtain ⟨f, s⟩ := (up π).1 h.1
    have m := ((same f π s).2.2 P).2 h
    obtain ⟨d', index⟩ := (T k).index P
    obtain rfl := ((T k).rank P f d' m index ℓ (σ.symm.toRingHom.comp P.E.subtype) n d t con).2
    obtain ⟨wt, ex⟩ := (exact c con.2.1 h.1 (h.matches uniq schur con)).2
    have := (T k).hodge P f d (σ.toRingHom.comp (ι.comp (algebraMap k Qb))) m index
    rw [← (same f π s).2.1, inf_eq ex hw, show (-1 / 2 : ℂ) = 1 / 2 - ((1 : ℤ) : ℂ) by norm_num, Multiset.count_map_eq_count' _ _ half_injective] at this
    exact ⟨index, this⟩
  · obtain ⟨π, h⟩ := aut (conjugate P (σ.toRingHom.comp P.E.subtype))
    have m := h.matches (σ := σ) (d := d) (t := t) uniq schur ((funext fun a => σ.symm_apply_apply _ : (fun a => σ.symm (σ (P.φ a))) = P.φ).symm ▸ con :
      Constituent P.A (fun a => σ.symm (σ (P.φ a))) d t)
    obtain ⟨wt, ex⟩ := (exact c irr h.1 m).2
    refine ⟨geometric irr h.1 m, ((Projector.matches_iff c).1 ((back c t.toMonoidHom).symm ▸ m)).2.isPure ((norm_sat h.1.1).mono fun v u z hz => ?_),
      fun _ _ => h.1.range ex⟩
    rw [roots_multiset_prod_X_sub_C] at hz
    rw [u z hz, zpow_one]
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  · obtain ⟨B, -, m, ex, -⟩ := (pureMotives.2.2.2.1 k c ℓ σ n _ 1 ((back c t.toMonoidHom).symm ▸ geo) pure).form
    rw [back] at m
    obtain ⟨ρ, rfl⟩ := Multiset.card_eq_one.1 (card_eq_one c irr geo m)
    obtain ⟨π, one, rfl⟩ := (st_members k).2 ℓ σ n _ _ ex range ρ (Multiset.mem_singleton_self _)
    obtain ⟨P, h⟩ := mot π one
    obtain ⟨Q, -, all⟩ := h.2
    obtain ⟨n', d, t', con, -⟩ := all ℓ (σ.symm.toRingHom.comp P.E.subtype)
    exact ⟨conjugate P (σ.symm.toRingHom.comp P.E.subtype), d, (uniq k ℓ _ _ _ _ _ t' t con).2.1 (equivalent irr con.2.1 m (h.matches uniq schur con))⟩

end MainClauses.ArithmeticGeometry.AbelianModularity
