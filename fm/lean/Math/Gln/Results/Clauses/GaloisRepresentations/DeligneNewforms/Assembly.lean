import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.LocalFactors
import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.Steps
import Gln.Results.Clauses.GaloisRepresentations.DeligneNewforms.IntegralityStep
import Gln.Results.Clauses.LFunctions.SerreFactors.EulerFactorsAwayFromEll
import Gln.Results.Clauses.LFunctions.SerreFactors.InvolutionsAndEmbeddings
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.TateTwists
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.HodgeTateWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex Polynomial FontaineMazurTheory.Automorphy.CMFields

noncomputable section
namespace MainClauses.ArithmeticGeometry.Deligne
open GeneralLinearForms.MainStatements₂.Classical2 ReciprocityAllWeights.GaloisAwayFromEll ReciprocityAllWeights.LocalGlobalCompatibility
open CharactersWithLocalConditions (Fld Qb)

structure Inputs : Prop where
  supercuspidalCorrespondence : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists
  recip : Reciprocity
  un : Untwisted
  good : GoodPlaces
  root : LocalLanglandsTheory.RootNumber
  conductor : ArtinConductor
  systems : CompatibleSystems
  newforms : Newform.LocalGlobal
  atkinLehner : AtkinLehner
  back : St_back
  order : St_order
  finite : St_finite
  roots : St_roots

variable {k : Fld} [NumberField k] (j : k ≃+* ℚ) {i : Qb ≃ₐ[k] AlgebraicClosure k} {κ : Kind} {w N : ℕ} {χ : DirichletCharacter ℂ N} {f : UpperHalfPlane → ℂ} {b : ℕ → ℂ}
  {e : ℕ} {η : ℂ} {D : LocalFactors k} {ℓ : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ρ : Gal(AlgebraicClosure k/k) →* GL (Fin 2) (PadicAlgCl ℓ)}
  {R : Gal(Qb/k) →* GL (Fin 2) (PadicAlgCl ℓ)} {P : AutomorphicRepresentationsGL.Cusp k (Fin 2)} {A : AutomorphicTensorProduct.Isob k}

theorem exists_equiv (ℓ : ℕ) [Fact ℓ.Prime] : Nonempty (PadicAlgCl ℓ ≃+* ℂ) :=
  (FontaineMazurTheory.Automorphy.Completion.exists_equiv_comp (ℓ := ℓ) (algebraMap ℚ _) (algebraMap ℚ ℂ)).nonempty

omit [NumberField k] in
theorem semisimple (g : IsIrreducibleGeometric ρ) : IsGeometric ρ ∧ IsSemisimple ρ := ⟨⟨g.1, g.3, g.4⟩, fun W h => by
  rcases g.2 W h with rfl | rfl
  · exact ⟨⊤, fun _ _ _ => trivial, isCompl_bot_top⟩
  · exact ⟨⊥, fun _ v m => by simp [(Submodule.mem_bot _).1 m], isCompl_top_bot⟩⟩

include j

omit [NumberField k] in
theorem embedding_eq (τ τ' : k →+* ℂ) : τ = τ' := RingHom.ext fun x => by
  have := RingHom.congr_fun (Subsingleton.elim (τ.comp (j.symm : ℚ →+* k)) (τ'.comp (j.symm : ℚ →+* k))) (j x)
  rw [← j.symm_apply_apply x]
  exact this

omit [NumberField k] in
theorem isReal (v : InfinitePlace k) : v.IsReal := InfinitePlace.isReal_iff.2 (embedding_eq j _ _)

theorem shifts_eq (A : AutomorphicTensorProduct.Isob k) (v : AutomorphicRepresentationsGL.RP k) : LocalLanglandsTheory.shifts A = (LocalLanglandsTheory.realParameter A v).bind LocalLanglandsTheory.Arch.shR := by
  rw [LocalLanglandsTheory.Arch.shifts_eq, Finset.sum_eq_zero (s := (Finset.univ : Finset (AutomorphicRepresentationsGL.CP k))) fun u _ => absurd (isReal j u.1) (InfinitePlace.not_isReal_iff_isComplex.2 u.2), add_zero]
  refine Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun u _ ne => (ne (Subtype.ext ?_)).elim
  rw [← u.1.mk_embedding, ← v.1.mk_embedding, embedding_eq j u.1.embedding]

theorem exists_conj : ∃ (ι : Qb →+* ℂ) (c : Gal(Qb/k)), ComplexEmbedding.IsConj ι c := by
  obtain ⟨v⟩ : Nonempty (InfinitePlace k) := inferInstance
  obtain ⟨ι, c, -, h⟩ := (Factor.embeddings k).2.1 ⟨v, isReal j v⟩
  exact ⟨ι, c, h⟩

theorem exists_place {p : ℕ} (hp : p.Prime) : ∃ v : AutomorphicTensorProduct.Pl k, nm v = p :=
  have h := Newform.span_prime j hp
  ⟨⟨_, h.1.isPrime, h.2.1⟩, h.2.2⟩

theorem exists_other (v : AutomorphicTensorProduct.Pl k) : ∃ (l : ℕ) (_ : Fact l.Prime), nm v ≠ l ∧ (l : 𝓞 k) ∉ v.asIdeal := by
  obtain ⟨l, lt, hl⟩ := Nat.exists_infinite_primes (nm v + 1)
  exact ⟨l, ⟨hl⟩, by omega, fun m => by have := (Newform.span_eq_and_nm_eq j hl m).2; omega⟩

theorem infinity {W : ℤ} (h : IsExact σ R A fun _ => W) {ι} (wt : HasWeights R ι {0, (w : ℤ)}) : W = w ∧
    (∀ τ, BaseChangeAndInduction.pE (Factor.twist A W) τ = {((w : ℤ), 0), (-(w : ℤ), 0)}) ∧ ∃ κ e, IsAlgebraic κ w ∧ (e = 0 ∨ e = 1 ∧ κ.k = 0) ∧
      LocalLanglandsTheory.shifts (Factor.twist A W) = κ.shifts e 1 ∧ ∀ (ι : Qb →+* ℂ) (c : Gal(Qb/k)), ComplexEmbedding.IsConj ι c → σ (R c).val.trace = traceOfConj e κ := by
  have p (τ) := (congrArg _ (embedding_eq j τ _)).trans (Factor.pE_twist_of_hasWeights h wt)
  obtain ⟨v⟩ : Nonempty (InfinitePlace k) := inferInstance
  obtain rfl : W = w := by
    have := congrArg (fun φ => (φ.map Prod.fst).sum) (Factor.pE_conjugate (Factor.twist A W) v.embedding)
    simp only [p] at this
    simp at this
    omega
  replace p (τ) : BaseChangeAndInduction.pE (Factor.twist A w) τ = {((w : ℤ), 0), (-(w : ℤ), 0)} := (p τ).trans (by simp; ring)
  obtain ⟨κ, e, a, le, sh, tr⟩ := real ((Factor.pE_real_eq_resRC_recR _ ⟨v, isReal j v⟩).symm.trans (p _))
  refine ⟨rfl, p, κ, e, a, le, (shifts_eq j _ _).trans sh, fun ι c conj => ?_⟩
  rw [h.sign ⟨v, isReal j v⟩ ι c ((congrArg _ (embedding_eq j _ v.embedding)).trans v.mk_embedding) conj, Factor.trace_twist, tr]
  obtain rfl | ⟨rfl, rfl⟩ := a <;> simp [traceOfConj]

theorem weights_iff {W : ℤ} (h : IsExact σ R A fun _ => W) {ι a} (wt : HasWeights R ι a) (ι' a') : HasWeights R ι' a' ↔ a' = a := by
  have := Factor.hasWeights h ι'
  rw [embedding_eq j (σ.toRingHom.comp (ι'.comp (algebraMap k Qb))) (σ.toRingHom.comp (ι.comp (algebraMap k Qb))), ← wt.unique (Factor.hasWeights h ι)] at this
  exact ⟨fun m => m.unique this, fun m => m ▸ this⟩

theorem parity (a : IsAlgebraic κ w) (tr : ∀ (ι : Qb →+* ℂ) (c : Gal(Qb/k)), ComplexEmbedding.IsConj ι c → σ (R c).val.trace = traceOfConj e κ) :
    (IsOdd R ↔ κ = .hol w) ∧ (κ = .maass 0 → ∀ (ι : Qb →+* ℂ) (c : Gal(Qb/k)), ComplexEmbedding.IsConj ι c → (R c).val = (-1) ^ e) := by
  have inv (ι : Qb →+* ℂ) (c) (h : ComplexEmbedding.IsConj ι c) := involution (M := (R c).val)
    (by rw [← Units.val_mul, ← map_mul, (Factor.embeddings k).2.2 ι c h, map_one, Units.val_one])
  refine ⟨⟨fun o => a.resolve_right ?_, ?_⟩, ?_⟩
  · rintro ⟨rfl, -⟩
    obtain ⟨ι, c, h⟩ := exists_conj j
    have := tr ι c h
    rw [(inv ι c h).1.1 (o ι c h), map_zero] at this
    simp [traceOfConj] at this
  · rintro rfl ι c h
    exact (inv ι c h).1.2 (σ.map_eq_zero_iff.1 (tr ι c h))
  · rintro rfl ι c h
    exact (inv ι c h).2 e (σ.injective ((tr ι c h).trans (by simp [traceOfConj, map_ofNat])))

variable (i) in
theorem attached (I : Inputs) (a : IsAlgebraic κ w) (h : Normal κ χ f b e η) : ∃ D : LocalFactors k, IsHeckeFactors κ w χ b e η D ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ), (∃ ρ, IsIrreducibleGeometric ρ ∧ HasEigenvalues (k := k) w χ b σ ρ) ∧
      ∀ ρ, IsIrreducibleGeometric ρ → HasEigenvalues w χ b σ ρ → (∀ ρ₁ : Gal(AlgebraicClosure k/k) →* GL (Fin 2) (PadicAlgCl ℓ), Continuous ρ₁ → (HasEigenvalues w χ b σ ρ₁ ↔ Isomorphic ρ ρ₁)) ∧
        IsAttached κ w χ b e D σ (ρ.comp i.autCongr.toMonoidHom) ∧
        ∃ P : AutomorphicRepresentationsGL.Cusp k (Fin 2), ReciprocityAllWeights.GaloisAwayFromEll.Matches σ ρ P ∧ ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ (ρ.comp i.autCongr.toMonoidHom) P w := by
  obtain ⟨⟨⟨n, π⟩, pos⟩, ev, lg⟩ := I.newforms.2.2 k ⟨j⟩ κ N χ f b e η h
  obtain rfl : n = 2 := lg.rank
  obtain ⟨P, rfl⟩ : ∃ P : AutomorphicRepresentationsGL.Cusp k (Fin 2), π = P.twAbs (((w : ℤ) : ℂ) / 2) :=
    ⟨π.twAbs (-(((w : ℤ) : ℂ) / 2)), by rw [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_add, neg_add_cancel, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero]⟩
  have tw : Factor.twist {AutomorphicTensorProduct.cf P two_pos} w = {AutomorphicTensorProduct.cf (P.twAbs (((w : ℤ) : ℂ) / 2)) two_pos} := Multiset.map_singleton ..
  replace ev := (ev _).2 tw
  have inf (τ) : P.inf τ = ({0, (w : ℤ)} : Multiset ℤ).map fun a : ℤ => -(a : ℂ) := by
    have := (inf_twAbs (P := P) two_pos _ τ).symm.trans (lg.exponents τ)
    refine Multiset.map_injective (add_left_injective (((w : ℤ) : ℂ) / 2)) (this.trans ?_)
    rw [show κ.s = w / 2 by obtain rfl | ⟨rfl, rfl⟩ := a <;> simp [Kind.s]]
    simp
    ring
  have alg : ReciprocityAllWeights.GaloisAwayFromEll.IsLAlgebraic P := fun τ z m => by
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.1 (inf τ ▸ m)
    exact ⟨-x, by simp⟩
  have exact (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ) (g : IsIrreducibleGeometric ρ) (m : ReciprocityAllWeights.GaloisAwayFromEll.Matches σ ρ P) :
      ReciprocityAllWeights.LocalGlobalCompatibility.IsExact σ (ρ.comp i.autCongr.toMonoidHom) P w ∧ IsExact σ (ρ.comp i.autCongr.toMonoidHom) {AutomorphicTensorProduct.cf P two_pos} (fun _ => w) ∧
        ∃ ι, HasWeights (ρ.comp i.autCongr.toMonoidHom) ι {0, (w : ℤ)} := by
    obtain ⟨W, x, y⟩ := Factor.exists_isExact I.recip I.un I.good i two_pos g m
    let ι : Qb →+* PadicAlgCl ℓ := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := PadicAlgCl ℓ)).toRingHom
    obtain ⟨⟨c, wt, -⟩, par⟩ := x.weights ι
    obtain rfl : c = {0, (w : ℤ)} := by
      refine Multiset.map_injective (f := fun a : ℤ => -(a : ℂ)) (neg_injective.comp Int.cast_injective) 
        (.trans ?_ (inf (σ.toRingHom.comp (ι.comp (algebraMap k Qb)))))
      rw [infinitesimalCharacter_eq_of_archimedeanParameter, par c wt, AutomorphicRepresentationsGL.pz, Multiset.map_map]
      exact Multiset.map_congr rfl fun a _ => by simp; ring
    obtain rfl := (infinity j y wt).1
    exact ⟨x, y, ι, wt⟩
  have gal (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) := (I.recip.2 k i ℓ σ 2 two_pos).galois P alg
  obtain ⟨σ₀⟩ := exists_equiv 2
  obtain ⟨ρ₀, g₀, m₀⟩ := gal 2 σ₀
  obtain ⟨D, linv, -, serre, done⟩ := Factor.exists_factors Factor.away Factor.involution Factor.embeddings I.supercuspidalCorrespondence I.root (exact 2 σ₀ ρ₀ g₀ m₀).2.1
  obtain ⟨Λ, c, z⟩ := lg.riemann
  replace done := done _ _ _ Λ (tw ▸ c) z
  have H : IsHeckeFactors κ w χ b e η D := by
    obtain ⟨μ, gamma, c'⟩ := done.completes
    simp only [linv, ← Factor.linv_twist_eq_shift I.supercuspidalCorrespondence] at c'
    rw [((I.root k _ ev.1).2.2 _ _ _ _ _ c').1, tw, show LocalLanglandsTheory.shifts _ = _ from lg.gamma] at gamma
    refine ⟨fun v s => ?_, ⟨?_, ?_⟩, _, done⟩
    · have pos := (Newform.nm_prime_and_mem_asIdeal j v).1.pos
      have := Factor.linv_twist_eq_shift (A := {AutomorphicTensorProduct.cf P two_pos}) (w := w) I.supercuspidalCorrespondence v (s - ((w : ℤ) : ℂ) / 2)
      rw [sub_add_cancel, tw] at this
      rw [linv, ← this, show LocalLanglandsTheory.localLFactorInv _ v _ = _ from lg.euler v _, coefficient, ← (sqrtNat_pow pos w).2, (sqrtNat_pow pos w).1, neg_sub, sub_eq_add_neg _ s,
        cpow_add _ _ (Nat.cast_ne_zero.2 pos.ne'), Int.cast_natCast]
      ring
    · rintro rfl
      funext s
      rw [← sub_add_cancel s (((w : ℤ) : ℂ) / 2), ← gamma, shifts_hol, ← Factor.pair]
      simp
    · rintro rfl s
      obtain rfl : w = 0 := (a.resolve_left nofun).2
      have := gamma s
      rw [shifts_maass h.parity.1] at this
      simpa [sq] using this.symm
  have sph (v : AutomorphicTensorProduct.Pl k) : (P.loc v).Sph ↔ ¬nm v ∣ N := by
    obtain ⟨l, _, -, no⟩ := exists_other j v
    obtain ⟨σ⟩ := exists_equiv l
    obtain ⟨ρ, g, m⟩ := gal l σ
    have lies : (WeilDeligneTheory.ptV k v).P.LiesOver v.asIdeal := ⟨(WeilDeligneTheory.ptV k v).ov.symm⟩
    obtain ⟨x, frob⟩ := exists_frobenius v (WeilDeligneTheory.ptV k v).max lies
    exact ((I.good I.recip k i l σ 2 ρ P two_pos g m).1 v no _ (WeilDeligneTheory.ptV k v).max lies).1.trans
      (away H (serre l σ _ (exact l σ ρ g m).2.1) (Newform.nm_prime_and_mem_asIdeal j v).1 no (WeilDeligneTheory.ptV k v).max lies frob).2.1.symm
  refine ⟨D, H, fun ℓ _ σ => ⟨(gal ℓ σ).imp fun ρ m => ⟨m.1, (matches_iff I.supercuspidalCorrespondence ev).2 m.2⟩, fun ρ g m => ?_⟩⟩
  replace m := (matches_iff I.supercuspidalCorrespondence ev).1 m
  obtain ⟨x, y, ι, wt⟩ := exact ℓ σ ρ g m
  obtain ⟨-, -, κ', e', a', le, sh, tr⟩ := infinity j y wt
  rw [tw, show LocalLanglandsTheory.shifts _ = _ from lg.gamma] at sh
  rw [← kind_eq a a' h.parity.1 (by omega) sh] at tr
  have S := serre ℓ σ _ y
  refine ⟨fun ρ₁ c₁ => (matches_iff I.supercuspidalCorrespondence ev).trans ((I.recip.2 k i ℓ σ 2 two_pos).representation_unique ρ ρ₁ P g c₁ m),
    ⟨weights_iff j y wt, (parity j a tr).1, (parity j a tr).2, fun v ne 𝔓 max lies => ?_, fun ι => ?_, S, I.conductor _ _ _ _ _ _ _ _ _ _ _ S done, ?_⟩, P, m, x⟩
  · have no : (ℓ : 𝓞 k) ∉ v.asIdeal := fun m => ne (Newform.span_eq_and_nm_eq j Fact.out m).2
    obtain ⟨x, frob⟩ := exists_frobenius v max lies
    exact ⟨(away H S (Newform.nm_prime_and_mem_asIdeal j v).1 no max lies frob).2.1, fun n g frob => (away H S (Newform.nm_prime_and_mem_asIdeal j v).1 no max lies frob).2.2 n⟩
  · obtain ⟨v, hv⟩ := exists_place j (Fact.out : ℓ.Prime)
    have mem : (ℓ : 𝓞 k) ∈ v.asIdeal := hv ▸ (Newform.nm_prime_and_mem_asIdeal j v).2
    refine (((I.good I.recip k i ℓ σ 2 ρ P two_pos g m).2 v mem).1 ι fun z => ?_).symm.trans (hv ▸ sph v)
    let φ : 𝓞 k ≃+* ℤ := (RingOfIntegers.mapRingEquiv j).trans Rat.ringOfIntegersEquiv
    obtain ⟨n, rfl⟩ := φ.symm.surjective z
    have cast : ι (algebraMap k Qb (φ.symm n : 𝓞 k)) = algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) n := by
      rw [map_intCast]
      exact eq_intCast (ι.comp ((algebraMap k Qb).comp ((algebraMap (𝓞 k) k).comp φ.symm.toRingHom))) n
    rw [cast, norm_algebraMap', Padic.norm_intCast_lt_one_iff, ← (Newform.span_eq_and_nm_eq j Fact.out mem).1, Ideal.mem_span_singleton, ← map_natCast φ.symm, map_dvd_iff]
  · rintro rfl
    have u : P.Unitary := by
      have := ev.1 _ (tw ▸ Multiset.mem_singleton_self _)
      rwa [Nat.cast_zero, Int.cast_zero, zero_div, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero] at this
    exact (I.finite k ℓ σ 2 ρ P two_pos g m u fun τ => by simp [inf]).subset fun _ ⟨_, h⟩ => ⟨_, h⟩

theorem isSystem (I : Inputs) (H : IsHeckeFactors κ w χ b e η D) {𝒮 : CompatibleSystem k 2}
    (att : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ), IsIrreducibleGeometric ρ → 𝒮.HasPolynomials σ ρ → IsAttached κ w χ b e D σ (ρ.comp i.autCongr.toMonoidHom))
    (mem : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ), ∃ ρ, IsIrreducibleGeometric ρ ∧ 𝒮.IsMember i σ ρ) : IsSystem w χ b 𝒮 := by
  have key (v : AutomorphicTensorProduct.Pl k) : (v ∉ 𝒮.S ↔ ¬nm v ∣ N) ∧ (v ∉ 𝒮.S → 𝒮.P v = heckePolynomial w χ b (nm v)) ∧
      coefficient w b (nm v) ∈ 𝒮.E ∧ IsIntegral ℤ (coefficient w b (nm v)) := by
    obtain ⟨l, _, -, no⟩ := exists_other j v
    obtain ⟨σ⟩ := exists_equiv l
    obtain ⟨ρ, g, m⟩ := mem l σ
    have hp := (Newform.nm_prime_and_mem_asIdeal j v).1
    have max := (WeilDeligneTheory.ptV k v).max
    have lies : (WeilDeligneTheory.ptV k v).P.LiesOver v.asIdeal := ⟨(WeilDeligneTheory.ptV k v).ov.symm⟩
    obtain ⟨x, frob⟩ := exists_frobenius v max lies
    have a := att l σ ρ g m.polynomials
    obtain ⟨⟨Q, hQ, sum⟩, un, poly⟩ := away H a.factors hp no max lies frob
    have iff := (m.away v no _ max lies).1.trans un.symm
    have fin := 𝒮.finite
    refine ⟨iff, fun n => ((m.away v no _ max lies).2 n x frob).symm.trans (poly (iff.1 n)), ReciprocityAllWeights.GaloisConjugates.mem_of_fixed ReciprocityAllWeights.GaloisConjugates.extension _ fun γ fix => ?_, ?_⟩
    · have a' := att l (σ.trans γ) ρ g (by
        filter_upwards [m.polynomials, 𝒮.S.eventually_cofinite_notMem] with u hu n 𝔓 p q y r
        refine (Polynomial.map_map σ.toRingHom γ.toRingHom _).symm.trans ?_
        rw [hu 𝔓 p q y r]
        exact Polynomial.ext fun t => (coeff_map _ _).trans (fix _ (𝒮.rational u n t)))
      obtain ⟨⟨Q', hQ', sum'⟩, -⟩ := away H a'.factors hp no max lies frob
      rw [show Q' = Q from hQ'.snd.symm.trans hQ.snd, ReciprocityAllWeights.GaloisConjugates.roots_trans, ← map_multiset_sum, sum] at sum'
      exact sum'
    · rw [← sum]
      refine IsIntegral.multiset_sum fun z hz => ?_
      have root := isRoot_of_mem_roots hz
      rw [← σ.apply_symm_apply z] at root ⊢
      exact map_isIntegral_int σ (I.roots k i l 2 ρ g (fun ι => ⟨_, (a.weights ι _).2 rfl, by simp⟩) v no _ max lies x frob Q hQ _
        (root.of_map (f := σ.toRingHom) σ.injective))
  refine ⟨fun v => not_iff_not.1 (key v).1, fun v => (key v).2.1, fun p hp => ?_, fun p hp => ?_⟩ <;> obtain ⟨v, rfl⟩ := exists_place j hp
  · refine ⟨(key v).2.2.1, ?_⟩
    by_cases d : nm v ∣ N
    · rw [not_imp_not.1 (chi_ne_zero χ hp).1 d]
      exact zero_mem _
    · have := 𝒮.rational v ((key v).1.2 d) 0
      rw [(key v).2.1 ((key v).1.2 d), show (heckePolynomial w χ b (nm v)).coeff 0 = χ (nm v) * nm v ^ w by
        rw [coeff_zero_eq_eval_zero]; simp [heckePolynomial]] at this
      have := div_mem this (pow_mem (natCast_mem 𝒮.E (nm v)) w)
      rwa [mul_div_cancel_right₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))] at this
  · exact (key v).2.2.2

variable (i) in
theorem overRat (I : Inputs) : Over i where
  galois κ w N χ f b e η a h := by
    obtain ⟨D, H, all⟩ := attached j i I a h
    obtain ⟨σ₀⟩ := exists_equiv 2
    obtain ⟨ρ₀, g₀, m₀⟩ := (all 2 σ₀).1
    obtain ⟨𝒮, s₀, -, sys⟩ := I.systems k i 2 σ₀ 2 ρ₀ (semisimple g₀).1 (semisimple g₀).2
    have poly (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) (ρ) (p : 𝒮.HasPolynomials σ ρ) : HasEigenvalues w χ b σ ρ := by
      filter_upwards [p, s₀.polynomials, m₀, eventually_exists_frobenius (F := k) (AlgebraicClosure k)] with v p x y ⟨g, 𝔔, max, lies, frob⟩ 𝔓 c d g' frob'
      rw [p 𝔓 c d g' frob', ← x 𝔔 max lies g frob, y 𝔔 max lies g frob]
    have mem (ℓ : ℕ) [Fact ℓ.Prime] (σ : PadicAlgCl ℓ ≃+* ℂ) : ∃ ρ, IsIrreducibleGeometric ρ ∧ 𝒮.IsMember i σ ρ :=
      (sys ℓ σ).imp fun ρ m => ⟨⟨m.1.1.1, (m.2.1.2 ⟨two_pos, g₀.2⟩).2, m.1.1.2, m.1.1.3⟩, m.1⟩
    exact ⟨D, 𝒮, H, isSystem j I H (fun ℓ _ σ ρ g p => ((all ℓ σ).2 ρ g (poly ℓ σ ρ p)).2.1) mem, fun ℓ _ σ =>
      ⟨(mem ℓ σ).imp fun ρ m => ⟨m.1, m.2, ((all ℓ σ).2 ρ m.1 (poly ℓ σ ρ m.2.polynomials)).1⟩, fun ρ g m => ((all ℓ σ).2 ρ g m).2⟩⟩
  unique ℓ _ σ ρ κ κ' w w' N N' χ χ' f b e η f' b' e' η' g a h m a' h' m' := by
    obtain ⟨D, -, all⟩ := attached j i I a h
    obtain ⟨D', -, all'⟩ := attached j i I a' h'
    have x := ((all ℓ σ).2 ρ g m).2.1
    have x' := ((all' ℓ σ).2 ρ g m').2.1
    obtain rfl : w = w' := by
      let ι : Qb →+* PadicAlgCl ℓ := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := PadicAlgCl ℓ)).toRingHom
      simpa using congrArg Multiset.sum ((x'.weights ι _).1 ((x.weights ι _).2 rfl))
    obtain rfl : κ = κ' := by
      have iff := x.odd.symm.trans x'.odd
      obtain rfl | ⟨rfl, -⟩ := a
      · exact (iff.1 rfl).symm
      · exact (a'.resolve_left fun z => nomatch iff.2 z).1.symm
    refine ⟨rfl, I.atkinLehner.unique h h' ?_⟩
    have ae : ∀ᶠ v : AutomorphicTensorProduct.Pl k in cofinite, b' (nm v) = b (nm v) ∧ χ' (nm v) = χ (nm v) := by
      filter_upwards [m, m', eventually_exists_frobenius (F := k) (AlgebraicClosure k)] with v p p' ⟨g, 𝔔, max, lies, frob⟩
      have eq := (p' 𝔔 max lies g frob).symm.trans (p 𝔔 max lies g frob)
      have pos := (Newform.nm_prime_and_mem_asIdeal j v).1.pos
      have ne : (nm v : ℂ) ^ w ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 pos.ne')
      have e0 := congrArg (eval 0) eq
      have e1 := congrArg (eval 1) eq
      simp only [heckePolynomial, coefficient, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X] at e0 e1
      exact ⟨mul_right_cancel₀ (b := rt (nm v) ^ w) (fun z => ne (by rw [← (sqrtNat_pow pos w).2, z]; simp)) (by linear_combination e0 - e1),
        mul_right_cancel₀ ne (by linear_combination e0)⟩
    rw [Alike, ← Nat.cofinite_eq_atTop]
    refine ((eventually_cofinite.1 ae).image fun v => nm v).subset fun p n => ?_
    obtain ⟨hp, n⟩ := Classical.not_imp.1 n
    obtain ⟨v, rfl⟩ := exists_place j hp
    exact ⟨v, n, rfl⟩
  modular ℓ _ σ ρ g := by
    have ex (ρ : Gal(AlgebraicClosure k/k) →* GL (Fin 2) (PadicAlgCl ℓ)) (g : IsIrreducibleGeometric ρ) : ∃ P W, ReciprocityAllWeights.GaloisAwayFromEll.Matches σ ρ P ∧
        IsExact σ (ρ.comp i.autCongr.toMonoidHom) {AutomorphicTensorProduct.cf P two_pos} fun _ => W := by
      obtain ⟨P, -, m⟩ := (I.recip.2 k i ℓ σ 2 two_pos).automorphic ρ g
      obtain ⟨W, -, y⟩ := Factor.exists_isExact I.recip I.un I.good i two_pos g m
      exact ⟨P, W, m, y⟩
    let ι : Qb →+* PadicAlgCl ℓ := (IsAlgClosed.lift (R := ℚ) (S := Qb) (M := PadicAlgCl ℓ)).toRingHom
    obtain ⟨P, W, -, y⟩ := ex ρ g
    obtain ⟨m, w, wt⟩ : ∃ (m : ℤ) (w : ℕ), HasWeights (ρ.comp i.autCongr.toMonoidHom) ι {m, m + w} := by
      have wt := Factor.hasWeights y ι
      obtain ⟨x, z, eq⟩ := Multiset.card_eq_two.1 (Factor.pE_twist_eq_map_hodge Factor.embeddings y (σ.toRingHom.comp (ι.comp (algebraMap k Qb)))).2
      rw [eq] at wt
      rcases le_total x z with l | l
      · exact ⟨x, (z - x).toNat, by rwa [show x + (z - x).toNat = z by omega]⟩
      · exact ⟨z, (x - z).toNat, by rwa [show z + (x - z).toNat = x by omega, Multiset.pair_comm]⟩
    obtain ⟨⟨R₀, tw⟩, geo⟩ := PureGeometricRepresentations.st_twist k i ℓ 2 (ρ.comp i.autCongr.toMonoidHom) (-m)
    replace geo := (geo R₀ tw).1 (by
      rw [PureGeometricRepresentations.Geo, show (ρ.comp i.autCongr.toMonoidHom).comp i.autCongr.symm.toMonoidHom = ρ from MonoidHom.ext fun x => congrArg ρ (i.autCongr.apply_symm_apply x)]
      exact (semisimple g).1)
    obtain ⟨ρ₀, geo₀, rfl⟩ : ∃ ρ₀ : Gal(AlgebraicClosure k/k) →* GL (Fin 2) (PadicAlgCl ℓ), IsGeometric ρ₀ ∧ R₀ = ρ₀.comp i.autCongr.toMonoidHom :=
      ⟨_, geo, MonoidHom.ext fun x => congrArg R₀ (i.autCongr.symm_apply_apply x).symm⟩
    have tw' := tw.symm
    rw [neg_neg] at tw'
    have g₀ : IsIrreducibleGeometric ρ₀ := ⟨geo₀.1, fun U hU => g.2 U fun x v mem => by
      obtain ⟨x, rfl⟩ := i.autCongr.surjective x
      rw [show (ρ (i.autCongr x)).val = _ from tw' x, Matrix.smul_mulVec]
      exact U.smul_mem _ (hU _ v mem), geo₀.2, geo₀.3⟩
    have wt₀ : HasWeights (ρ₀.comp i.autCongr.toMonoidHom) ι {0, (w : ℤ)} := by simpa using tw.hasWeights wt
    obtain ⟨P₀, W₀, m₀, y₀⟩ := ex ρ₀ g₀
    obtain ⟨rfl, p, κ, e, a, le, sh, tr⟩ := infinity j y₀ wt₀
    have u := Factor.unit y₀
    have eq : Factor.twist {AutomorphicTensorProduct.cf P₀ two_pos} w = {AutomorphicTensorProduct.cf (P₀.twAbs (((w : ℤ) : ℂ) / 2)) two_pos} := Multiset.map_singleton ..
    rw [eq] at p sh u
    replace u := u _ (Multiset.mem_singleton_self _)
    obtain ⟨N, χ, f, b, η, h, ev⟩ := I.back k ⟨j⟩ _ κ e u rfl (I.order k _ u fun τ => by
      have := p τ
      rw [BaseChangeAndInduction.pE, Multiset.singleton_bind] at this
      rw [infinitesimalCharacter_eq_of_archimedeanParameter, this]
      simp [AutomorphicRepresentationsGL.pz, neg_div]) le sh
    have odd : IsOdd (ρ.comp i.autCongr.toMonoidHom) ↔ κ = .hol w := .trans (forall₃_congr fun ι c conj => by
      have sq (R : Gal(Qb/k) →* GL (Fin 2) (PadicAlgCl ℓ)) := (involution (M := (R c).val)
        (by rw [← Units.val_mul, ← map_mul, (Factor.embeddings k).2.2 ι c conj, map_one, Units.val_one])).1
      rw [sq, sq, tw'.trace_conj conj, mul_eq_zero, or_iff_right (zpow_ne_zero _ (by simp))]) (parity j a tr).1
    exact ⟨m, ρ₀, κ, w, N, χ, f, b, e, η, a, h, g₀, (matches_iff I.supercuspidalCorrespondence (eq ▸ ev)).2 m₀, tw', weights_iff j y wt, odd, fun ne => odd.2 (a.resolve_right fun z => ne z.2)⟩

omit j in
theorem glue (I : Inputs) (ex : St_example) : Newforms := ⟨I.newforms.1, exists_equiv, ex, fun k _ ⟨j⟩ =>
  have : IsAlgClosure k Qb := ⟨inferInstance, .tower_top (K := ℚ) k⟩
  ⟨⟨IsAlgClosure.equiv k Qb (AlgebraicClosure k)⟩, exists_conj j, fun i => overRat j i I⟩⟩

end MainClauses.ArithmeticGeometry.Deligne
