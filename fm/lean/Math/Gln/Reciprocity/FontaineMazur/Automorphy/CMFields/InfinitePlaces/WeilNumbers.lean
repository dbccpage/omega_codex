import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.HeckeCharacters
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CharacterPeriods.GaloisFrobeniusEquation

noncomputable section

open NumberField IsDedekindDomain Filter Topology Polynomial

namespace FontaineMazurTheory.Automorphy.CMFields.Algebraic

open Character Character.Euler Traces.Galois Completion

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {χ : AutomorphicRepresentationsGL.Hecke E}

variable (χ) in
theorem exists_pow_units : ∃ M > 0, ∀ u ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits E, χ.χ (1, u) ^ M = 1 := by
  have near := LocalCoefficients.Gal.open_ker (k := E) (ν := χ.χ.comp ((MonoidHom.inr _ _).comp (MonoidHom.snd _ _)))
    (χ.cont.comp (continuous_const.prodMk continuous_snd)) fun _ _ => χ.χ.map_one
  let f : AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits E →* ℂˣ := χ.χ.comp ((MonoidHom.inr _ _).comp (AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits E).subtype)
  have : CompactSpace (AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits E) := isCompact_iff_compactSpace.1 AutomorphicRepresentationsGL.isCompact_UO
  have cont : Continuous fun u : AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits E => ((1, u.1) : AutomorphicRepresentationsGL.IdeleGroup₃ E) := continuous_const.prodMk continuous_subtype_val
  have := f.ker.quotient_finite_of_isOpen (f.ker.isOpen_of_mem_nhds (g := 1) ((cont.tendsto 1).eventually near))
  exact ⟨f.ker.index, Nat.card_pos, fun u hu => (map_pow f ⟨u, hu⟩ _).symm.trans (f.ker.pow_index_mem _)⟩

theorem exists_generator (v : Place E) : ∃ (x : 𝓞 E) (y : Eˣ), y.val = x ∧
    (AutomorphicRepresentationsGL.principalIdele₂ E y).2 / (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (SymplecticTransfer.unif v)).2 ^ classNumber E ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeleUnits E := by
  classical
  obtain ⟨x, span⟩ : ∃ x, v.asIdeal ^ classNumber E = Ideal.span {x} := by
    have : ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ classNumber E = 1 := pow_card_eq_one
    rw [← map_pow, SubmonoidClass.mk_pow, ClassGroup.mk0_eq_one_iff] at this
    exact this.principal
  have ne : x ≠ 0 := fun zero => pow_ne_zero _ v.ne_bot (span.trans (Ideal.span_singleton_eq_bot.2 zero))
  obtain ⟨y, eq⟩ := (RingOfIntegers.coe_ne_zero_iff.2 ne).isUnit
  refine ⟨x, y, eq, AutomorphicRepresentationsGL.mem_integralFiniteAdeleUnits_iff.2 fun w => ?_⟩
  have value : Valued.v (AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.principalIdele₂ E y).2.val) = w.intValuation x := by
    rw [← w.valuation_of_algebraMap (K := E), Algebra.cast, ← eq, ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']; rfl
  rw [w.intValuation_if_neg ne, ← span, Associates.mk_pow, Associates.count_pow v.associates_irreducible.ne_zero w.associates_irreducible] at value
  rw [div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv, Units.val_pow_eq_pow_val, map_pow, norm_mul, norm_inv, norm_pow,
    SymplecticTransfer.norm_of_val w value, show (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v (SymplecticTransfer.unif v)).2.val = AutomorphicRepresentationsGL.upd v 1 (SymplecticTransfer.unif v).val from rfl]
  rcases eq_or_ne w v with rfl | other
  · rw [Associates.count_self w.associates_irreducible, AutomorphicRepresentationsGL.ev_update_self, SymplecticTransfer.norm_unif]
    simp [(SymplecticTransfer.residueCard_pos₃ w).ne']
  · rw [Associates.count_eq_zero_of_ne w.associates_irreducible v.associates_irreducible
      fun same => other (HeightOneSpectrum.ext (Associates.mk_injective same)), AutomorphicRepresentationsGL.ev_update_ne other]
    simp

theorem exists_pow_eq [IsTotallyComplex E] {a : (E →+* ℂ) → ℕ} (h : LocalCoefficients.Alg χ fun e => a e) :
    ∃ N > 0, ∀ v, ∃ x : 𝓞 E, heckeValue χ v ^ N = ∏ e : E →+* ℂ, e x ^ a e := by
  obtain ⟨M, pos, one⟩ := exists_pow_units χ
  refine ⟨classNumber E * M, Nat.mul_pos (classNumber_pos E) pos, fun v => ?_⟩
  obtain ⟨x, y, eq, unit⟩ := exists_generator v
  have finite : χ.χ (1, (AutomorphicRepresentationsGL.principalIdele₂ E y).2) ^ M = χ.loc v (SymplecticTransfer.unif v) ^ (classNumber E * M) := by
    have : χ.χ.comp (MonoidHom.inr _ _) _ ^ M = 1 := one _ unit
    rw [_root_.map_div, map_pow, div_pow, div_eq_one, ← pow_mul] at this
    exact χ.loc_apply .. ▸ this
  have infinite := h ((AutomorphicRepresentationsGL.principalIdele₂ E y).1, 1) rfl fun w => (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2).elim
  have value (e : E →+* ℂ) : (WeilDeligneTheory.R.archimedeanComponentAt e ((AutomorphicRepresentationsGL.principalIdele₂ E y).1, 1) : ℂ) = e x := eq ▸ WeilDeligneTheory.R.archimedeanComponentAt_principal e y
  refine ⟨x ^ M, ?_⟩
  rw [heckeValue, ← Units.val_pow_eq_pow_val, ← finite, eq_inv_of_mul_eq_one_right ((LocalCoefficients.BaseChangeRankOne.split χ _).symm.trans (χ.triv y)), infinite]
  simp [value, ← Finset.prod_pow, pow_right_comm _ M]

theorem exists_field [IsCMField E] (a : (E →+* ℂ) → ℕ) : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ), ∀ x : 𝓞 E,
    ∃ y, j y = ∏ e : E →+* ℂ, e x ^ a e ∧ _root_.IsIntegral ℤ y ∧ ∀ q : ℕ, ‖j y‖ = q → ∀ i : K →+* ℂ, ‖i y‖ = q := by
  obtain ⟨K, _, _, j, f, hf⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (j : K →+* ℂ) (f : (E →+* ℂ) → E →+* K), ∀ e x, j (f e x) = e x :=
    ⟨IntermediateField.normalClosure ℚ E ℂ, _, {}, algebraMap _ _,
      fun e => e.codRestrict _ fun x => e.toRatAlgHom.fieldRange_le_normalClosure ⟨x, rfl⟩, fun _ _ => rfl⟩
  refine ⟨K, _, ‹_›, j, fun x => ⟨∏ e, f e x ^ a e, by simp [hf], .prod _ fun e _ => (map_isIntegral_int (f e) x.2).pow _, fun q norm i => ?_⟩⟩
  have square (i : K →+* ℂ) : i ((∏ e, f e x ^ a e) * ∏ e, f e (IsCMField.complexConj E x) ^ a e) = (‖i (∏ e, f e x ^ a e)‖ : ℂ) ^ 2 := by
    have conj (e) : i (f e (IsCMField.complexConj E x)) = _ := IsCMField.complexEmbedding_complexConj E (i.comp (f e)) x
    simp only [← Complex.mul_conj', map_mul, map_prod, map_pow, conj, RingHom.comp_apply]
  have := square i
  rw [j.injective ((square j).trans (show _ = j (q ^ 2) by rw [norm]; simp)), map_pow, map_natCast] at this
  exact (sq_eq_sq₀ (norm_nonneg _) q.cast_nonneg).1 (mod_cast this.symm)

variable {ℓ m : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {ψ : Gal(CharactersWithLocalConditions.Qb/E) →* GL (Fin 1) (PadicAlgCl ℓ)}

theorem matches_of_values [IsCMField E] {S} {z : Place E → ℂ} {a : (E →+* ℂ) → ℕ} (cont : Continuous ψ)
    (poly : HasPolynomials S ψ fun v => X - C (σ.symm (v.asIdeal.absNorm ^ m * z v))) (unit : ∀ v, ‖z v‖ = 1)
    (values : ∀ v : Place E, ∃ x : 𝓞 E, v.asIdeal.absNorm ^ m * z v = ∏ e : E →+* ℂ, e x ^ a e) :
    Matches σ.toRingHom (2 * m) (extendedTrace ψ) fun v => {z v} := by
  obtain ⟨bad, covers⟩ : ∃ bad, HasseWeil.Covers bad ℓ S := ⟨insert ℓ ((discr E).natAbs.primeFactors ∪ S.image (·.residueChar)),
    by simp, fun hp good dvd => good (by simp [hp, Int.natCast_dvd.1 dvd, discr_ne_zero]),
    fun good mem => good (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ mem)))⟩
  obtain ⟨K, _, _, j, all⟩ := exists_field a
  choose x hx using values
  choose y hy integral pure using fun v => all (x v)
  simp only [← hx] at hy
  have power (v : Place E) : √v.residueChar ^ (residueDegree v * (2 * m)) = (v.asIdeal.absNorm ^ m : ℕ) := by
    rw [mul_left_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _), pow_mul, ← pow_residueDegree v]; simp
  refine MatchesOutside.matches ⟨covers.isArithmetic (j := σ.symm.toRingHom.comp j) (P := fun v => X - C (y v))
    (by simp only [← hy] at poly; simpa using poly) cont (fun v _ k => ?_) fun v _ e α hα => ?_, fun v good φ hφ i => ?_⟩
  · rw [coeff_sub, coeff_X, coeff_C]
    refine .sub ?_ ?_ <;> split_ifs <;> simp [isIntegral_one, isIntegral_zero, integral]
  · obtain rfl : α = e (y v) := by simpa using hα
    exact power v ▸ pure v _ (by simp [hy, unit]) e
  · rw [(covers.trace_pow poly good hφ).2, roots_X_sub_C, powerSum, powerSum]
    split_ifs with dvd
    · obtain ⟨i, rfl⟩ := dvd
      have ne : v.asIdeal.absNorm ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot
      rw [mul_right_comm, pow_mul, ← Complex.ofReal_pow, power, Nat.mul_div_cancel_left _ (residueDegree_pos v), div_eq_iff (by simp [ne])]
      simp [mul_pow, mul_comm]
    · simp

variable {a : (E →+* ℂ) → ℤ} {ν : CharactersWithLocalConditions.G → (AutomorphyLiftingStatement.Ol ℓ)ˣ}

theorem exists_line (h : LocalCoefficients.IsRChar σ χ a ν) : ∃ ψ : Gal(CharactersWithLocalConditions.Qb/E) →* GL (Fin 1) (PadicAlgCl ℓ),
    (∀ g, (ψ g).val 0 0 = (ν (inclusion CharactersWithLocalConditions.Qb E g)).val.val) ∧ Continuous ψ ∧
      ∃ S, HasPolynomials S ψ fun v => X - C (σ.symm (heckeValue χ v)) := by
  obtain ⟨⟨mul, one, cont⟩, reciprocity⟩ := h.rc
  obtain ⟨f, hf⟩ : ∃ f : Gal(CharactersWithLocalConditions.Qb/E) →* PadicAlgCl ℓ, ⇑f = fun g => (ν (toFixing E g)).val.val :=
    ⟨⟨⟨_, one⟩, fun g g' => mul _ (toFixing E g).2 _ (toFixing E g').2⟩, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Gal(CharactersWithLocalConditions.Qb/E) →* GL (Fin 1) (PadicAlgCl ℓ), ∀ g, (ψ g).val = Matrix.diagonal fun _ => f g :=
    ⟨((Matrix.scalar (Fin 1)).toMonoidHom.comp f).toHomUnits, fun _ => rfl⟩
  have cont : Continuous f := hf ▸ cont.comp_continuous (isOpenEmbedding_inclusion CharactersWithLocalConditions.Qb E).continuous fun g => (toFixing E g).2
  have finite := eventually_cofinite.1 ((LocalCoefficients.BaseChangeRankOne.unr_ae χ).and (tendsto_residueChar.eventually (eventually_cofinite_ne ℓ)))
  refine ⟨ψ, fun g => by rw [hψ, hf]; rfl, .of_coeHom_comp ((continuous_pi fun _ => cont).matrix_diagonal.congr fun g => (hψ g).symm),
    finite.toFinset, fun v good P max lies => ?_⟩
  obtain ⟨unr, ne⟩ := not_not.1 (finite.mem_toFinset.not.1 good)
  have off : (ℓ : CharactersWithLocalConditions.Zb) ∉ P := fun mem => ne ((Nat.prime_dvd_prime_iff_eq v.residueChar_prime Fact.out).1
    ((natCast_mem_iff v ℓ).1 (lies.over.ge (by simpa))))
  obtain rfl : v = (PolarisedDeformation.pt E P max).v := HeightOneSpectrum.ext lies.over
  have value (g) (hg : (toFixing E g).1 ∈ (PolarisedDeformation.pt E P max).W) : f g = σ.symm (heckeValue χ (PolarisedDeformation.pt E P max).v ^ (-WeilDeligneTheory.deg E P (toFixing E g))) := by
    rw [σ.eq_symm_apply, hf]
    exact (reciprocity P max off ⟨_, hg⟩).trans ((LocalLanglandsCorrespondence.ml.chQ_unramified (PolarisedDeformation.pt E P max) (χ.loc _) unr hg).symm.trans (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ hg)).symm
  refine ⟨fun g hg => Units.ext ?_, fun g hg => ?_⟩
  · have inertia : (toFixing E g).1 ∈ WeilDeligneTheory.LocalInertiaGroup E P := ⟨hg, (toFixing E g).2⟩
    have mem := (WeilDeligneTheory.weil.le (PolarisedDeformation.pt E P max)).1 inertia
    simp [hψ, value _ mem, show WeilDeligneTheory.deg E P (toFixing E g) = 0 from (WeilDeligneTheory.weil.ker _ _ mem).1.2 inertia]
  · have frobenius : CharactersWithLocalConditions.IsFrob E P (toFixing E g) := ⟨(toFixing E g).2, hg⟩
    have mem : (toFixing E g).1 ∈ (PolarisedDeformation.pt E P max).W := Subgroup.subset_closure frobenius
    rw [hψ, Matrix.charpoly_diagonal]
    simp [value _ mem, show WeilDeligneTheory.deg E P (toFixing E g) = 1 from (WeilDeligneTheory.weil.ker _ _ mem).2.2 frobenius]

end FontaineMazurTheory.Automorphy.CMFields.Algebraic
