import Gln.GaussianModel.RankTwo.BaseField.Existence.Takagi.SUnitCount
import Gln.GaussianModel.Foundations.Hecke.Equidistribution
import Gln.GaussianModel.Foundations.Hecke.Characters

noncomputable section
namespace Takagi
open GaussianFoundations.Artin NumberField Ideal Filter Module
open scoped Classical
variable {K B : Type} [Field K] [NumberField K] [CommGroup B] {r : ℕ} {ψ : Ideal (𝓞 K) → B}

theorem arises_complex [IsTotallyComplex K] [Finite B] (S : Subgroup B) (ray : Ray r ψ) (h : ∀ᶠ 𝔭 in away K, 𝔭.absNorm.Prime → ψ 𝔭 ∈ S) : Arises ψ := by
  induction S using WellFoundedLT.induction generalizing K with | _ S ih
  obtain rfl | _ := S.bot_or_nontrivial
  · let M := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
    have : NumberField M := .of_module_finite ℚ _
    have : IsGalois ℚ M := have := IsAlgClosure.ofAlgebraic ℚ K (AlgebraicClosure K); IsGalois.normalClosure ..
    have := IsGalois.tower_top_of_isGalois ℚ K M
    exact ⟨M, _, ‹_›, _, this, 1, ‹_›, (tendsto_under.eventually ray.eventually).mono fun _ a _ _ _ => ray.all h a⟩
  obtain ⟨n, prime, f, onto⟩ : ∃ (n : ℕ) (_ : Fact n.Prime) (f : S →* Multiplicative (ZMod n)), Function.Surjective f := by
    obtain ⟨ι, _, n, l, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite S
    obtain ⟨i⟩ : Nonempty ι := not_isEmpty_iff.1 fun _ => not_subsingleton S e.subsingleton
    exact ⟨_, ⟨Nat.minFac_prime (l i).ne'⟩, (ZMod.castHom (n i).minFac_dvd _).toAddMonoidHom.toMultiplicative.comp ((Pi.evalMonoidHom _ i).comp e.toMonoidHom),
      (ZMod.castHom_surjective (n i).minFac_dvd).comp ((Function.surjective_eval i).comp e.surjective)⟩
  obtain ⟨E, _, _, _, _⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E), IsCyclotomicExtension {n} K E := ⟨CyclotomicField n K, _, inferInstance, _, inferInstance⟩
  have z := IsCyclotomicExtension.zeta_spec n K E
  have := IsCyclotomicExtension.isGalois {n} K E
  have := isCyclic_of_injective _ (z.autToPow_injective K)
  have := isTotallyComplex_of_algebra K E
  replace z := z.toInteger_isPrimitiveRoot
  refine .descend (E := E) ray ?_
  have mem {𝔞 : Ideal (𝓞 E)} (a : Away r 𝔞) : ψ (relNorm (𝓞 K) 𝔞) ∈ S := ray.all h (away_relNorm.2 a)
  replace ray := ray.relNorm E
  let φ (𝔞 : Ideal (𝓞 E)) := if a : Away r 𝔞 then (f ⟨_, mem a⟩).toAdd else 0
  obtain ⟨a, ne, eq⟩ := exists_symbol z (ψ := φ) ray.one_lt.pos.ne' ⟨fun a b => by simp only [φ, a, b, a.mul b, dite_true, ray.mul a b, ← toAdd_mul, ← f.map_mul]; rfl,
    fun d => by
      simp only [φ, away_span d, dite_true, ray.ray d fun φ =>
        (IsTotallyComplex.complexEmbedding_not_isReal (Complex.ofRealHom.comp φ) (RingHom.ext fun _ => Complex.conj_ofReal _)).elim]
      exact f.map_one⟩
  have less : f.ker.map S.subtype < S := (Subgroup.map_subtype_le _).lt_of_not_ge fun le => by
    obtain ⟨x, e⟩ := onto (.ofAdd 1)
    exact one_ne_zero (α := ZMod n) (e.symm.trans ((Subgroup.mem_map_iff_mem S.subtype_injective).1 (le x.2)))
  replace eq : ∀ᶠ 𝔭 in away E, 𝔭.IsMaximal → symbol n _ a 𝔭 = 0 → ψ (relNorm (𝓞 K) 𝔭) ∈ f.ker.map S.subtype :=
    (ray.eventually.and (eventually_inf_principal.1 eq)).mono fun 𝔭 ⟨w, e⟩ m k => ⟨⟨_, mem w⟩, by simpa [φ, w] using (e m).symm.trans k, rfl⟩
  by_cases! root : ∃ b, b ^ n = a
  · obtain ⟨b, rfl⟩ := root
    refine ih _ less ray ((eq.and (eventually_inf_principal.1 (eventually_good (n := n) (ne_zero_pow prime.1.ne_zero ne)))).mono fun 𝔭 ⟨e, k⟩ p => ?_)
    obtain ⟨m, w, p⟩ := k (isMaximal_of_prime p)
    exact e m (by simp [symbol_pow z m w p])
  obtain ⟨L, _, _, _, _, e, same⟩ := exists_kummer z root
  have := e.isCyclic.2 inferInstance
  have := isTotallyComplex_of_algebra E L
  refine .descend ray (ih _ less (ray.relNorm L) (((tendsto_under.eventually eq).and same).mono fun P ⟨eq, same⟩ p => ?_))
  have m := isMaximal_of_prime p
  have k : IsArithFrobAt (𝓞 E) (1 : Gal(L/E)) P := ((prime_frob p).2 ⟨P.absNorm_mem, fun x => Ideal.Quotient.eq.1 (by
    let := Ideal.Quotient.field P
    have := Fintype.ofFinite (𝓞 L ⧸ P)
    exact (Nat.card_eq_fintype_card (α := 𝓞 L ⧸ P) ▸ FiniteField.pow_card (x : 𝓞 L ⧸ P)).symm)⟩).2
  rw [relNorm_eq_under k]; exact eq (IsMaximal.under _ P) ((same m 1 k).trans (map_one _))

theorem arises [Finite B] (ray : Ray r ψ) : Arises ψ := by
  obtain ⟨E, _, _, _, _⟩ : ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra K E), IsCyclotomicExtension {3} K E := ⟨CyclotomicField 3 K, _, inferInstance, _, inferInstance⟩
  have z := IsCyclotomicExtension.zeta_spec 3 K E
  have := IsCyclotomicExtension.isGalois {3} K E
  have := isCyclic_of_injective _ (z.autToPow_injective K)
  have := nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by simp) z)
  exact .descend ray (arises_complex ⊤ (ray.relNorm E) (by simp))

theorem exists_field [Finite B] (ray : Ray r ψ) (onto : ∀ b, ∃ 𝔞, Away r 𝔞 ∧ ψ 𝔞 = b) :
    ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra K H), IsAbelianGalois K H ∧ finrank K H = Nat.card B ∧
      ∀ᶠ P in away H, P.IsMaximal → (ψ (P.under (𝓞 K)) = 1 ↔ P.absNorm = (P.under (𝓞 K)).absNorm) := by
  obtain ⟨M, _, _, _, _, χ, -, same⟩ := arises ray
  let H := IntermediateField.fixedField χ.ker
  let e := (IsGalois.normalAutEquivQuotient χ.ker).symm.trans (QuotientGroup.quotientKerEquivOfSurjective χ fun b => by
    obtain ⟨_, a, rfl⟩ := onto b
    refine ray.all (P := (∃ g, χ g = ·)) ((eventually_above same).mono fun 𝔭 above p => ?_) a
    obtain ⟨P, k, m, rfl, g, f⟩ := above (isMaximal_of_prime p)
    exact ⟨g, (k m g f).symm⟩)
  have : IsMulCommutative Gal(H/K) := ⟨⟨fun a b => e.injective (by rw [e.map_mul, e.map_mul, mul_comm])⟩⟩
  obtain ⟨s, s0, art, frob⟩ := exists_isFrob K H
  refine ⟨H, _, inferInstance, _, {}, (IsGalois.card_aut_eq_finrank ..).symm.trans (Nat.card_congr e.toEquiv), ?_⟩
  filter_upwards [eventually_above same, tendsto_under.eventually (eventually_away (K := K) s0)] with Q above w max
  obtain ⟨g, f, eq⟩ : ∃ g : Gal(H/K), IsArithFrobAt (𝓞 K) g Q ∧ ψ (Q.under (𝓞 K)) = e g := by
    obtain ⟨P, k, m, rfl, -⟩ := above max
    obtain ⟨g, f⟩ := exists_frob K P
    exact ⟨IsGalois.normalAutEquivQuotient χ.ker g, frob_restrict f, by rw [under_under, k m g f, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]; rfl⟩
  rw [eq, e.map_eq_one_iff]
  refine ⟨by rintro rfl; rw [← relNorm_eq_under f, absNorm_relNorm], fun k => (frob Q g max w f).symm.trans (frob Q 1 max w (frob_iff.2 fun x => k ▸ Ideal.Quotient.eq.1 ?_))⟩
  let := Ideal.Quotient.field Q
  have := Fintype.ofFinite (𝓞 H ⧸ Q)
  exact (Nat.card_eq_fintype_card (α := 𝓞 H ⧸ Q) ▸ FiniteField.pow_card (x : 𝓞 H ⧸ Q)).symm

open GaussianFoundations Topology
open GaussianFoundations.Ideles hiding Class

variable {S : Subgroup (Ideles.Class K)} (o : IsOpen (S : Set (Ideles.Class K)))
include o

theorem exists_ray : ∃ (r : ℕ) (ψ : Ideal (𝓞 K) → Ideles.Class K ⧸ S), Artin.Ray r ψ ∧ ∀ v : Place K, ψ v.asIdeal = primeClass v := by
  obtain ⟨N, n, sub⟩ := exists_U_subset (o.mem_nhds S.one_mem)
  let m : Idele K →* Ideles.Class K ⧸ S := (QuotientGroup.mk' S).comp (QuotientGroup.mk' _)
  have := QuotientGroup.discreteTopology o
  have one (y : Idele K) (p : ∀ w, 0 < (arch y.1).1 w) (h : ∀ v, ‖ev v y.1‖ = 1 ∧ ‖ev v y.1 - 1‖ ≤ ‖(N : v.adicCompletion K)‖) : m y = 1 := by
    have : m (y / _) = 1 := (QuotientGroup.eq_one_iff _).2 (sub ⟨_, RayClassTheory.div_mem_level p h, rfl⟩)
    have e : m (RayClassTheory.expIdele K (RayClassTheory.logIdele y)) = m (RayClassTheory.expIdele K 0) :=
      PreconnectedSpace.constant inferInstance (QuotientGroup.continuous_mk.comp (QuotientGroup.continuous_mk.comp RayClassTheory.continuous_expIdele))
    simpa [e] using this
  have l : 1 < 2 * N := by omega
  let I (𝔞 : Ideal (𝓞 K)) := ∏ᶠ v : Place K, primeIdele v ^ multiplicity v.asIdeal 𝔞
  refine ⟨2 * N, (m <| I ·), ⟨l, fun {𝔞 𝔟} a b => ?_, fun {a} d p => ?_⟩, fun v => congrArg m ?_⟩
  · rw [← map_mul, ← finprod_mul_distrib (HeckeCharacters₂.finite_pow _ (a.ne_bot l)) (HeckeCharacters₂.finite_pow _ (b.ne_bot l))]
    exact congrArg m (finprod_congr fun v => by rw [multiplicity_mul v.prime (.of_prime_left v.prime ((a.mul b).ne_bot l)), pow_add])
  · have ne := (away_span d).ne_zero l
    have e v : ev v (I (span {a})).1 = ev v (primeIdele v).1 ^ multiplicity v.asIdeal (span {a}) := by
      rw [← fin_eq_ev, map_finprod _ (HeckeCharacters₂.finite_pow _ ((away_span d).ne_bot l)), finprod_eq_single _ v fun w n => by simp [primeIdele, fin_ne n.symm], map_pow]; rfl
    refine (div_eq_one.1 ((m.map_div (diag (.mk0 _ ne)) _).symm.trans (one _ (fun w => ?_) fun v => ?_))).symm.trans
      (congrArg QuotientGroup.mk ((QuotientGroup.eq_one_iff _).2 ⟨_, rfl⟩))
    · have : arch (I (span {a})).1 = 1 := finprod_induction (fun y : Idele K => arch y.1 = 1) (by simp) (by simp +contextual) (by simp)
      rw [← mul_one (arch _), ← this, ← map_mul, ← Units.val_mul, div_mul_cancel]
      simpa using p (InfinitePlace.embedding_of_isReal w.2)
    have u : ‖ev v (diag (.mk0 _ ne) / I (span {a})).1‖ = 1 := by
      rw [div_eq_mul_inv, Units.val_mul, map_mul, ev_inv, e, diag_val, ev_algebraMap, norm_mul, Units.val_mk0,
        norm_eq_zpow ((valued_algebraMap v _).trans ((v.valuation_of_algebraMap a).trans (v.intValuation_eq_exp_neg_multiplicity (by simpa using ne))))]
      simp [(one_lt_pnorm v).pos.ne']
    refine ⟨u, ?_⟩
    obtain ⟨c, k⟩ := (Nat.cast_dvd_cast (dvd_mul_left N 2)).trans d
    rw [← show algebraMap K (v.adicCompletion K) (N : 𝓞 K) = N from map_natCast _ N]
    by_cases mem : ↑N ∈ v.asIdeal
    · rw [div_eq_mul_inv, Units.val_mul, map_mul, ev_inv, e, multiplicity_eq_zero_of_not_dvd fun d =>
        v.asIdeal.one_notMem ((Submodule.sub_mem_iff_right _ (dvd_span_singleton.1 d)).1 (k ▸ mul_mem_right _ _ mem))]
      simpa [eq_add_of_sub_eq k] using mul_le_of_le_one_right (norm_nonneg _) (norm_int_le v c)
    · exact (norm_sub_le_max ..).trans (by rw [u, norm_one, max_self]; exact not_lt.1 (mt (norm_int_lt_iff ..).1 mem))
  · refine (finprod_eq_single _ v fun w n => ?_).trans (by simp [multiplicity_self, FiniteMultiplicity.of_prime_left v.prime v.ne_bot])
    rw [multiplicity_eq_zero_of_not_dvd fun d => n (IsDedekindDomain.HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq w.prime v.prime).1 d)), pow_zero]

theorem real_eq_one (t) : (Ideles.real K t : _ ⧸ S) = 1 :=
  have := QuotientGroup.discreteTopology o
  (PreconnectedSpace.constant (y := 0) inferInstance (QuotientGroup.continuous_mk.comp continuous_real)).trans (by simp)

theorem finiteIndex : S.FiniteIndex :=
  have := QuotientGroup.discreteTopology o
  have : Finite (Ideles.Class K ⧸ S) := Set.finite_univ_iff.1 ((Ideles.isCompact_ker.image QuotientGroup.continuous_mk).finite_of_discrete.subset
    fun c _ => ⟨c.out / Ideles.real K (pos c.out), by simp, by simp [real_eq_one o]⟩)
  Subgroup.finiteIndex_of_finite_quotient

theorem exists_prime (c : Ideles.Class K) (r : ℕ) : ∃ v : DegOne K, r < pnorm v.1 ∧ (primeClass v.1 : _ ⧸ S) = c := by
  have := QuotientGroup.discreteTopology o
  obtain ⟨f, f1, f0, k, p⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := c))
    ((isClosed_discrete {(c : _ ⧸ S)}ᶜ).preimage QuotientGroup.continuous_mk) (by simp)
  obtain ⟨R, bound⟩ := k.exists_bound_of_continuousOn continuous_pos.continuousOn
  have ne := (PrimeFacts.tendsto_flow (onto K) f f.2 k).eventually_ne
    (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (X := flow K) (μ := MeasureTheory.volume) (x := c)
      (f.2.comp (map_continuous (toFlow K).symm)) k (p · |>.1) ((f1 rfl).trans_ne one_ne_zero)).ne'
  obtain ⟨t, ne, l⟩ := ((eventually_comap.1 ne).and (eventually_gt_atTop (Real.log r + R))).exists
  obtain ⟨v, ne⟩ : ∃ v : DegOne K, f (primeClass v.1 * (Ideles.real K t)⁻¹) ≠ 0 :=
    not_forall.1 fun h => ne (Ideles.real K t) (pos_real t) ((tsum_congr fun v => mul_eq_zero_of_right _ (h v)).trans tsum_zero)
  have := abs_le.1 (show |Real.log (pnorm v.1) + -t| ≤ R by simpa using bound _ (subset_closure ne))
  exact ⟨v, not_le.1 fun h => by linarith [Real.log_le_log (Nat.cast_pos.2 v.2.pos) (Nat.cast_le.2 h)], by simpa [real_eq_one o] using mt (@f0 _) ne⟩

theorem exists_classField : ∃ (H : Type) (_ : Field H) (_ : NumberField H) (_ : Algebra K H), IsAbelianGalois K H ∧ finrank K H = S.index ∧
    ∀ᶠ P : Place H in cofinite, primeClass (P.under (𝓞 K)) ∈ S ↔ pnorm P = pnorm (P.under (𝓞 K)) := by
  have := finiteIndex o
  obtain ⟨r, ψ, ray, e⟩ := exists_ray o
  obtain ⟨H, _, _, _, abelian, deg, s, s0, h⟩ := exists_field ray <| QuotientGroup.forall_mk.2 fun c =>
    let ⟨v, l, k⟩ := exists_prime o c r; ⟨v.1.asIdeal, Nat.coprime_of_lt_prime ray.one_lt.pos.ne' l v.2, (e _).trans k⟩
  refine ⟨H, _, ‹_›, _, abelian, deg, mem_of_superset (finite_factors (I := span {(s : 𝓞 H)}) (by simpa using s0.ne')).compl_mem_cofinite fun P n => ?_⟩
  refine .trans ?_ (h P.asIdeal (away_iff_isCoprime.2 (HeckeCharacters₂.coprime_iff.2 n)) P.isMaximal)
  rw [← QuotientGroup.eq_one_iff, ← e]; rfl

end Takagi
