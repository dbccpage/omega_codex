import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.ConjugatePrimes
import Gln.Results.Clauses.LFunctions.Varieties.EulerFactors
import Gln.Results.Clauses.EtaleCohomology.Automorphy.WeilConjectures
import Gln.Results.Clauses.EtaleCohomology.Automorphy.CommonIsobaricSum
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.WeilDeligneTraces
import Gln.Results.Clauses.LFunctions.DualFunctionalEquation.Main
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Main
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.GrothendieckWeilDeligne
import Gln.PadicHodgeTheory.DeRham.Global.Main
import Gln.Reciprocity.FontaineMazur.WeightMonodromy

set_option autoImplicit false

open NumberField IsDedekindDomain Matrix Filter Polynomial Module.End
open scoped IntermediateField

namespace MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime

namespace Arith

section

variable {L : Type} [Field L] {r q : ℕ} {Φ : Matrix (Fin r) (Fin r) L} {α : L}

theorem root_iff : Φ.charpoly.IsRoot α ↔ maxGenEigenspace Φ.mulVecLin α ≠ ⊥ := by
  rw [← Matrix.charpoly_toLin', ← hasEigenvalue_iff_isRoot_charpoly]
  exact (hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)).symm

theorem mem_roots_map (σ : L →+* ℂ) : σ α ∈ (Φ.charpoly.map σ).roots ↔ Φ.charpoly.IsRoot α :=
  (mem_roots ((charpoly_monic _).map _).ne_zero).trans (isRoot_map_iff σ.injective)

variable [CharZero L]

theorem isIntegral_of_span {k : ℤ → ℤ} (span : ⨆ i, FontaineMazurTheory.weightSpace Φ q (k i) = ⊤) (root : Φ.charpoly.IsRoot α) : IsIntegral ℤ α := by
  by_contra no
  refine root_iff.1 root (disjoint_top.1 ((independent_maxGenEigenspace Φ.mulVecLin α).mono_right
    (span.ge.trans (iSup_le fun i => iSup₂_le fun β hβ => ?_))))
  exact le_iSup₂_of_le β (fun e => no (e ▸ hβ.1)) le_rfl

theorem mem_aroots_iff (σ : L →+* ℂ) (rat : IsIntegral ℚ α) {z : ℂ} : z ∈ (minpoly ℚ α).aroots ℂ ↔ ∃ e : L →+* ℂ, e α = z := by
  refine ⟨fun h => ?_, ?_⟩
  · have := IntermediateField.adjoin.finiteDimensional rat
    have : Countable ℚ⟮α⟯ := Finsupp.Countable.of_moduleFinite (R := ℚ)
    obtain ⟨γ, e⟩ := ReciprocityAllWeights.GaloisConjugates.extension ℚ⟮α⟯ (σ.comp (algebraMap _ L)) ((IntermediateField.algHomAdjoinIntegralEquiv ℚ rat).symm ⟨z, h⟩).toRingHom
    exact ⟨γ.toRingHom.comp σ, (e (IntermediateField.AdjoinSimple.gen ℚ α)).trans (IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ rat ⟨z, h⟩)⟩
  · rintro ⟨e, rfl⟩
    exact mem_aroots.2 ⟨minpoly.ne_zero rat, (aeval_algHom_apply e.toRatAlgHom α _).trans (by rw [minpoly.aeval, map_zero])⟩

theorem weightSpace_eq (σ : L →+* ℂ) (int : ∀ α, Φ.charpoly.IsRoot α → IsIntegral ℤ α) (k : ℤ) : FontaineMazurTheory.weightSpace Φ q k = ReciprocityAllWeights.WeightMonodromy₂.weightPart Φ q k := by
  refine iSup_congr fun α => ?_
  by_cases bot : maxGenEigenspace Φ.mulVecLin α = ⊥
  · rw [bot, iSup_bot, iSup_bot]
  have i := int α (root_iff.2 bot)
  refine iSup_congr_Prop ⟨fun h e => ?_, fun h => ⟨i, fun z hz => ?_⟩⟩ fun _ => rfl
  · rw [h.2 _ ((mem_aroots_iff σ i.tower_top).2 ⟨e, rfl⟩), Variety.sq_rpow]
  · obtain ⟨e, rfl⟩ := (mem_aroots_iff σ i.tower_top).1 hz
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ((h e).trans (Variety.sq_rpow q k).symm)

end

theorem roots_eq {x : WeilDeligneTheory.Pt} {E E' : Type} [Field E] [Field E'] {n n' : ℕ} {σ : E →+* ℂ} {σ' : E' →+* ℂ} {V : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E n} {V' : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P E' n'}
    (h : (V.map σ).par = (V'.map σ').par) (g : x.W) : ((V.ρ g).charpoly.map σ).roots = ((V'.ρ g).charpoly.map σ').roots := by
  have tr {n : ℕ} (U : WeilDeligneTheory.WeilDeligneRep₂ x.k x.P ℂ n) (k : ℕ) : (U.ρ g ^ k).trace = WeilDeligneTheory.chP x U.par (g ^ k : x.W) :=
    ((congrFun (WeilDeligneTheory.P.character_par U) _).trans ((dif_pos (g ^ k).2).trans (congrArg Matrix.trace (map_pow U.ρ g k)))).symm
  refine AutomorphicRepresentationsGL.psum_inj fun k => ?_
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, ← AutomorphicRepresentationsGL.tr_pow, ← AutomorphicRepresentationsGL.tr_pow]
  exact (tr (V.map σ) k).trans ((congrArg (WeilDeligneTheory.chP x · _) h).trans (tr (V'.map σ') k).symm)

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ ℓ₁ r r₁ w : ℕ} [Fact ℓ.Prime] [Fact ℓ₁.Prime] {σ : PadicAlgCl ℓ ≃+* ℂ} {σ₁ : PadicAlgCl ℓ₁ ≃+* ℂ}
  {ρ : Gal(AlgebraicClosure F/F) →* GL (Fin r) (PadicAlgCl ℓ)} {ρ₁ : Gal(AlgebraicClosure F/F) →* GL (Fin r₁) (PadicAlgCl ℓ₁)} {A : AutomorphicTensorProduct.Isob F}

theorem isGeometric (cont : Continuous ρ) (h : IsArithmetic ρ w) (k : FontaineMazurTheory.IsDeRham ρ ∨ IsSemisimple ρ) : IsGeometric ρ := by
  obtain ⟨E, _, _, j, S, P, frob, int, size⟩ := h
  refine ⟨cont, (S.finite_toSet.image HeightOneSpectrum.asIdeal).subset fun 𝔭 ⟨𝔓, max, lies, g, hg, ne⟩ => ?_,
    k.elim id (GlobalDeRham.arithmeticRepresentationsAreDeRham F E ℓ j w r ρ S P cont frob int size)⟩
  have : 𝔭.IsMaximal := lies.over ▸ Ideal.isMaximal_under_of_isIntegral_of_isMaximal 𝔓
  exact ⟨⟨𝔭, this.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField this (RingOfIntegers.not_isField F)⟩,
    by_contra fun out => ne ((frob _ out 𝔓 max lies).1 g hg), rfl⟩

theorem isPure (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (h : IsArithmetic ρ w) : IsPure σ (ρ.comp c.autCongr.toMonoidHom) w := by
  obtain ⟨E, _, _, j, S, P, frob, int, size⟩ := h
  have := Etale.infinite_places F
  refine Eventually.frequently (S.eventually_cofinite_notMem.mono fun 𝔭 out 𝔔 max' lies' g acts' α root => ?_)
  obtain ⟨𝔓, max, lies, -, acts⟩ := Variety.exists_prime c.symm max' lies'
  have eq := (frob 𝔭 out 𝔓 max lies).2 _ (acts g _ acts')
  rw [← map_inv] at eq
  have mem : σ α ∈ ((P 𝔭).map (σ.toRingHom.comp j)).roots := by
    rw [← Polynomial.map_map, ← eq]
    exact (mem_roots_map σ.toRingHom).2 root
  rw [size 𝔭 out _ _ mem, ← Variety.sq_rpow, Int.cast_natCast]

theorem companion (h : IsArithmetic ρ w) (m : Matches σ ρ A) (m₁ : Matches σ₁ ρ₁ A) (geo : IsGeometric ρ₁) : IsArithmetic ρ₁ w := by
  obtain ⟨E, _, _, j, S, P, frob, int, size⟩ := h
  have unr : ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ 𝔔 : Ideal (𝓞 (AlgebraicClosure F)), 𝔔.IsMaximal → 𝔔.LiesOver v.asIdeal →
      ∀ g ∈ 𝔔.inertia Gal(AlgebraicClosure F/F), ρ₁ g = 1 := by
    refine (geo.ramified.preimage (f := HeightOneSpectrum.asIdeal) fun _ _ _ _ => HeightOneSpectrum.ext).subset fun v hv => ?_
    by_contra k
    exact hv fun 𝔔 max lies g hg => not_not.1 fun ne => k ⟨𝔔, max, lies, g, hg, ne⟩
  have fin := eventually_cofinite.1 ((S.eventually_cofinite_notMem.and unr).and (m.and m₁))
  have good (𝔭) (out : 𝔭 ∉ fin.toFinset) := not_not.1 (mt fin.mem_toFinset.2 out)
  refine ⟨E, _, ‹_›, σ₁.symm.toRingHom.comp (σ.toRingHom.comp j), fin.toFinset, P, fun 𝔭 out 𝔓 max lies => ?_,
    fun 𝔭 out => int 𝔭 (good 𝔭 out).1.1, fun 𝔭 out => size 𝔭 (good 𝔭 out).1.1⟩
  obtain ⟨⟨a, u⟩, ⟨-, b⟩, -, b₁⟩ := good 𝔭 out
  refine ⟨u 𝔓 max lies, fun g acts => ?_⟩
  have same : (ρ g⁻¹).val.charpoly.map σ.toRingHom = (ρ₁ g⁻¹).val.charpoly.map σ₁.toRingHom := by
    refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((charpoly_monic _).map _)).trans
      (.trans ?_ ((IsAlgClosed.splits _).eq_prod_roots_of_monic ((charpoly_monic _).map _)).symm)
    rw [b 𝔓 max lies g acts, b₁ 𝔓 max lies g acts]
  rw [← Polynomial.map_map, ← Polynomial.map_map, ← (frob 𝔭 a 𝔓 max lies).2 g acts, same, Polynomial.map_map,
    RingEquiv.symm_toRingHom_comp_toRingHom, Polynomial.map_id]

theorem isIntegral_away (c : CharactersWithLocalConditions.Qb ≃ₐ[F] AlgebraicClosure F) (cont : Continuous ρ) (h : IsArithmetic ρ w) {v V} (away : (ℓ : 𝓞 F) ∉ v.asIdeal)
    (hV : ReciprocityAllWeights.FrobeniusSemisimplicity₂.IsWeilDeligne (ρ.comp c.autCongr.toMonoidHom) v V) {Φ : (WeilDeligneTheory.ptV F v).W} (deg : WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1) {z : ℂ}
    (mem : z ∈ ((V.ρ Φ).charpoly.map σ.toRingHom).roots) : IsIntegral ℤ z := by
  obtain ⟨E, _, _, j, S, P, frob, int, size⟩ := h
  have := (WeilDeligneTheory.ptV F v).max
  have arith : CharactersWithLocalConditions.IsFrob F (WeilDeligneTheory.ptV F v).P Φ.val⁻¹ := (WeilDeligneTheory.weil.ker (WeilDeligneTheory.ptV F v) _ (Φ⁻¹).2).2.1 ((WeilDeligneTheory.deg_inv Φ.2).trans (neg_eq_iff_eq_neg.2 deg))
  obtain ⟨a, ha⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_restrict arith.1
  have acts' := arith.2
  rw [show (WeilDeligneTheory.ptV F v).P.under (𝓞 F) = v.asIdeal from (WeilDeligneTheory.ptV F v).ov, ← ha] at acts'
  obtain ⟨𝔓, max, lies, -, acts⟩ := Variety.exists_prime c.symm (𝔭 := v.asIdeal) this ⟨(WeilDeligneTheory.ptV F v).ov.symm⟩
  have span := (FontaineMazurTheory.weightMonodromyForPureRepresentations F E ℓ j w r ρ S P cont frob int size v 𝔓 _ away max lies (acts a _ acts')).1
  rw [← map_inv] at span
  rw [← ReciprocityAllWeights.LocalGlobalCompatibility.Away.roots_eq_roots ReciprocityAllWeights.LocalGlobalCompatibility.matrixOf_restrict (hV.resolve_right fun e => away e.1).2 (s := a⁻¹) (inv_eq_iff_eq_inv.2 ha)] at mem
  obtain ⟨β, rfl⟩ := σ.surjective z
  exact map_isIntegral_int σ (isIntegral_of_span span ((mem_roots_map σ.toRingHom).1 mem))

end Arith

open Arith

theorem arithmetic : Arithmetic := by
  intro F _ c ℓ _ r w ρ cont ar k
  obtain ⟨σ⟩ := Etale.nonempty_ringEquiv ℓ
  have back : (ρ.comp c.autCongr.toMonoidHom).comp c.autCongr.symm.toMonoidHom = ρ := MonoidHom.ext fun g => congrArg ρ (c.autCongr.apply_symm_apply g)
  have geo : IsGeometric ((ρ.comp c.autCongr.toMonoidHom).comp c.autCongr.symm.toMonoidHom) := back.symm ▸ isGeometric cont ar k
  have pure := pureWeilDeligne F c ℓ σ r _ w geo (isPure c ar)
  obtain ⟨A, alg, sat, exact, -⟩ := (pureMotives.2.2.2.1 F c ℓ σ r _ w geo (isPure c ar)).form
  rw [back] at sat
  have all := st_move F ℓ r (ρ.comp c.autCongr.toMonoidHom) (fun Φ N q => ReciprocityAllWeights.WeightMonodromy₂.IsPure Φ N q w ∧ ∀ α, Φ.charpoly.IsRoot α → IsIntegral ℤ α)
    (fun T Φ N q h => ?_) fun v => ⟨(pure v).1, fun V hV Φ deg => ⟨(pure v).2 V hV Φ deg, fun α root => ?_⟩⟩
  · refine fun x e => ⟨(all x e).1, (all x e).2.1, fun V hV Φ deg => ?_⟩
    obtain ⟨p, int⟩ := (all x e).2.2 V hV Φ deg
    simp only [weightSpace_eq σ.toRingHom int, ← sub_eq_add_neg]
    exact p
  · have a (X : Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) : X * T⁻¹.val = T⁻¹.val * (T.val * X * T⁻¹.val) := by
      rw [mul_assoc, Units.inv_mul_cancel_left]
    refine ⟨h.1.of_retract T.mul_inv (a Φ) (Units.inv_mul_cancel_right ..) (a N) (Units.inv_mul_cancel_right ..), ?_⟩
    rw [Matrix.charpoly_mul_comm, Units.inv_mul_cancel_left]
    exact h.2
  · obtain ⟨ℓ₁, prime, away⟩ := Etale.exists_away v
    have : Fact ℓ₁.Prime := ⟨prime⟩
    obtain ⟨σ₁⟩ := Etale.nonempty_ringEquiv ℓ₁
    obtain ⟨ρ₁, geo₁, ss₁, sat₁⟩ := (isobaricReciprocity.2 F c ℓ₁ σ₁).galois A alg
    obtain ⟨-, -, wt, exact₁⟩ := (isobaricReciprocity.2 F c ℓ₁ σ₁).compatible _ ρ₁ A geo₁ ss₁ sat₁
    obtain ⟨⟨V₁, hV₁⟩, par⟩ := exact₁.finite v
    have mem := (mem_roots_map σ.toRingHom).2 root
    rw [roots_eq (x := WeilDeligneTheory.ptV F v) (((exact.finite v).2 V hV).trans (par V₁ hV₁).symm) Φ] at mem
    have := map_isIntegral_int σ.symm (isIntegral_away c geo₁.continuous (companion ar sat sat₁ geo₁) away hV₁ deg mem)
    exact σ.symm_apply_apply α ▸ this

end MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime
