import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.GaloisStatement
import Gln.Results.Clauses.LFunctions.GrandRiemannHypothesis.Assembly
import Gln.Results.Clauses.PadicHodgeTheory.HodgeNumbers.SatakeFromPointCounts
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.AlmostEverywhereMatching
import Gln.Results.Clauses.LFunctions.Poles.NormCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.Dict
open WeilDeligneTheory LocalLanglandsTheory SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob satI)
open GeneralLinearForms.MainStatements₂ (CuspidalRep Isobaric Shifted IsLAlgebraic₂)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial qs)

variable {k : Fld} [NumberField k]

theorem hecke_ae (A : Isob k) : ∀ᶠ v in cofinite, ∀ π ∈ A, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.f.loc v) α :=
  (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob A).mono fun _ s π m => ReciprocityAllWeights.LocalGlobalCompatibility.exists_heckeM (s π m)

open IsobaricReciprocityDirectSums in
theorem isobaric_unique {A B : Isob k} (h : satI A =ᶠ[cofinite] satI B) : A = B := by
  have : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  have rk : AutomorphicTensorProduct.rank A = AutomorphicTensorProduct.rank B := by
    obtain ⟨v, ⟨e, a⟩, b⟩ := ((h.and (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob A)).and (LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob B)).exists
    rw [← LocalLanglandsTheory.Dict.card_satake_eq_rank₄ compatibilityPrerequisites_holds.inn.glob a, ← LocalLanglandsTheory.Dict.card_satake_eq_rank₄ compatibilityPrerequisites_holds.inn.glob b, e]
  obtain ⟨m, π, rfl⟩ := exists_fam A
  obtain ⟨m', π', rfl⟩ := exists_fam B
  rw [AutomorphicTensorProduct.rank, AutomorphicTensorProduct.rank, sum_fam, sum_fam] at rk
  obtain ⟨e, he⟩ := RankinSelbergTheory.Main.isobaric_strong_multiplicity_one k m m' (fun i => (π i).rk) (fun i => (π' i).rk) (fun i => (π i).f) (fun i => (π' i).f)
    (fun i => (π i).2) (fun i => (π' i).2) rk (by
      filter_upwards [h, hecke_ae (IsobaricReciprocityDirectSums.fam π), hecke_ae (IsobaricReciprocityDirectSums.fam π')] with v this u u'
      choose α a using forall_fam.1 u
      choose β b using forall_fam.1 u'
      rw [AutomorphicTensorProduct.satI, AutomorphicTensorProduct.satI, bind_fam, bind_fam] at this
      refine ⟨α, β, a, b, ?_⟩
      rw [← Finset.sum_congr rfl fun i _ => sat_eq (a i), ← Finset.sum_congr rfl fun i _ => sat_eq (b i)]
      exact this)
  obtain rfl : π = π' ∘ e := funext fun i => (he i).elim fun h iso => cuspForm_ext_of_iso h iso
  rw [IsobaricReciprocityDirectSums.fam, IsobaricReciprocityDirectSums.fam, ← Multiset.map_map, Multiset.map_univ_val_equiv]

theorem roots_single (π : CuspidalRep k) (v) : Isobaric.roots {π} v = π.roots v := Multiset.singleton_bind ..

theorem cpow_neg_eq (v : RamanujanSelberg.Pl k) (x : ℝ) : (SymplecticTransfer.qv v : ℂ) ^ (-(x : ℂ)) = (RamanujanSelberg.q v ^ (-x) : ℝ) := by
  rw [← ofReal_neg]
  exact (ofReal_cpow (SymplecticTransfer.residueCard_pos₃ v).le _).symm

theorem sat_normTwist {π : CuspidalRep k} {ρ : CF k} (h : Same {π} {ρ}) (x : ℝ) :
    ∀ᶠ v in cofinite, AutomorphicTensorProduct.sat ((normTwist x ρ).f.loc v) = (π.roots v).map fun z : ℂ => z * (RamanujanSelberg.q v ^ (-x) : ℝ) := by
  filter_upwards [h.2, LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {ρ}, LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob {normTwist x ρ}] with v e s s'
  refine (AutomorphicTensorProduct.sat_twAbs compatibilityPrerequisites_holds.inn ρ.2 _ (s ρ (Multiset.mem_singleton_self _)) (s' _ (Multiset.mem_singleton_self _))).trans ?_
  rw [roots_single, AutomorphicTensorProduct.satI, Multiset.singleton_bind] at e
  rw [← e, cpow_neg_eq]
  exact Multiset.map_congr rfl fun _ _ => mul_comm _ _

theorem localLFactorInv_add (A B : Isob k) (v s) : localLFactorInv (A + B) v s = localLFactorInv A v s * localLFactorInv B v s := by
  have r : finiteParameter (ptV k v) (A + B) = finiteParameter (ptV k v) A + finiteParameter (ptV k v) B := Multiset.add_bind ..
  rw [localLFactorInv, r, ParameterLFactorInv, Multiset.map_add, Multiset.prod_add]
  rfl

theorem eul_shift (β : Multiset ℂ) (v : RamanujanSelberg.Pl k) (s : ℂ) (x : ℝ) :
    eulerFactorPolynomial β (qs v (s + x)) = eulerFactorPolynomial (β.map fun z : ℂ => z * (RamanujanSelberg.q v ^ (-x) : ℝ)) (qs v s) := by
  have e : qs v (s + x) = (RamanujanSelberg.q v ^ (-x) : ℝ) * qs v s := by
    rw [← cpow_neg_eq]
    show (SymplecticTransfer.qv v : ℂ) ^ (-(s + x)) = _ * (SymplecticTransfer.qv v : ℂ) ^ (-s)
    rw [neg_add, cpow_add _ _ (ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne'), mul_comm]
  rw [e, eulerFactorPolynomial, eulerFactorPolynomial, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun z _ => by simp only [Function.comp_apply]; ring)

theorem s_shifts (E : ∀ (F : Type) [Field F] [NumberField F], GeneralLinearForms.MainStatements₂.OverField F) (D : MainClauses.ArithmeticGeometry.AutomorphicFormDictionary) (k : Fld) [NumberField k] : Shifts k := by
  have O := D.2 k
  have : Infinite (RamanujanSelberg.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  have ex (π : CuspidalRep k) : ∃ ρ : CF k, Same {π} {ρ} := by
    obtain ⟨A, h, -⟩ := O.bijection.1 {π}
    obtain ⟨ρ, rfl⟩ := Multiset.card_eq_one.1 (Multiset.card_eq_card_of_rel ((O.members _ _).1 h)).symm
    exact ⟨ρ, h⟩
  choose f hf using ex
  have one {π : CuspidalRep k} {ρ : CF k} (h : Same {π} {ρ}) : ρ = f π := Multiset.singleton_inj.1 ((O.bijection.1 {π}).unique h (hf π))
  let T (y : CuspidalRep k × ℝ) : CF k := normTwist y.2 (f y.1)
  have same (P : Shifted k) : SameSatakeAsShifted P (P.map T) := by
    filter_upwards [Hodge.eventually_members P fun y : CuspidalRep k × ℝ => sat_normTwist (hf y.1) y.2] with v hv
    rw [AutomorphicTensorProduct.satI, Multiset.bind_map]
    exact Multiset.bind_congr hv
  have iff (P : Shifted k) (A : Isob k) : SameSatakeAsShifted P A ↔ P.map T = A :=
    ⟨fun h => isobaric_unique (EventuallyEq.trans (same P) (EventuallyEq.symm h)), fun h => h ▸ same P⟩
  have inj : Function.Injective T := by
    rintro ⟨π, x⟩ ⟨π', x'⟩ (h : normTwist x (f π) = normTwist x' (f π'))
    obtain rfl : x = x' := by
      obtain ⟨v, ⟨a, b⟩, c, d⟩ := (((sat_normTwist (hf π) x).and (sat_normTwist (hf π') x')).and
        ((Hodge.eventually_roots (E k) {π}).and (Hodge.eventually_roots (E k) {π'}))).exists
      rw [roots_single] at c d
      have e := a.symm.trans ((congrArg (fun ρ : CF k => AutomorphicTensorProduct.sat (ρ.f.loc v)) h).trans b)
      obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (c.1.symm ▸ (by simpa [Isobaric.rank] using π.pos) : 0 < (π.roots v).card)
      obtain ⟨z', hz', e'⟩ := Multiset.mem_map.1 (e ▸ Multiset.mem_map_of_mem _ hz)
      have q1 : 1 < RamanujanSelberg.q v := SymplecticTransfer.one_lt_residueCard₇ v
      have q0 := (one_pos.trans q1).le
      have n := congrArg norm e'
      rw [norm_mul, norm_mul, c.2 z hz, d.2 z' hz', one_mul, one_mul, norm_real, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg q0 _),
        Real.norm_of_nonneg (Real.rpow_nonneg q0 _)] at n
      exact (neg_injective ((Real.strictMono_rpow_of_base_gt_one q1).injective n)).symm
    have e : f π = f π' := ((LFunctionPoles.twist_eq_iff x _ (f π)).1 rfl).symm.trans ((LFunctionPoles.twist_eq_iff _ _ _).1 h)
    obtain rfl : π = π' := Multiset.singleton_inj.1 ((O.bijection.2 _ (hf π).1).unique (hf π) (e ▸ hf π'))
    rfl
  have surj : Function.Surjective T := fun ρ => by
    obtain ⟨ρ₀, x, u, e⟩ := ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary ρ.2 ρ.f
    have e' : ρ = normTwist x (AutomorphicTensorProduct.cf ρ₀ ρ.2) := congrArg (AutomorphicTensorProduct.cf · ρ.2) e
    obtain ⟨P, h, -⟩ := O.bijection.2 {AutomorphicTensorProduct.cf ρ₀ ρ.2} (Pairs.unit u)
    obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 (Multiset.card_eq_card_of_rel ((O.members _ _).1 h))
    exact ⟨(π, x), (e'.trans (congrArg _ (one h))).symm⟩
  refine ⟨fun P => ⟨_, same P, fun A h => ((iff P A).1 h).symm⟩, fun A => ?_, fun P A => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨P, rfl⟩ := Multiset.map_surjective_of_surjective surj A
    exact ⟨P, same P, fun Q h => Multiset.map_injective inj ((iff Q _).1 h)⟩
  · rw [iff, ← Multiset.rel_eq, Multiset.rel_map_left]
    exact ⟨fun h => h.mono fun y _ ρ _ e => ⟨_, hf y.1, e.symm⟩, fun h => h.mono fun y _ ρ _ ⟨ρ₀, a, e⟩ => (e.trans (congrArg _ (one a))).symm⟩
  · obtain rfl := (iff P A).1 h
    clear h
    refine ⟨fun v s => ?_, Iff.symm (Multiset.forall_mem_map_iff.trans (forall₂_congr fun y _ => forall_congr' fun τ => ?_))⟩
    · induction P using Multiset.induction_on with
      | empty => rfl
      | cons y P ih =>
        have a := ((Grand.shift_twist {f y.1} y.2).factors s).1 v
        rw [Multiset.map_singleton, ((O.isobaric _ _ (hf y.1)).factor v _).1, roots_single, eul_shift] at a
        rw [Multiset.map_cons, ← Multiset.singleton_add, localLFactorInv_add, ih, Shifted.roots, Shifted.roots, Multiset.cons_bind]
        refine (congrArg (· * _) a).trans ?_
        rw [eulerFactorPolynomial, eulerFactorPolynomial, eulerFactorPolynomial, Multiset.map_add, Multiset.prod_add]
    · have a := (O.isobaric _ _ (hf y.1)).exponents τ
      rw [isobaricInfinityType₂, Isobaric.exponents, Multiset.singleton_bind, Multiset.singleton_bind] at a
      have b : (T y).f.inf τ = _ := ReciprocityAllWeights.GaloisAwayFromEll.inf_twAbs (f y.1).2 (y.2 : ℂ) τ
      rw [b, ← a]
      exact Multiset.forall_mem_map_iff

end MainClauses.ArithmeticGeometry.Dict
