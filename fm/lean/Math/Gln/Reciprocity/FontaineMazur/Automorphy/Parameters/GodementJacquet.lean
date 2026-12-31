import Gln.Reciprocity.FontaineMazur.Automorphy.Parameters.Forms
import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Global
import Gln.Reciprocity.FontaineMazur.Automorphy.FunctionalEquations.Gamma
import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.CompletedLFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.ArchimedeanMixedSignature

open NumberField Filter Complex FontaineMazurTheory.Local.Parameters SymmetricPowerDeduction.Loc
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.Parameters

open Completion.Equations (trivialForm IsSlow)
open HasseWeil (invGamma)

private theorem eq_of_right {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (h : ∀ᶠ s in Order.right, f s = g s) (s : ℂ) :
    f s = g s :=
  let ⟨_, near⟩ := (Order.eventually_near h).exists
  congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.analyticAt z) (fun z _ => hg.analyticAt z) near) s

private theorem differentiable_reflect {f : ℂ → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun s => conj (f (conj s)) := fun s => by
  have := (h (conj s)).conj_conj
  rwa [conj_conj] at this

private theorem eventually_ne {f : ℂ → ℂ} (h : Differentiable ℂ f) (ne : f ≠ 0) : ∀ᶠ s in codiscrete ℂ, f s ≠ 0 :=
  (Function.ne_iff.1 ne).elim fun _ => TotallyRealFunctoriality.Ba.nz h

section

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {n m : ℕ} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {π' : AutomorphicRepresentationsGL.Cusp E (Fin m)} {a b : ℂ → ℂ}

theorem exists_finitePart (hn : 0 < n) (hm : 0 < m) (u : π.Unitary) (u' : π'.Unitary) {P Pd ε} (data : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (gam : RankinSelbergTheory.Gam π π' a b) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ (∀ᶠ s in Order.right, HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) (L s)) ∧
      ∀ᶠ s in codiscrete ℂ, L s = a s / b s * (∏ᶠ v, ε v s) * conj (L (1 - conj s)) := by
  obtain ⟨F, R, dF, dR, R0, l⟩ : ∃ F R : ℂ → ℂ, Differentiable ℂ F ∧ Differentiable ℂ R ∧ (∀ s : ℂ, 1 < s.re → R s ≠ 0) ∧ RankinSelbergTheory.HasEulerProductFarRight P R F := by
    have ent := RankinSelbergTheory.Main.ent E n m π π' P Pd ε hn hm u u' data
    by_cases! pole : ∃ t, RankinSelbergTheory.Du π π' t
    · obtain ⟨t, ht⟩ := pole
      obtain ⟨F, dF, -, -, l⟩ := ent.2 t ht
      exact ⟨F, _, dF, by fun_prop, fun s hs e => hs.ne' (by simpa [sub_eq_zero] using congrArg re e), l⟩
    · obtain ⟨F, dF, -, l⟩ := ent.1 pole
      exact ⟨F, 1, dF, differentiable_const 1, fun _ _ => one_ne_zero, l⟩
  obtain ⟨-, db, -, b0, gam⟩ := gam
  obtain ⟨f, g, Q, df, dg, dQ, Q0, lf, lg, fe⟩ := gam _ _ _ data
  have first := eq_of_right (df.fun_mul dR) (dQ.fun_mul dF) <| by
    filter_upwards [Order.eventually_right.2 l, Order.eventually_right.2 lf] with s ⟨x, hx, e⟩ ⟨y, hy, e'⟩
    rw [e, e', hx.unique hy]; ring
  have second := eq_of_right (dg.fun_mul (differentiable_reflect dR))
    ((dQ.fun_comp (differentiable_id.const_sub 1)).fun_mul (differentiable_reflect dF)) <| by
    obtain ⟨x₀, l⟩ := l
    filter_upwards [Order.eventually_gt x₀, Order.eventually_right.2 lg] with s hs ⟨y, hy, e'⟩
    obtain ⟨x, hx, e⟩ := l (conj s) hs
    obtain rfl : y = conj x := hy.unique <| (hx.map (starRingEnd ℂ) continuous_conj).congr_fun fun v => by
      rw [Function.comp_apply, map_inv₀, ← Polynomial.eval_map_apply, HasseWeil.conj_cpow_ofReal (SymplecticTransfer.residueCard_pos₃ v), map_neg, conj_conj,
        Completion.Equations.dual_eq_conj hn hm u u' (data v)]
    simp only [e, e', map_mul, id]; ring
  refine ⟨fun s => F s / R s, fun z => (dF.analyticAt z).meromorphicAt.div (dR.analyticAt z).meromorphicAt, ?_, ?_⟩
  · filter_upwards [Order.eventually_right.2 l, Order.eventually_gt 1] with s ⟨x, hx, e⟩ hs
    rwa [e, mul_div_cancel_left₀ _ (R0 s hs)]
  filter_upwards [eventually_ne db b0, eventually_ne dQ Q0, TotallyRealFunctoriality.Ba.nz dR (R0 2 (by simp)),
    TotallyRealFunctoriality.Ba.nz (HasseWeil.differentiable_mirror dR) (s₀ := -1) ((map_ne_zero _).2 (R0 _ (by simp)))] with s hb hQ hR hR'
  have second := second (1 - s)
  simp only [map_sub, map_one, id, sub_sub_cancel] at second
  rw [HasseWeil.mirror] at hR'
  rw [map_div₀]; field_simp
  refine mul_left_cancel₀ hQ ?_
  linear_combination (R s * conj (R (1 - conj s))) * fe s - (b s * conj (R (1 - conj s))) * first s + (a s * (∏ᶠ v, ε v s) * R s) * second

theorem exists_factors (local_ : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (hn : 0 < n) : ∃ P Pd ε, RankinSelbergTheory.AreFiniteLocalFactors π (trivialForm E) P Pd ε ∧ ∀ v (s : ℂ),
    (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = ParameterLFactorInv (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV E v) π) s ∧ ε v s = parameterEpsilon (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV E v) π) s := by
  choose Pd c _ data using fun v => Completion.Equations.exists_factor v π (trivialForm E) hn one_pos
  refine ⟨_, _, _, data, fun v s => ?_⟩
  have h := ((LocalCoefficients.recs local_).1 (WeilDeligneTheory.ptV E v)).pair n 1 (π.loc v) ((trivialForm E).loc v) _ _ _ _ hn one_pos (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v)
    (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good (trivialForm E) v) (LocalCoefficients.wlf.psi.std _).2 (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen RankinSelbergTheory.Main.sha π v hn)
    (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_gen RankinSelbergTheory.Main.sha (trivialForm E) v one_pos) (data v) s
  have one : tenP (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV E v) π) (AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV E v) (trivialForm E)) = AutomorphicRepresentationsGL.Cusp.par (WeilDeligneTheory.ptV E v) π :=
    (congrArg _ (TotallyRealFunctoriality.CentralCharacterParameters.one_par' local_ (WeilDeligneTheory.ptV E v))).trans ((LocalCoefficients.wlf.laws _).tensorParameter_one _)
  exact ⟨h.1.trans (congrArg (ParameterLFactorInv · s) one), h.2.2.trans (congrArg (parameterEpsilon · s) one)⟩

theorem exists_gam_eq [IsTotallyReal E] {w : AutomorphicRepresentationsGL.RP E} (only : ∀ w', w' = w) (hn : 0 < n) (u : π.Unitary) (gam : RankinSelbergTheory.Gam π (trivialForm E) a b) :
    ∃ c, ∀ᶠ s in codiscrete ℂ, a s / b s = c * TotallyRealFunctoriality.Rx.gW (π.parR w) false s := by
  have : IsEmpty (AutomorphicRepresentationsGL.CP E) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal _)⟩
  have : Subsingleton (AutomorphicRepresentationsGL.RP E) := subsingleton_of_forall_eq w only
  obtain ⟨d, ind, blocks⟩ := TotallyRealFunctoriality.Rx.ind_blk π
  obtain ⟨M, par, characters⟩ := blocks w
  obtain ⟨c, -, eq⟩ := RankinSelbergTheory.Main.gj0 E n π _ _ _ _ _ _ _ _ _ a b hn u BaseChangeAndInduction.Ar.one_unitary ind UnitaryConverseTheorem.SolubleBaseChangeInduction.MixedSignatureInduction.ind_one gam
  simp only [Finset.prod_of_isEmpty, Fintype.prod_subsingleton _ w, mul_one, Pi.zero_apply, add_zero, Bool.toNat_false] at eq
  obtain ⟨c', -, same⟩ := TotallyRealFunctoriality.Rx.one_M M false
  have ent := (IsSlow.prod fun i => (IsSlow.iR (d.e w i) (-d.u w i)).one_sub).ent
  have unit : ∏ i, I ^ (d.e w i % 2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ I_ne_zero
  refine ⟨c / (∏ i, I ^ (d.e w i % 2)) * c', ?_⟩
  filter_upwards [same, eventually_ne ent.1 ent.2, eventually_ne gam.2.1 gam.2.2.2.1] with s same ne hb
  have G : TotallyRealFunctoriality.Rx.G (TotallyRealFunctoriality.Rx.chM d w) false.toNat s = ∏ i, BaseChangeAndInduction.gR (d.e w i) (d.u w i) s := congrArg _ (Multiset.map_map ..)
  simp only [← sub_eq_add_neg] at ne
  rw [mul_assoc, ← par, ← same, ← characters, G]
  simp only [BaseChangeAndInduction.gR, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  field_simp
  linear_combination eq s

end

theorem gammaFactor_eq_invGamma_div_conj {P : Parameter chosen} {m : Multiset (SymmetricPowerDeduction.RI × ℝ)} (h : P.real = m.map realBlock) (tempered : ∀ a ∈ m, a.2 = 0) (s : ℂ) :
    TotallyRealFunctoriality.Rx.gW m false s = invGamma P.gamma s / conj (invGamma P.gamma (1 - conj s)) := by
  rw [HasseWeil.conj_invGamma, map_sub, map_one, conj_conj, Parameter.gamma, h, Multiset.bind_map]
  conv_lhs => rw [← Multiset.map_id' m, ← Multiset.bind_singleton, TotallyRealFunctoriality.Rx.gW_bind_eq_prod]
  simp only [invGamma, Multiset.map_bind, Multiset.prod_bind, ← Multiset.prod_map_div]
  refine congrArg _ (Multiset.map_congr rfl ?_)
  rintro ⟨⟨e, t⟩ | ⟨k, t⟩, x⟩ mem <;> obtain rfl : x = 0 := tempered _ mem
  · rw [TotallyRealFunctoriality.Rx.gW_singleton_inl_eq_GammaReal_div]
    cases e <;> simp [realBlock, RealType.gamma] <;> ring_nf
  · simp only [TotallyRealFunctoriality.Rx.weilGammaFactor_inr, TotallyRealFunctoriality.Rx.ComplexGammaRatio, ← Gammaℝ_mul_Gammaℝ_add_one]
    simp [realBlock, RealType.gamma, map_ofNat, div_eq_mul_inv]; ring_nf

theorem hasEquation_of_eps [Correspondence] {P : Parameter chosen} {π : AutomorphicRepresentationsGL.UC rationals} (tempered : TotallyRealAndCMFunctoriality.Tempered π) (h : Writes P (TotallyRealAndCMFunctoriality.cuspidalLocalParameters π))
    {N : ℕ} (pos : 0 < N) {c : ℂ} (eps : ∀ s : ℂ, ∏ᶠ v, parameterEpsilon ((TotallyRealAndCMFunctoriality.cuspidalLocalParameters π).fin v) s = c * (N : ℂ) ^ (-s)) : P.HasEquation N := by
  obtain ⟨hn, u⟩ := π.2
  have u' : (trivialForm rationals).Unitary := BaseChangeAndInduction.Ar.one_unitary
  obtain ⟨a, b, gam⟩ := RankinSelbergTheory.Main.fe rationals _ 1 π.1.2 _ hn one_pos u u'
  replace gam := gam _ _ u u' (BaseChangeAndInduction.SupportCharacterSeparation.same_self _) (BaseChangeAndInduction.SupportCharacterSeparation.same_self _)
  obtain ⟨Q, Qd, ε, data, factors⟩ := exists_factors Correspondence.supercuspidal π.1.2 hn
  obtain ⟨L, mero, product, fe⟩ := exists_finitePart hn one_pos u u' data gam
  obtain ⟨c', arch⟩ := exists_gam_eq eq_realPlace hn u gam
  have entire := HasseWeil.differentiable_invGamma P.gamma
  have N0 : (N : ℂ) ≠ 0 := mod_cast pos.ne'
  refine ⟨pos, fun s => L s / invGamma P.gamma s, c * c' * (N : ℂ) ^ (-(1 / 2) : ℂ), fun z => (mero z).div (entire.analyticAt z).meromorphicAt,
    Order.eventually_right.1 (product.mono fun s hs => ?_), ?_⟩
  · rw [Parameter.Factors.completed_eq, ← HasseWeil.gammaFactor, HasseWeil.gammaFactor_eq, inv_mul_eq_div]
    refine congrArg (· / _) (((Equiv.ofBijective _ placeAt_bijective).hasProd_iff.2 hs).congr_fun fun p => ?_).tprod_eq.symm
    exact congrArg (·⁻¹) ((h.factor_eq p s).trans (factors _ s).1.symm)
  obtain ⟨s₀, ne⟩ := (Parameter.Factors.eventually_gamma_ne P).exists
  rw [← HasseWeil.gammaFactor, HasseWeil.gammaFactor_eq, Ne, inv_eq_zero] at ne
  filter_upwards [fe, arch, TotallyRealFunctoriality.Ba.nz entire ne] with s fe arch ne
  rw [fe, arch, gammaFactor_eq_invGamma_div_conj (m := π.1.2.parR realPlace) h.real (tempered.2.1 _), (finprod_congr fun v => (factors v s).2).trans (eps s), map_div₀,
    mul_assoc (c * c'), ← cpow_add _ _ N0, show -(1 / 2) + (1 / 2 - s) = -s by ring]
  field_simp

end FontaineMazurTheory.Automorphy.Parameters
