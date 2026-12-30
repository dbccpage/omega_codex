import Gln.Results.AllFields.LawsOfLifts.TwistSatake
import Gln.Results.Clauses.GaloisRepresentations.LGroup.Representations
import Gln.Functoriality.SmallRank.LFunctions.Asai.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace SectionsAndComplements.Close.LawsOfLifts
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
open Rest.Ex (RestrictionOfScalarsLGroup)
open Rest.TensorInduction₂ (IsTensorInduction)
namespace Tw

variable {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {n m : ℕ}

open scoped WithZeroTopology in
theorem value_restrict_eq_prod (η : Hecke K) : ∀ᶠ v in cofinite, value (BaseChangeAndInduction.CharacterGammaInduction.rs h η) v = ∏ w ∈ BaseChangeAndInduction.ov h v, value η w := by
  let _ := (incl h).toAlgebra
  filter_upwards [CMBaseChange.unr_ae (K := k) (L := K), (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 (Chars.unr_ae compatibilityPrerequisites_holds.inn.glob η)] with v e u
  refine BaseChangeAndInduction.CharacterGammaInduction.restriction_local_component h η v _ _ fun w o => ?_
  obtain ⟨z, u⟩ := u w (AutomorphicTensorProduct.Tv_incl_eq_ov h v ▸ o)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨(WeilDeligneTheory.F.mem_placesOverHom.1 o).symm⟩
  have ex := WeilDeligneTheory.F.isContinuousExtension_placesOverHom ⟨w, o⟩
  have val (x) : Valued.v (WeilDeligneTheory.F.exT ⟨w, o⟩ x) = Valued.v x := WeilDeligneTheory.F.dense_ext ((WeilDeligneTheory.F.cont_val _).comp ex.1) (WeilDeligneTheory.F.cont_val _) (fun a => by
    rw [Function.comp, ex.2 a, WeilDeligneTheory.F.val_alg, WeilDeligneTheory.F.val_alg]
    refine (IsDedekindDomain.HeightOneSpectrum.valuation_liesOver K v w a).symm.trans ?_
    rw [e w (show w ∈ BaseChangeAndInduction.ov h v from AutomorphicTensorProduct.Tv_incl_eq_ov h v ▸ o), pow_one]) x
  refine (DFunLike.congr_fun u _).trans (.trans (Units.ext ?_) (DFunLike.congr_fun u _).symm)
  rw [BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply]
  exact congrArg _ ((congrArg (-WithZero.log ·) (val _)).trans ((LocalCoefficients.Loc.od_uniformizer (ptV k v)).trans (LocalCoefficients.Loc.od_uniformizer (ptV K w)).symm))

theorem leadingCoeff_eulerPolynomial {s : Multiset ℂ} (ne : ∀ a ∈ s, a ≠ 0) : (AutomorphicTensorProduct.eulerPolynomial₂ s).leadingCoeff = (s.map (· * -1)).prod := by
  rw [AutomorphicTensorProduct.eulerPolynomial₂, Polynomial.leadingCoeff_multiset_prod, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a o => ?_)
  rw [Function.comp, sub_eq_neg_add, ← neg_mul, ← Polynomial.C_neg, ← Polynomial.C_1, Polynomial.leadingCoeff_linear (neg_ne_zero.2 (ne a o)), mul_neg_one]

section
omit [NumberField k]
variable {r : RestrictionOfScalarsLGroup k K n →* GL (Fin m) ℂ} {ε : ℤˣ} (as : IsAsai r 0 ε)
include as

omit [NumberField K] in
theorem asai_dual (a) : (r (entrywise k _ (fun _ => inverseTranspose ℂ n) a)).valᵀ = (r a⁻¹).val := by
  obtain ⟨e, as⟩ := as
  refine Matrix.ext (e.surjective.forall₂.2 fun p q => (as _ q p).trans (.trans ?_ (as _ p q).symm))
  refine congrArg₂ (· * ·) (if_congr (Gal K).inv_mem_iff.symm rfl rfl) ((finprod_comp_equiv (MulAction.toPerm a.right⁻¹⁻¹)).symm.trans (finprod_congr fun t => ?_))
  exact congrArg (fun u => (a.left 0 (a.right⁻¹⁻¹ • t))⁻¹.val (p u) (q (a.right⁻¹⁻¹ • t))) (smul_inv_smul a.right⁻¹ t)

theorem asai_scalar (z : Fin 1 → Emb k K → ℂˣ) : (r ⟨fun i t => scalarUnit n (z i t), 1⟩).val = (∏ t, (z 0 t : ℂ)) • 1 := by
  obtain ⟨e, as⟩ := as
  refine LGroupRepresentations.eq_scalar e fun p q => (as _ p q).trans ((congrArg (· * _) (ite_eq_left (Gal K).one_mem)).trans ?_)
  simp only [one_mul, inv_one_smul, finprod_eq_prod_of_fintype, scalar_val, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, one_apply, Fintype.prod_boole, ← funext_iff]
  split_ifs
  exacts [mul_one _, mul_zero _]
end

variable (AA : AlmostAll) (In : LawsOfLifts.Induction)
include AA In

theorem det_induced {ι : RestrictionOfScalarsLGroup k K 1 →* GL (Fin m) ℂ} (st : IsInducedStandard ι 0) (η : Hecke K) : ∀ᶠ v in cofinite, ∀ b, IsSatake (fun _ => h) (fun _ => isobaricOfHecke η) v b →
    ((-1 : ℂ) • (ι b).val).det = ∏ w ∈ BaseChangeAndInduction.ov h v, (value η w * -1 : ℂ) := by
  obtain ⟨⟨X, x, -⟩, w⟩ := transfers_holds.2.2.2.1 k K h (isobaricOfHecke η)
  have rk (_ : Fin 1) : AutomorphicTensorProduct.rank (isobaricOfHecke η) = 1 := CliffordTheory.rank_one _
  filter_upwards [(w X).1.1 x, Transfer.Finite.ne_ae X, (BaseChangeAndInduction.eventually_iff_forall_placesOver (h := h)).1 (eventually_satake_heckeCharacter η), (((((AA k 1 _ fun _ => h).2 _ _ rk).2 m ι
    (((representations k 1 _ (fun _ => h) _ 0).2.2 m ι).1 st).2.1).2 X).1 ((In k 1 _ (fun _ => h) _ _ m ι 0 X rk st).1.2 x)).2] with v e ne o y b sb
  rw [det_eq_prod_roots_charpoly, roots_smul, y b sb, ← leadingCoeff_eulerPolynomial ne, e.trans (finprod_cond_eq_prod_of_cond_iff _ fun _ => BaseChangeAndInduction.mem_placesOver₆.symm), Polynomial.leadingCoeff_prod]
  refine Finset.prod_congr rfl fun w u => ?_
  rw [Polynomial.leadingCoeff_expand (BaseChangeAndInduction.fd_pos h w), o w u, leadingCoeff_eulerPolynomial fun a u => Multiset.mem_singleton.1 u ▸ Units.ne_zero _, Multiset.map_singleton, Multiset.prod_singleton]

theorem prod_entries (η : Hecke K) : ∀ᶠ v in cofinite, ∀ b : RestrictionOfScalarsLGroup k K 1, IsSatake (fun _ => h) (fun _ => isobaricOfHecke η) v b → ∏ t, (b.left 0 t).val.det = value (BaseChangeAndInduction.CharacterGammaInduction.rs h η) v := by
  obtain ⟨ι, e, st⟩ := (representations k 1 (fun _ => K) (fun _ => h) (fun _ => 1) 0).1
  have one (w) : value (.one K) w = 1 := DFunLike.congr_fun (Hecke.loc_eq _ w) _
  filter_upwards [value_restrict_eq_prod h η, det_induced h AA In ⟨e, st⟩ η, det_induced h AA In ⟨e, st⟩ (.one K), (BaseChangeAndInduction.ev_ov' (h := h)).1 (eventually_satake_heckeCharacter (.one K))] with v rs x y o b sb
  replace x := x b sb
  replace y := y _ (constant _ sb 1 fun _ w u => by rw [o w u, one, Pi.one_apply, Units.val_one, one_pow])
  have split : b = ⟨b.left, 1⟩ * ⟨fun _ _ => scalarUnit 1 1, b.right⟩ := SemidirectProduct.ext (funext₂ fun i t => ((congrArg (_ * ·) (map_one (scalarUnit 1))).trans (mul_one _)).symm) (one_mul _).symm
  have dg : (ι ⟨b.left, 1⟩).val.submatrix e e = diagonal fun p => (b.left 0 p.1).val.det := Matrix.ext fun p q => (st _ p.1 q.1 p.2 q.2).trans (by
    simp only [one_smul, diagonal_apply, Prod.ext_iff, Subsingleton.elim p.2 0, Subsingleton.elim q.2 0, and_true, det_fin_one, eq_comm])
  rw [congrArg ι split, map_mul, Units.val_mul, ← Matrix.mul_smul, det_mul, ← det_submatrix_equiv_self e, dg, det_diagonal, Fintype.prod_prod_type, Finset.prod_mul_distrib] at x
  simp only [one, Units.val_one, one_mul, Pi.one_apply] at y
  simp only [Fin.prod_univ_one, y] at x
  rw [rs, Units.coe_prod]
  exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => neg_ne_zero.2 one_ne_zero) x

end Tw
open Tw

theorem tensorLifts (AA : AlmostAll) (In : LawsOfLifts.Induction) (B : BlockLifts.Result) (T : Rest.TensorInduction₂.Result) : TensorLifts := by
  have first : ForFamilies fun k _ _ E _ _ => ∀ A n m (r : ComplexLGroup k E n →* GL (Fin m) ℂ) i ε Y, (∀ i, AutomorphicTensorProduct.rank (A i) = n i) → IsAsai r i ε →
      (IsLiftAlongRepresentation r A Y ↔ IsTensorInduction k ε (A i) Y) := fun k _ s E _ h A n m r i ε Y rk as => by
    have key (S : BlockLifts.Splitting k A n) := T.2.2.2.2.1 k s E h n i ε m r as _ _ S.f S.x S.β A (fun j => ⟨h _, S.isSplitting.1 j⟩)
      ⟨fun a => (S.isBlockEmbedding.choose_spec a).1, (((B.1 k s E h n).2 _ _ _).2 _ S.isBlockEmbedding).2⟩
      (fun l i t => let p := ((B.2.2.1 k s E h A n).1 S l).1; ⟨fun v g => p.fin v g i t, fun w z => p.real w z i t, fun w z => p.complex w z i t⟩) Y
    obtain ⟨S⟩ := (((B.2.1 k s E h).2 A).1 n).2 rk
    exact ⟨fun y => (key S).1 (y.2 S), fun y => ⟨rk, fun S => (key S).2 y⟩⟩
  refine ⟨first, fun k K _ _ h ε A Y y => ?_⟩
  obtain ⟨n, m, r, as, rk⟩ : ∃ (n m : ℕ) (r : RestrictionOfScalarsLGroup k K n →* GL (Fin m) ℂ), IsAsai r 0 ε ∧ AutomorphicTensorProduct.rank A = n := by
    obtain ⟨s, n, m, f, x, e, -, r, -, rfl, -, as, -⟩ := y
    exact ⟨n, m, r, as, by simpa only [rank_sum, rank_twist, Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr e⟩
  have alg := (((representations k 1 _ (fun _ => h) _ 0).2.2 m r).2 ε as).2.1
  have aa := (AA k 1 (fun _ => K) fun _ => h).2
  have iff (A) (rk : AutomorphicTensorProduct.rank A = n) (Y) := first k 1 _ (fun _ => h) (fun _ => A) _ m r 0 ε Y (fun _ => rk) as
  have up (A) (rk : AutomorphicTensorProduct.rank A = n) (Y a) := (iff A rk Y).1 ((((aa (fun _ => A) _ fun _ => rk).2 m r alg).2 Y).2 a)
  obtain ⟨ex, lift⟩ := aa (fun _ => A) _ fun _ => rk
  replace lift := (((lift m r alg).2 Y).1 ((iff A rk Y).2 y)).2
  refine ⟨up (dualI A) ((congrArg Multiset.sum (Multiset.map_map ..)).trans rk) _ ?_, fun η => up _ ((rank_tw ..).trans rk) _ ?_⟩
  · filter_upwards [ex, lift, (BaseChangeAndInduction.ev_ov' (h := h)).1 (BaseChangeAndInduction.ae_dual compatibilityPrerequisites_holds.inn.glob A), BaseChangeAndInduction.ae_dual compatibilityPrerequisites_holds.inn.glob Y] with v ⟨_, ⟨a, sa⟩, _⟩ l d d'
    refine ⟨entrywise k _ (fun _ => inverseTranspose ℂ n) a, ⟨sa.1, sa.2.1, fun i t w o => ?_⟩, ?_⟩
    · rw [← map_pow]
      exact (congrArg Polynomial.roots (charpoly_transpose _)).trans ((DualFunctionalEquation.roots_inv (Units.inv_mul _)).trans ((congrArg (Multiset.map _) (sa.2.2 i t w o)).trans (d w (placeBelow_eq_of_prime_eq_smul h o)).symm))
    · rw [← charpoly_transpose, asai_dual as, map_inv, DualFunctionalEquation.roots_inv (r a).inv_mul, l a sa, d']
  · filter_upwards [ex, lift, (aa (fun _ => isobaricOfHecke η) (fun _ => 1) fun _ => CliffordTheory.rank_one _).1, scale (n := fun _ => n) (fun _ : Fin 1 => h) (fun _ => A) fun _ => η,
      prod_entries h AA In η, BaseChangeAndInduction.ae_tw compatibilityPrerequisites_holds.inn.glob Y (BaseChangeAndInduction.CharacterGammaInduction.rs h η)] with v ⟨_, ⟨a, sa⟩, _⟩ l o sc pr tw
    obtain ⟨b, right, sb⟩ := o.2.2 a.right sa.1 sa.2.1
    refine ⟨_, sc a b (fun i t => scalarUnit n (GeneralLinearGroup.det (b.left i t))) sa sb right fun _ _ => scalar_val .., ?_⟩
    rw [map_mul, Units.val_mul, asai_scalar as, smul_one_mul, roots_smul, l a sa, tw, ← pr b sb]
    rfl

end SectionsAndComplements.Close.LawsOfLifts
