import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Steps
import Gln.Results.Clauses.GaloisRepresentations.Artin.Main
import Gln.Results.Clauses.NumberFields.ReciprocityModels.FiniteGroupUnitary
import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusElements

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Eigen
open CharactersWithLocalConditions (Fld Gal Qb)
open AutomorphicTensorProduct (Isob satI SphI)
open GeneralLinearForms.MainStatements₂ (GaloisGroup GaloisRep HasPolynomial monic)
open LocalLanglandsTheory (GQ IsArtin)

namespace ArtinAux

theorem continuous_of_nhds {G M : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulOneClass M] [TopologicalSpace M] (f : G →* M)
    (h : ∀ᶠ g in nhds (1 : G), f g = 1) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => (continuousAt_const (y := f x)).congr ?_
  rw [← map_mul_left_nhds_one x]
  exact mem_map.2 (mem_of_superset h fun g m => ((map_mul f x g).trans (by rw [show f g = 1 from m, mul_one])).symm)

theorem dual_val {G : Type} [Group G] {n : ℕ} (τ : G →* GL (Fin n) ℂ) (g : G) : (dual τ g).val = (τ g⁻¹).valᵀ := by
  rw [map_inv]
  rfl

theorem exists_finite {F L : Type} [Field F] [Field L] [Algebra F L] (N : IntermediateField F L) [FiniteDimensional F N] :
    ∃ (m : ℕ) (b : Fin m → L), ∀ g : Gal(L/F), (∀ i, g (b i) = b i) → g ∈ N.fixingSubgroup := by
  let b := Module.finBasis F N
  refine ⟨_, fun i => b i, fun g h => (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x m => ?_⟩
  exact LinearMap.congr_fun (b.ext (f₁ := g.toLinearMap.comp N.val.toLinearMap) (f₂ := N.val.toLinearMap) h) ⟨x, m⟩

section
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem exists_level (r : GaloisRep K ℂ n) : ∃ N : IntermediateField K (AlgebraicClosure K), FiniteDimensional K N ∧ ∀ g ∈ N.fixingSubgroup, r g = 1 := by
  obtain ⟨U, hU, small⟩ := LocalLanglandsTheory.WeilAux.no_small n
  have c : Continuous fun g => (r g).val := Units.continuous_val.comp (map_continuous r)
  obtain ⟨N, fd, -, sub⟩ := (krullTopology_mem_nhds_one_iff_of_normal K (AlgebraicClosure K) _).1
    (c.continuousAt.preimage_mem_nhds (t := U) (by rwa [map_one]))
  refine ⟨N, fd, fun g m => Units.ext (small _ fun k => ?_)⟩
  rw [← Units.val_pow_eq_pow_val, ← map_pow]
  exact sub (pow_mem m _)

theorem hasPolynomial (r : GaloisRep K ℂ n) {v : RamanujanSelberg.Pl K} (P : Ideal (𝓞 (AlgebraicClosure K))) [P.IsPrime] (ov : P.LiesOver v.asIdeal)
    (unr : ∀ σ : GaloisGroup K, (∀ x, σ • x - x ∈ P) → r σ = 1) {φ : GaloisGroup K} (frob : ∀ x, φ • x - x ^ v.asIdeal.absNorm ∈ P) :
    HasPolynomial r v (r φ).val.charpoly := by
  intro Q prime lies σ
  obtain ⟨τ, rfl⟩ := LocalLanglandsTheory.WeilAux.exists_smul K _ P Q (ov.over.symm.trans lies.over)
  have move (m : ℕ) (h : ∀ x, σ • x - x ^ m ∈ τ • P) (x) : (τ⁻¹ * σ * τ) • x - x ^ m ∈ P := by
    rw [← Ideal.smul_mem_pointwise_smul_iff (a := τ), smul_sub, smul_pow', ← mul_smul, mul_assoc, mul_inv_cancel_left, mul_smul]
    exact h _
  have e : r σ = r τ * r (τ⁻¹ * σ * τ) * (r τ)⁻¹ := by
    rw [← map_inv, ← map_mul, ← map_mul]
    congr 1
    group
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [e, unr (τ⁻¹ * σ * τ) (by simpa only [pow_one] using move 1 (by simpa only [pow_one] using h)), mul_one, mul_inv_cancel]
  · have one := unr (τ⁻¹ * σ * τ * φ⁻¹) fun x => by
      have := sub_mem (move _ h (φ⁻¹ • x)) (frob (φ⁻¹ • x))
      rwa [sub_sub_sub_cancel_right, smul_inv_smul, ← mul_smul] at this
    rw [map_mul, map_inv, mul_inv_eq_one] at one
    rw [e, one, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

theorem unique {r : GaloisRep K ℂ n} {v : RamanujanSelberg.Pl K} {a b : Multiset ℂ} (h : HasPolynomial r v (monic a)) (h' : HasPolynomial r v (monic b)) : a = b := by
  have := v.isMaximal
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  obtain ⟨P, max, lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 (AlgebraicClosure K)) v.asIdeal
  obtain ⟨σ, frob⟩ := LocalLanglandsTheory.WeilAux.exists_frob K _ v.asIdeal P
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply] at frob
  have := congrArg Polynomial.roots (((h P max.isPrime lies σ).2 frob).symm.trans ((h' P max.isPrime lies σ).2 frob))
  rwa [monic, monic, Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

omit [NumberField K] in
theorem nonempty_equiv (L : Type) [Field L] [Algebra K L] (_ : IsAlgClosure K L) : Nonempty (L ≃ₐ[K] AlgebraicClosure K) := ⟨IsAlgClosure.equiv K _ _⟩
end

variable {k : Fld} [NumberField k] {n : ℕ} (c : Qb ≃ₐ[k] AlgebraicClosure k)

omit [NumberField k] in
theorem exists_equiv : ∃ e : Gal k ≃* GaloisGroup k, ∀ (g : Gal k) (s : GaloisGroup k), (∀ x, c ((g : GQ) x) = s (c x)) ↔ e g = s := by
  let e : Gal k ≃* GaloisGroup k := (IntermediateField.fixingSubgroupEquiv k).trans c.autCongr
  have h (g : Gal k) (x) : c ((g : GQ) x) = e g (c x) := congrArg (fun y => c ((g : GQ) y)) (c.symm_apply_apply x).symm
  refine ⟨e, fun g s => ⟨fun j => AlgEquiv.ext fun y => ?_, fun j => j ▸ h g⟩⟩
  obtain ⟨x, rfl⟩ := c.surjective y
  exact (h g x).symm.trans (j x)

omit [NumberField k] in
theorem exists_rep {R : Gal k →* LocalLanglandsTheory.Mat n} (h : IsArtin R) : ∃ r, IsDualAlong c r R := by
  obtain ⟨e, he⟩ := exists_equiv c
  obtain ⟨-, N, fd, h⟩ := h
  obtain ⟨m, b, hb⟩ := exists_finite N
  refine ⟨⟨dual (R.toHomUnits.comp e.symm.toMonoidHom), continuous_of_nhds _ ?_⟩, 1, fun g s j => ?_⟩
  · have fix (i : Fin m) : ∀ᶠ s : GaloisGroup k in nhds 1, s (c (b i)) = c (b i) := (stabilizer_isOpen_of_isIntegral (K := k) (c (b i))).mem_nhds rfl
    filter_upwards [eventually_all.2 fix] with s j
    obtain ⟨g, rfl⟩ := e.surjective s
    have : R g⁻¹ = 1 := h _ (inv_mem (hb g fun i => c.injective (((he g _).2 rfl _).trans (j i))))
    refine Units.ext ((dual_val _ _).trans ?_)
    show (R (e.symm (e g)⁻¹))ᵀ = 1
    rw [← map_inv e g, e.symm_apply_apply, this, transpose_one]
  · obtain rfl := (he g s).1 j
    refine (mul_one _).trans (.trans ?_ (one_mul _).symm)
    refine .trans ?_ (congrArg transpose (dual_val (R.toHomUnits.comp e.symm.toMonoidHom) (e g)⁻¹)).symm
    show R g = R (e.symm (e g)⁻¹⁻¹)
    rw [inv_inv, e.symm_apply_apply]

omit [NumberField k] in
theorem exists_artin (r : GaloisRep k ℂ n) : ∃ R, IsArtin R ∧ IsDualAlong c r R := by
  obtain ⟨e, he⟩ := exists_equiv c
  obtain ⟨E, fd, h⟩ := exists_level r
  obtain ⟨m, b, hb⟩ := exists_finite E
  let s := dual r.toMonoidHom
  have one (g) (m : g ∈ E.fixingSubgroup) : s g = 1 := Units.ext ((dual_val _ _).trans (by
    rw [show r.toMonoidHom g⁻¹ = 1 from h _ (inv_mem m)]
    exact transpose_one))
  have : Finite (GaloisGroup k ⧸ s.ker) := Subgroup.quotient_finite_of_isOpen _ (Subgroup.isOpen_mono one E.fixingSubgroup_isOpen)
  have : Finite s.range := .of_equiv _ (QuotientGroup.quotientKerEquivRange s).toEquiv
  obtain ⟨a, u⟩ := Model.exists_unitary_conj s.range
  refine ⟨(Units.coeHom _).comp ((MulAut.conj a).toMonoidHom.comp (s.comp e.toMonoidHom)), ⟨fun g => u _ ⟨e g, rfl⟩,
    IntermediateField.adjoin ℚ (Set.range fun i => c.symm (b i)), IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, fun g m => ?_⟩,
    a, fun g t j => ?_⟩
  · show (a * s (e g) * a⁻¹).val = 1
    rw [one _ (hb _ fun i => ?_), mul_one, mul_inv_cancel, Units.val_one]
    have := (he g _).2 rfl (c.symm (b i))
    rw [(IntermediateField.mem_fixingSubgroup_iff _ _).1 m _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩), c.apply_symm_apply] at this
    exact this.symm
  · obtain rfl := (he g t).1 j
    show (a * s (e g) * a⁻¹).val * a.val = _
    rw [← Units.val_mul, inv_mul_cancel_right, Units.val_mul, dual_val]
    rfl

theorem of_corresponds {r : GaloisRep k ℂ n} {R : Gal k →* LocalLanglandsTheory.Mat n} {h : IsArtin R} (d : IsDualAlong c r R) {A : Isob k} (C : Artin.Corresponds h A) (v)
    (sp : SphI A v) : HasPolynomial r v (monic (satI A v)) := by
  obtain ⟨e, he⟩ := exists_equiv c
  obtain ⟨a, d⟩ := d
  obtain ⟨-, D, -, B, U, -⟩ := artin_correspondence_holds
  have key (g : Gal k) : (r (e g)⁻¹).valᵀ = a⁻¹.val * (R g * a.val) := by
    rw [d g _ ((he _ _).2 rfl), Units.inv_mul_cancel_left]
  let f : 𝓞 (AlgebraicClosure k) ≃ₐ[𝓞 k] 𝓞 Qb := RingOfIntegers.mapAlgEquiv c.symm
  have smul (g : Gal k) (x) : f (e g • x) = (g : GQ) • f x := RingOfIntegers.ext (c.symm_apply_eq.2
    ((congrArg (e g) (c.apply_symm_apply x).symm).trans ((he g _).2 rfl _).symm))
  let P : Ideal (𝓞 Qb) := (WeilDeligneTheory.ptV k v).P
  have max : P.IsMaximal := (WeilDeligneTheory.ptV k v).max
  have lies : P.LiesOver v.asIdeal := ⟨(WeilDeligneTheory.ptV k v).ov.symm⟩
  have frob := (D.2 (WeilDeligneTheory.ptV k v)).2.2.2.2.2.2.1
  obtain ⟨mem, -, -, q⟩ := WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV k v)
  replace q : GaloisComparison.qq k P = Ideal.absNorm v.asIdeal := q
  obtain ⟨g, g1, g2⟩ := Artin.res_apply h P ⟨_, mem⟩
  have fr : (Artin.atPlace h v).Fr = R g := (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ mem).trans g2
  have H := hasPolynomial r (v := v) (P.comap f) inferInstance (φ := (e g)⁻¹) (fun σ i => ?_) fun x => ?_
  · rw [((((B k).2 n R h).2 A C).2.2.2.2.2 v).2.2 sp, fr, monic,
      Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (charpoly_monic _) IsAlgClosed.card_roots_eq_natDegree]
    rwa [← charpoly_transpose, key, charpoly_mul_comm, Units.mul_inv_cancel_right] at H
  · obtain ⟨t, rfl⟩ := e.surjective σ
    have m : (t : GQ) ∈ WeilDeligneTheory.LocalInertiaGroup k P := ⟨fun y => by
      obtain ⟨x, rfl⟩ := f.surjective y
      have := Ideal.mem_comap.1 (i x)
      rwa [map_sub, smul] at this, t.2⟩
    have := key t
    rw [((U k n R h A C).2 v).1.1 sp t m, one_mul, Units.inv_mul, map_inv r] at this
    exact inv_eq_one.1 (Units.ext (transpose_eq_one.1 this))
  · refine Ideal.mem_comap.2 ?_
    rw [map_sub, map_pow, ← map_inv e g, smul, ← q, Subgroup.coe_inv, g1]
    exact frob.2 _

end ArtinAux
open ArtinAux

theorem s_artin : St_artin := fun k _ n => by
  refine ⟨nonempty_equiv Qb ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩, fun c => ⟨fun R h => exists_rep c h, fun r =>
    ⟨exists_artin c r, fun R h d => ⟨((artin_correspondence_holds.2.2.2.1 k).2 n R h).1, fun A u => ⟨?_, of_corresponds c d⟩⟩⟩⟩⟩
  obtain ⟨-, -, -, B, U, -⟩ := artin_correspondence_holds
  have ae (A) (C : Artin.Corresponds h A) : ∀ᶠ v in cofinite, HasPolynomial r v (monic (satI A v)) := (U k n R h A C).1.mono (of_corresponds c d C)
  refine ⟨fun p => ?_, ae A⟩
  obtain ⟨Y, C, -⟩ := ((B k).2 n R h).1
  rwa [LocalLanglandsTheory.compatibilityPrerequisites_holds.inn.smo k A Y u C.unitary ((p.and (ae Y C)).mono fun v j => unique j.1 j.2)]

end MainClauses.ArithmeticGeometry.Eigen
