import Gln.Results.AllFields.BlockLifts.Main
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.WeilDeligneComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.FunctorialLifts.Side
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.FunctorialOperations MainClauses.ArithmeticGeometry.LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI)

variable {k : Fld} [NumberField k] {n m : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {A Y : Isob k}

theorem eventually_satake_normTwist (A : Isob k) (x : ℂ) : ∀ᶠ v in cofinite, satI (A.map (normTwist x)) v = (satI A v).map fun z => (SymplecticTransfer.qv v : ℂ) ^ (-x) * z := by
  filter_upwards [LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob A, LocalLanglandsTheory.Dict.sph_ae compatibilityPrerequisites_holds.inn.glob (A.map (normTwist x))] with v s s'
  rw [satI, satI, Multiset.bind_map, Multiset.map_bind]
  exact Multiset.bind_congr fun π mem => AutomorphicTensorProduct.sat_twAbs compatibilityPrerequisites_holds.inn π.2 _ (s π mem) (s' _ (Multiset.mem_map_of_mem _ mem))

theorem roots_smul (c : ℂ) (M : Matrix (Fin n) (Fin n) ℂ) : (c • M).charpoly.roots = M.charpoly.roots.map (c * ·) :=
  WeilDeligneDictionary.WeilDeligneIrreducibility.roots_of_tr _ _ fun j => by
    rw [smul_pow, trace_smul, AutomorphicRepresentationsGL.tr_pow, Multiset.map_map, smul_eq_mul, ← Multiset.sum_map_mul_left]
    simp only [Function.comp_def, mul_pow]

theorem untwist (A : Isob k) {a b : ℂ} (h : a + b = 0) : (A.map (normTwist a)).map (normTwist b) = A := by
  refine (Multiset.map_map ..).trans ((Multiset.map_congr rfl fun π _ => (LFunctionPoles.twist_twist _ _ π).trans ?_).trans (Multiset.map_id' A))
  rw [h, LFunctionPoles.twist_zero]

theorem lifts : AlgebraicLifts := exactLifts.2.2.2.2.2.1

theorem lift_twist (alg : IsAlgebraic r) (rk : AutomorphicTensorProduct.rank A = n) (y : IsLift r A Y) (x : ℝ) {d : ℤ} (deg : HasDegree r d) : IsLift r (A.map (normTwist x)) (Y.map (normTwist (d * x : ℝ))) := by
  obtain ⟨G, h⟩ := Formal.exists_has rk
  have hy := (Formal.lift_iff h st_alg lifts alg rk Y).1 y
  have ne (v : AutomorphicTensorProduct.Pl k) : (SymplecticTransfer.qv v : ℂ) ^ (-(x : ℂ)) ≠ 0 := fun e => by
    have := ((cpow_eq_zero_iff _ _).1 e).1
    exact Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot (by simpa [SymplecticTransfer.qv] using this)
  let c (v : AutomorphicTensorProduct.Pl k) : GL (Fin n) ℂ := Units.map (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)).toMonoidHom (Units.mk0 _ (ne v))
  have hc (v) : (c v).val = (SymplecticTransfer.qv v : ℂ) ^ (-(x : ℂ)) • 1 := Algebra.algebraMap_eq_smul_one _
  have h' : Formal.Has (A.map (normTwist x)) fun v => c v * G v := (h.and (eventually_satake_normTwist A x)).mono fun v e => by
    rw [Units.val_mul, hc, smul_one_mul, roots_smul, e.1, e.2]
  refine (Formal.lift_iff h' st_alg lifts alg ((rank_twist ..).trans rk) _).2 ((hy.and (eventually_satake_normTwist Y (d * x : ℝ))).mono fun v e => ?_)
  beta_reduce
  rw [map_mul, Units.val_mul, deg _ _ (ne v) (hc v), smul_one_mul, roots_smul, e.1, e.2, ← cpow_int_mul]
  push_cast
  rw [mul_neg]

theorem lift_sum (alg : IsAlgebraic r) (rk : AutomorphicTensorProduct.rank A = n) (y : IsLift r A Y) {ι : Type} [Fintype ι] {d : ι → ℕ} {t : ∀ i, GL (Fin n) ℂ →* GL (Fin (d i)) ℂ} {B : ι → Isob k}
    (b : ∀ i, IsAlgebraic (t i) ∧ IsLift (t i) A (B i)) (e : ∀ g, (r g).val.charpoly = ∏ i, (t i g).val.charpoly) : Y = ∑ i, B i := by
  obtain ⟨G, h⟩ := Formal.exists_has rk
  refine (lifts k n m r A alg rk).2.2.2.1.unique y ((Formal.lift_iff h st_alg lifts alg rk _).2 ?_)
  refine (eventually_all.2 fun i => (Formal.lift_iff h st_alg lifts (b i).1 rk _).1 (b i).2).mono fun v c => ?_
  rw [e, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.2 fun i _ => (charpoly_monic _).ne_zero)]
  refine (Multiset.bind_congr fun i _ => c i).trans ?_
  exact (map_sum (⟨⟨fun B : Isob k => satI B v, rfl⟩, fun _ _ => Multiset.add_bind ..⟩ : _ →+ _) B Finset.univ).symm

variable {s : ℕ} {E : Fin s → Fld} [∀ i, NumberField (E i)] (h : ∀ i, k ≤ E i) {N : Fin s → ℕ} {R : ComplexLGroup k E N →* GL (Fin m) ℂ} {B : ∀ i, Isob (E i)}

omit [NumberField k] [∀ i, NumberField (E i)] in
theorem algebraic_comp {l : ℕ} {r' : GL (Fin m) ℂ →* GL (Fin l) ℂ} (alg : IsAlgebraicLGroupRep R) (alg' : IsAlgebraic r') : IsAlgebraicLGroupRep (r'.comp R) := by
  obtain ⟨⟨M, fd, one⟩, alg⟩ := alg
  refine ⟨⟨M, fd, fun g m => (congrArg r' (one g m)).trans (map_one r')⟩, fun b c => ?_⟩
  let F : (GL (Fin m) ℂ → ℂ) →ₐ[ℂ] ComplexDualGroup k E N → ℂ := AlgHom.pi fun a => Pi.evalAlgHom ℂ _ (R ⟨a, 1⟩)
  let I : (ComplexDualGroup k E N → ℂ) →ₐ[ℂ] ComplexDualGroup k E N → ℂ := AlgHom.pi fun a => Pi.evalAlgHom ℂ _ a⁻¹
  refine (Subalgebra.mem_comap _ F _).1 (Algebra.adjoin_le ?_ (alg' b c))
  rintro φ (⟨p, q, rfl⟩ | ⟨p, q, rfl⟩)
  · exact alg p q
  · refine (Subalgebra.mem_comap _ F _).2 ?_
    rw [show F (fun g => g⁻¹.val p q) = I fun a => (R ⟨a, 1⟩).val p q from funext fun a =>
      congrArg (fun z : GL (Fin m) ℂ => z.val p q) (map_inv (R.comp SemidirectProduct.inl) a).symm]
    refine (Subalgebra.mem_comap _ I _).1 (Algebra.adjoin_le ?_ (alg p q))
    rintro ψ ⟨i, t, u, w, rfl | rfl⟩
    · exact Algebra.subset_adjoin ⟨i, t, u, w, .inr rfl⟩
    · exact Algebra.subset_adjoin ⟨i, t, u, w, .inl rfl⟩

include h
theorem exponent (hol : IsHolomorphic R) (S : BlockLifts.Splitting k B N) (y : IsComplexLift S.f S.x (R.comp S.β) Y) {x : Fin s → ℝ} {z : ℝ} (u : ∀ i, AutomorphicTensorProduct.Unit ((B i).map (normTwist (-x i : ℝ))))
    (cen : ∀ c, (R (central x c)).val = exp (c * z) • 1) : AutomorphicTensorProduct.Unit (Y.map (normTwist (-z : ℝ))) := by
  have rk := (((BlockLifts.result.2.1 k s E h).2 B).1 N).1 ⟨S⟩
  obtain ⟨Y', -, one⟩ := (BlockLifts.result.2.2.1 k s E h B N).2 m R hol rk
  obtain rfl := (one S Y).1 y
  obtain ⟨f, u', rfl⟩ : ∃ f : ∀ i, Isob (E i), (∀ i, AutomorphicTensorProduct.Unit (f i)) ∧ B = fun i => (f i).map (normTwist (x i)) :=
    ⟨_, u, funext fun i => (untwist _ (by push_cast; ring)).symm⟩
  obtain rfl : N = fun i => AutomorphicTensorProduct.rank (f i) := funext fun i => (rk i).symm.trans (rank_twist ..)
  replace y : IsComplexLift f x R Y := (one ⟨s, fun i => i, f, x, (BlockLifts.result.2.1 k s E h).1 f x u', .id _, BlockLifts.block_id⟩ Y).2 rfl
  obtain ⟨-, ⟨r₀, form⟩, -, c⟩ := ((exactLifts.2.2.2.2.2.2.1 k s E f fun i => ⟨h i, u' i⟩).2.2.2 x).2 m R hol
  obtain ⟨Y₀, y₀, -, -, rfl, -⟩ := (c Y y).2 r₀ z form cen
  rw [untwist _ (by push_cast; ring)]
  exact y₀.1

theorem induced {i} (st : IsInducedStandard R i) (S : BlockLifts.Splitting k B N) (y : IsComplexLift S.f S.x (R.comp S.β) Y) : Transfer.IsInduction (h i) (B i) Y := by
  have L := lGroups.2
  have AI := transfers_holds.2.2.2.1
  choose Φ ind one using fun i (X : Isob (E i)) => (AI k _ (h i) X).1
  have rp := L.2.2.2.2.1 k _ _ (fun j => h (S.p j)) fun j => AutomorphicTensorProduct.rank (S.f j)
  choose t ht using fun j => (rp j).1
  have lift (j) := (L.2.2.2.2.2.2.2.2.2.2.2.1.1 k _ _ (fun j => h (S.p j)) S.f S.x _ (t j) j S.isSplitting.1 (ht j) _).2 (ind _ _)
  obtain ⟨l⟩ := (exactLifts.2.2.2.2.2.2.1 k _ _ S.f fun j => ⟨h _, S.isSplitting.1 j⟩).2.2.1
  rw [show Y = Φ i (B i) from ?_]
  · exact ind _ _
  rw [S.isSplitting.sum Φ (fun i => (one i 0 0 .zero).symm) fun i X X' => (one i _ _ ((ind i X).add (ind i X'))).symm]
  refine eq_of_characterAt fun v g hg c => ?_
  rw [← (y l).1 v (⟨g, hg⟩, c), characterAt_sum, Finset.sum_congr rfl fun j _ => ((lift j l).1 v (⟨g, hg⟩, c)).symm]
  generalize normTwistFinite S.x l v (⟨g, hg⟩, c) = a
  rw [MonoidHom.comp_apply, (((L.2.2.2.2.1 k s E h N i).2.2 m R).1 st).2.2.2, finsum_eq_sum_of_fintype, S.isBlockEmbedding.right]
  have e (u : Emb k (E i)) : (if a.right • u = u then ((S.β a).left i u).val.trace else 0) = ∑ j with S.p j = i, if a.right • u = u then (a.left j (u.out : Gal k)).val.trace else 0 := by
    split_ifs
    · rw [← S.isBlockEmbedding.trace_block, QuotientGroup.out_eq']
    · exact Finset.sum_const_zero.symm
  rw [Finset.sum_congr rfl fun u _ => e u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j q => ?_
  obtain rfl := (Finset.mem_filter.1 q).2
  rw [(((rp j).2.2 _ _).1 (ht j)).2.2.2, finsum_eq_sum_of_fintype]
  simp only [QuotientGroup.out_eq']

end SectionsAndComplements.Close.FunctorialLifts.Side
