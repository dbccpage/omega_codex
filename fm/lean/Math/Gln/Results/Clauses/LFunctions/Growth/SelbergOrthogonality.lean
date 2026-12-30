import Gln.Results.Clauses.LFunctions.Growth.SelbergDirichletSeries
import Gln.Results.Clauses.LFunctions.Growth.MertensSum
import Gln.Results.Clauses.LFunctions.Growth.PoleOrder

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Growth
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld)
open AutomorphicTensorProduct (CF Isob dualI)

open Topology Asymptotics

variable {k : Fld} [NumberField k] {A B : Isob k}

theorem countP_eq (A B : Isob k) : ((A ×ˢ B).countP fun p => p.1 = p.2) = (A.map fun π => B.count π).sum := by
  induction A using Multiset.induction_on with
  | empty => rfl
  | cons π A ih =>
    rw [Multiset.cons_product, Multiset.countP_add, ih, Multiset.map_cons, Multiset.sum_cons, Multiset.countP_map, Multiset.count_eq_card_filter_eq]

theorem eventually_sum_satI_dual (u : AutomorphicTensorProduct.Unit B) : ∀ᶠ v in cofinite, (AutomorphicTensorProduct.satI (dualI B) v).sum = conj (AutomorphicTensorProduct.satI B v).sum := by
  filter_upwards [Transfer.Finite.unr_ae B, Transfer.Finite.unr_ae (dualI B)] with v h h'
  rw [← h.2, ← h'.2, (Grand.dual_par B).1, (Loc.unr_dual h.1).2, map_multiset_sum]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun z m => inv_eq_conj ?_)
  obtain ⟨a, m, e⟩ := (LocalCoefficients.wlf.laws _).norm_sat (Nat.cast_pos.2 (one_pos.trans (LocalCoefficients.wlf.weil.phi (ptV k v)).2.2.1)) h.1 m
  rw [e, Pairs.bounded group u v a m, neg_zero, Real.rpow_zero]

theorem _root_.MainClauses.ArithmeticGeometry.MertensSum.unique {c : ℕ → ℂ} {m n : ℕ} (h : MertensSum c m) (h' : MertensSum c n) : m = n := by
  by_contra ne
  have d : (fun x : ℕ => ((n : ℂ) - m) * (Real.log (Real.log x) : ℝ)) =O[atTop] fun _ => (1 : ℝ) := (IsBigO.sub h h').congr_left fun x => by ring
  rw [isBigO_const_mul_left_iff (sub_ne_zero.2 (Nat.cast_injective.ne (Ne.symm ne))), isBigO_one_iff] at d
  refine not_isBoundedUnder_of_tendsto_atTop ?_ d
  simp only [norm_real]
  exact tendsto_norm_atTop_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

theorem hasProd_members (A : Isob k) (c : CF k → ℂ) (s : ℂ) (h : ∀ π ∈ A, HasProd (fun v => (localLFactorInv {π} v s)⁻¹) (c π)) :
    HasProd (fun v => (localLFactorInv A v s)⁻¹) (A.map c).prod := by
  induction A using Multiset.induction_on with
  | empty =>
    simp only [fun v => (Loc.prods (0 : Isob k) v s).1, Multiset.map_zero, Multiset.prod_zero, inv_one]
    exact hasProd_one
  | cons π A ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ← Multiset.singleton_add]
    exact hasProd_add (h π (Multiset.mem_cons_self _ _)) (ih fun π m => h π (Multiset.mem_cons_of_mem m))

variable (one : Module.finrank ℚ k = 1)
include one

theorem orthogonality : Orthogonality k := fun A B a b u u' ha hb => by
  obtain ⟨⟨Y, uY, ten⟩, n⟩ := poles_main.2.2.2.1 k A (dualI B) u (grand_riemann_hypothesis_holds.2.2.2.1 k B u').2.1
  replace n : (poles Y).count 0 = (A ×ˢ B).countP fun p => p.1 = p.2 := by
    rw [n Y uY ten, countP_eq, ofReal_zero, zero_mul, neg_zero]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun π _ => ?_)
    rw [LFunctionPoles.twist_zero]
    exact Multiset.count_map_eq_count' contragredient B (Function.LeftInverse.injective LFunctionPoles.dual_dual) _
  obtain ⟨-, -, f, df, -, ne, hf⟩ := poles_main.2.1 k Y uY
  obtain ⟨c, c0, t⟩ := tendsto_pole df (ne 1 (by norm_num)) (poles Y)
  obtain ⟨e, he⟩ := exists_primes one
  obtain ⟨y, l, h, hy⟩ := expands_rational one uY
  obtain ⟨a', _, h₁, ha'⟩ := expands_rational one u
  obtain ⟨b', _, h₂, hb'⟩ := expands_rational one u'
  rw [← n]
  refine mertens l _ _ c h.support h.bound c0 (t.congr' (eventually_mem_nhdsWithin.mono fun σ hσ => ?_)) _ ?_
  · exact congrArg (_ * ·) (((hf σ hσ).unique (h.series σ hσ).2).trans (h.log σ hσ).2)
  · refine (e.symm.injective.tendsto_cofinite.eventually ((hy.and (ha'.and hb')).and (ten.and (eventually_sum_satI_dual u')))).mono fun p ⟨⟨i, j, j'⟩, w, d⟩ => ?_
    rw [← he, Equiv.apply_symm_apply] at i j j'
    show a p * conj (b p) = l p
    rw [ha.unique h₁.series p.2.ne_zero, hb.unique h₂.series p.2.ne_zero, i.2, j.1, j'.1, w, ← d, AutomorphicTensorProduct.tens, Multiset.sum_bind]
    generalize AutomorphicTensorProduct.satI A _ = S
    generalize AutomorphicTensorProduct.satI (dualI B) _ = S'
    have m (z : ℂ) : (S'.map (z * ·)).sum = z * S'.sum := (Multiset.sum_map_mul_left (f := id)).trans (by rw [Multiset.map_id])
    refine .trans ?_ (congrArg Multiset.sum (Multiset.map_congr rfl fun z _ => (m z).symm))
    exact ((Multiset.sum_map_mul_right (f := id)).trans (by rw [Multiset.map_id])).symm

theorem eq_of_series {a} (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit B) (h : IsSeries (localLFactorInv A) a) (h' : IsSeries (localLFactorInv B) a) : A = B := Multiset.ext.2 fun π => by
  by_cases p : π.f.Unitary
  · obtain ⟨c, _, _, e⟩ := expands (Pairs.unit p)
    simpa only [countP_eq, Multiset.map_singleton, Multiset.sum_singleton] using
      (orthogonality one _ _ _ _ (Pairs.unit p) u e.series h).unique (orthogonality one _ _ _ _ (Pairs.unit p) u' e.series h')
  · rw [Multiset.count_eq_zero.2 fun m => p (u π m), Multiset.count_eq_zero.2 fun m => p (u' π m)]

theorem factorisation : Factorisation k := fun K _ B b u h => by
  obtain ⟨A, uA, z, iff⟩ := exists_induced one u
  have hA := (iff b).2 h
  refine ⟨⟨A, ⟨uA, hA⟩, fun A' h' => eq_of_series one h'.1 uA h'.2 hA⟩, fun A a h all s hs => (h s hs).2.unique (hasProd_members A _ s fun π m => (all π m s hs).2),
    fun K' _ B' b' π a u' h' p ha e => ?_⟩
  obtain ⟨A', uA', z', iff'⟩ := exists_induced one u'
  have eq : A + A' = {π} := eq_of_series one (fun σ m => (Multiset.mem_add.1 m).elim (uA σ) (uA' σ)) (Pairs.unit p) (fun s hs => ⟨(ha s hs).1, by
    rw [e s hs]
    exact hasProd_add (hA s hs).2 ((iff' b').2 h' s hs).2⟩) ha
  have := congrArg Multiset.card eq
  rw [Multiset.card_add, Multiset.card_singleton] at this
  exact (show A.card = 0 ∨ A'.card = 0 by omega).imp (fun c => z (Multiset.card_eq_zero.1 c)) fun c => z' (Multiset.card_eq_zero.1 c)

end MainClauses.ArithmeticGeometry.Growth
