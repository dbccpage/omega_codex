import Gln.GaussianModel.MaassForms.TwoLegs.Reciprocity.Sign.FiniteFactors
import Gln.GaussianModel.RankTwo.Automorphic.Covers.LocalFactors.Rigidity
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ExplicitFormula.Continuation.Bound
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.OverRationals.RankinSelbergPoles
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.RegularFormLFunctions
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.WeilGroupCharacters.StandardLFunction

noncomputable section

namespace SteinbergRankThree.Full.Input

open Complex Filter Topology ComplexConjugate AutomorphicGLn.Statement AutomorphicGLn.Converse.Automorphy AutomorphicGLn.Converse.Rational GaussianFoundations.Zeros.LFun
open GaussianFoundations.Statement (factorAt)

variable {d f : ℕ} {α : ℕ → Multiset ℂ} {μ : Multiset ℂ} {Λ Λ' : ℂ → ℂ} {a : ℝ → ℂ} {C : ℝ} {s : ℂ}

def HasTerms (α : ℕ → Multiset ℂ) (a : ℝ → ℂ) : Prop :=
  ∀ᶠ p : ℕ in atTop, p.Prime → (∀ z ∈ α p, ‖z‖ = 1) ∧ ∀ j : ℕ, 0 < j → a (j * Real.log p) = powerSum (α p) j

theorem strip_eq_zero {p : ℕ} {S : Finset ℕ} (hp : p.Prime) (mem : p ∈ S) (m : (p : ℂ) ^ s ∈ α p) : strip α f μ S s = 0 :=
  mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_filter.2 ⟨mem, hp⟩) <|
    inv_factor.trans (Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, m, by simp [cpow_neg, hp.ne_zero]⟩))) _

theorem exists_factor (h : IsStandard d α f μ Λ) (t : HasTerms α a) (b : ∀ ξ, ‖a ξ‖ ≤ C) {p : ℕ} (hp : p.Prime) :
    ∃ U : ℂ → ℂ, AnalyticOnNhd ℂ U {s | 0 < s.re} ∧ (∀ s, 1 ≤ s.re → U s ≠ 0) ∧ (∀ s, (p : ℂ) ^ s ∈ α p → U s = 0) ∧
      ∀ s, 2 < s.re → U s * Λ s = exp (LSeries (logCoeff a) s) := by
  obtain ⟨N, t, lt⟩ := ((eventually_forall_ge_atTop.2 t).and (eventually_gt_atTop p)).exists
  refine ⟨fun s => (∏ q ∈ N.primesBelow, factorAt a q s) * strip α f μ (.range N) s, DifferentiableOn.analyticOnNhd (.fun_mul
    (.fun_finsetProd fun q m => (differentiableOn_loc (b := fun j => a (j * Real.log q)) (Nat.prime_of_mem_primesBelow m) fun _ _ => b _).cexp)
      (h.differentiable_strip _).differentiableOn) (isOpen_re 0), fun s l => ?_, fun s m => ?_, fun s l => ?_⟩
  · simp +contextual [factorAt, strip, Finset.prod_eq_zero_iff, h.factor_ne_zero _ l, recip_ne_zero h.pos h.bound_μ l]
  · exact mul_eq_zero_of_right _ (strip_eq_zero hp (Finset.mem_range.2 lt) m)
  have prod := (Equiv.subtypeEquivRight (p := fun q : ℕ => q.Prime ∧ N ≤ q) (by simp)).hasProd_iff.2 (h.hasProd_strip (.range N) l)
  rw [mul_assoc, prod.unique ((hasProd_factorAt b (s := s) (by linarith) N).congr_fun fun ⟨q, hq, le⟩ => ?_),
    mul_div_cancel₀ _ (by simp [Finset.prod_ne_zero_iff, factorAt])]
  obtain ⟨u, e⟩ := t q le hq
  obtain ⟨v, eq⟩ : ∃ v : List ℂ, α q = v := ⟨_, (Multiset.coe_toList _).symm⟩
  rw [Maass.Legs.ReciprocityClassField.Sign.factorAt_sum (fun i : Fin v.length => v[i.1]) (fun i => u _ (by simp [eq])) hq (by linarith) fun j pos => by
    simp [e j pos, powerSum, eq, Fin.sum_univ_fun_getElem v (· ^ j)], Fin.prod_univ_fun_getElem v (1 - · * (q : ℂ) ^ (-s)), ← inv_eq_iff_eq_inv]
  simp [inv_factor, eq]

def Divides (α : ℕ → Multiset ℂ) (Λ : ℂ → ℂ) : Prop := ∀ p : ℕ, p.Prime → ∃ V L : ℂ → ℂ, DifferentiableOn ℂ V {s | 0 < s.re} ∧
  DifferentiableOn ℂ L {s | 0 < s.re} ∧ (∀ s, 2 < s.re → V s * Λ s = L s) ∧ ∀ s, 0 < s.re → (L s = 0 → s.re = 1 / 2) ∧ ((p : ℂ) ^ s ∈ α p → V s = 0)

theorem Divides.riemann (k : Divides α Λ) (h : IsStandard d α f μ Λ) :
    (∀ s, 0 < meromorphicOrderAt Λ s → s.re = 1 / 2) ∧ ∀ p : ℕ, p.Prime → ∀ z ∈ α p, ‖z‖ < √p → ‖z‖ ≤ 1 := by
  have key {p : ℕ} (hp : p.Prime) (s) (pos : 0 < s.re) (half : s.re ≠ 1 / 2) : meromorphicOrderAt Λ s ≤ 0 ∧ (s.re ≠ 1 → (p : ℂ) ^ s ∉ α p) := by
    obtain ⟨V, L, v, l, e, zeros⟩ := k p hp
    rw [← analyticOnNhd_iff_differentiableOn (isOpen_re 0)] at v l
    have o := meromorphicOrderAt_congr <| eventuallyEq_of_right (v.meromorphicOn.mul h.meromorphic.meromorphicOn) l.meromorphicOn
      (convex_halfSpace_re_gt 0).isPreconnected (by simp) e pos
    replace v := v s pos
    rw [meromorphicOrderAt_mul v.meromorphicAt (h.meromorphic s), (l s pos).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 (mt (zeros s pos).1 half)] at o
    refine ⟨(le_add_of_nonneg_left v.meromorphicOrderAt_nonneg).trans o.le, fun one => mt (zeros s pos).2 ?_⟩
    exact v.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.1 <| v.meromorphicOrderAt_nonneg.antisymm' <|
      (le_add_of_nonneg_right (not_lt.1 fun l => (h.poles s l).elim pos.ne' one)).trans o.le
  refine ⟨fun s l => ?_, fun p hp z m lt => not_lt.1 fun gt => ?_⟩
  · have zeros {s : ℂ} (l : 0 < meromorphicOrderAt Λ s) : s.re ≤ 1 / 2 := not_lt.1 fun gt => (key Nat.prime_two s (by linarith) gt.ne').1.not_gt l
    have := zeros (l.trans_eq (order_reflect h.meromorphic h.equation.choose_spec s).symm)
    simp only [sub_re, one_re, conj_re] at this
    linarith [zeros l]
  have l := Real.log_pos (Nat.one_lt_cast.2 hp.one_lt)
  have : (log z / Real.log p).re < 1 / 2 := by
    rw [div_ofReal_re, log_re, div_lt_iff₀ l]; linarith [Real.log_lt_log (one_pos.trans gt) lt, Real.log_sqrt p.cast_nonneg]
  refine (key hp _ (by rw [div_ofReal_re, log_re]; exact div_pos (Real.log_pos gt) l) this.ne).2 (by linarith) ?_
  rwa [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero), ← natCast_log, mul_div_cancel₀ _ (ofReal_ne_zero.2 l.ne'), exp_log (norm_pos_iff.1 (one_pos.trans gt))]

theorem divides (h : IsStandard d α f μ Λ) (t : HasTerms α a) (b : ∀ ξ, ‖a ξ‖ ≤ C) {r P} (c : Automorphic.Completed a r P Λ') : Divides α Λ := fun p hp => by
  obtain ⟨U, an, -, zero, e⟩ := exists_factor h t b hp
  refine ⟨_, _, fun z l => ((((Automorphic.Local.poles_mem P).1 z).fun_mul ((hasDerivAt_archimedean_k0 c.measurable b l).differentiableAt.fun_add
    (differentiableAt_fun_id.const_mul (r : ℂ))).cexp).fun_mul (an z l).differentiableAt).differentiableWithinAt, c.entire.differentiableOn,
      fun z l => ?_, fun s _ => ⟨c.riemann s, fun m => mul_eq_zero_of_right _ (zero s m)⟩⟩
  simp only [c.eq z (by linarith), GaussianFoundations.Motives.Conductors.logLocalFactorProduct, exp_add, ← e z l]; ring

theorem riemann_of_product {Q : RationalCuspForms} (P : Q.RationalCuspFormHypotheses) {π : Q.Form} {S : Finset ℕ} {L : ℂ → ℂ} {poles : Multiset ℝ}
    (unit : ∀ p : ℕ, p.Prime → p ∉ S → ∀ z ∈ Q.α π p, ‖z‖ ≤ 1) (d : DifferentiableOn ℂ L {s | 0 < s.re})
    (prod : ∀ s : ℂ, 2 < s.re →
      HasProd (fun p : {p : ℕ // p.Prime ∧ p ∉ S} => Cover.Statement.factor (Q.α π) p s) (L s / (poles.map fun τ : ℝ => s - (1 + τ * I)).prod))
    (zeros : ∀ s : ℂ, 0 < s.re → L s = 0 → s.re = 1 / 2) :
    (∀ s, 0 < meromorphicOrderAt (Q.Λ π) s → s.re = 1 / 2) ∧ ∀ p : ℕ, p.Prime → ∀ z ∈ Q.α π p, ‖z‖ ≤ 1 := by
  have h := isStandard P {π}
  unfold RationalCuspForms.params at h
  simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.singleton_bind] at h
  refine (Divides.riemann (fun p hp => ⟨_, L, ((differentiable_prod (fun z => differentiable_fun_id.sub_const z) (poles.map fun τ : ℝ => 1 + τ * I)).fun_mul
    (h.differentiable_strip S)).differentiableOn, d, fun s l => ?_, fun s l => ⟨zeros s l, fun m => ?_⟩⟩) h).imp_right
      fun k p hp z m => k p hp z m ((P.bound π).1 p hp z m)
  · rw [mul_assoc, (h.hasProd_strip S l).unique (prod s l), Multiset.map_map]
    exact mul_div_cancel₀ _ (by simpa [sub_eq_zero] using fun τ _ e => by norm_num [e] at l)
  have mem : p ∈ S := by_contra fun n => (unit p hp n _ m).not_gt (norm_natCast_cpow_of_pos hp.pos s ▸ Real.one_lt_rpow (mod_cast hp.one_lt) l)
  exact mul_eq_zero_of_right _ (strip_eq_zero hp mem m)

theorem exists_order {F g : ℂ → ℂ} {z : ℂ} (h : MeromorphicAt F z) (c : ∀ s, z.re < s.re → ContinuousAt g s)
    (e : ∀ s, z.re < s.re → F =ᶠ[𝓝[≠] s] fun s => exp (g s)) :
    ∃ n : ℤ, meromorphicOrderAt F z = n ∧ Tendsto (fun x : ℝ => (g (z + (x - 1 : ℝ))).re / Real.log (1 / (x - 1))) (𝓝[>] 1) (𝓝 (-n)) := by
  have T : Tendsto (fun x : ℝ => z + (x - 1 : ℝ)) (𝓝[>] 1) (𝓝[≠] z) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x (l : 1 < x) => by
      simpa [sub_eq_zero] using l.ne'⟩
  replace e : ∀ᶠ x : ℝ in 𝓝[>] 1, F (z + (x - 1 : ℝ)) = exp (g (z + (x - 1 : ℝ))) := by
    filter_upwards [T.eventually h.eventually_analyticAt, self_mem_nhdsWithin] with x an (l : 1 < x)
    exact tendsto_nhds_unique_of_eventuallyEq an.continuousAt.continuousWithinAt (c _ (by simpa)).cexp.continuousWithinAt (e _ (by simpa))
  obtain ⟨n, o⟩ := WithTop.ne_top_iff_exists.1 fun o => ((T.eventually (meromorphicOrderAt_eq_top_iff.1 o)).and e).exists.elim fun _ h =>
    exp_ne_zero _ (h.2.symm.trans h.1)
  obtain ⟨u, an, ne, eq⟩ := (meromorphicOrderAt_eq_int_iff h).1 o.symm
  have U := an.continuousAt.continuousWithinAt.tendsto.comp T
  refine ⟨n, o.symm, zero_sub (n : ℝ) ▸ (((U.norm.log (by simpa)).div_atTop tendsto_log_pole).sub_const _).congr' ?_⟩
  filter_upwards [e, T.eventually eq, U.eventually_ne ne, tendsto_log_pole.eventually_ne_atTop 0] with x e eq ne large
  have := congr(Real.log ‖$(e.symm.trans eq)‖)
  rw [norm_exp, Real.log_exp, add_sub_cancel_left, norm_smul, norm_zpow, norm_real, Real.log_mul (zpow_ne_zero _ fun z => by simp_all) (by simpa using ne),
    Real.log_zpow, Real.norm_eq_abs, Real.log_abs] at this
  rw [this, div_sub' large]
  congr 1; simp; ring

open Classical in
theorem order_edge {Q : RationalCuspForms} (P : Q.RationalCuspFormHypotheses) {π π' : Q.Form} {τ : ℝ} (u : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ z ∈ Q.α π p, ‖z‖ = 1)
    (w : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j : ℕ, powerSum (Q.α π' p) j = exp (τ * Real.log p * I) ^ j) :
    meromorphicOrderAt (Q.Λ π) (1 + τ * I) = (if π = π' then -1 else 0 : ℤ) := by
  obtain ⟨N, u⟩ := eventually_atTop.1 u
  have le p (l : N ≤ p) (hp : p.Prime) j : ‖powerSum (Q.α π p) j‖ ≤ Q.rank π := by
    simpa [P.card_α π p hp] using norm_powerSum_le (fun z m => (u p l hp z m).le) j
  obtain ⟨a, b, t⟩ := AutomorphicGLn.Input.exists_interpolation (t := fun p j => if N ≤ p then powerSum (Q.α π p) j else 0) (d := Q.rank π) fun p hp j => by
    split_ifs with l; exacts [le p l hp j, by simp]
  obtain ⟨U, an, ne, -, e⟩ := exists_factor (isStandard P {π}) ((eventually_ge_atTop N).mono fun p l hp => by
    simpa [RationalCuspForms.params, l] using And.intro (u p l hp) (t p hp)) b Nat.prime_two
  have D : AnalyticOnNhd ℂ (LSeries (logCoeff a)) {s | 1 < s.re} := fun s l => LSeries_analyticOnNhd _ s (abscissa_lt b l)
  have mer := an.meromorphicOn.mul (P.meromorphic π).meromorphicOn
  obtain ⟨n, o, lim⟩ := exists_order (mer (1 + τ * I) (by simp)) (fun s l => (D s (by simpa using l)).continuousAt) fun s l =>
    eventuallyEq_of_right (U := {s | 1 < s.re}) (mer.mono_set fun s (l : 1 < s.re) => one_pos.trans l) D.cexp.meromorphicOn (convex_halfSpace_re_gt 1).isPreconnected (by simp)
      (by simpa using e) (by simpa using l)
  replace an := an (1 + τ * I) (by simp)
  rw [meromorphicOrderAt_mul an.meromorphicAt (P.meromorphic π _), an.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.2 (ne _ (by simp)), zero_add] at o
  have small {z : ℂ} (l : ‖z‖ ≤ Q.rank π) (x : ℝ) (j : ℕ) : |(z * conj (exp (τ * x * I) ^ j)).re| ≤ Q.rank π :=
    (abs_re_le_norm _).trans (by simpa [norm_exp])
  have S := (slope_pairing P π π').congr (b := fun p j => (a (j * Real.log p) * conj (exp (τ * Real.log p * I) ^ j)).re)
    (isLocal_of_le fun p hp => ⟨Q.rank π, 1, zero_le_one, mod_cast hp.one_lt, fun j => (small (b _) _ j).trans (by simp)⟩) <|
      ((eventually_ge_atTop N).and w).mono fun p ⟨l, w⟩ hp => ⟨by rw [pairing, w hp, t p hp 1 one_pos, ite_eq_left l], fun j =>
        (abs_sub _ _).trans (add_le_add (small (b _) _ j) ((small (le p l hp j) (Real.log p) j).trans_eq' (by rw [pairing, w hp])))⟩
  suffices -(n : ℝ) = if π = π' then 1 else 0 from o.trans (congrArg _ (Int.cast_injective (α := ℝ) (by split_ifs at this ⊢ <;> push_cast <;> linarith)))
  refine tendsto_nhds_unique_of_eventuallyEq lim S.tendsto (eventually_nhdsWithin_of_forall fun x (l : 1 < x) => congrArg (· / _) ?_)
  rw [(S.summable x l).tsum_prod, ← (hasSum_re (hasSum_loc b (by simpa))).tsum_eq]
  refine tsum_congr fun p => (re_tsum ((AutomorphicGLn.Input.Continuation.summable_powers p.2 one_pos _).of_norm_bounded
    (AutomorphicGLn.Input.Continuation.norm_term_le (b := fun j => a (j * Real.log p)) p.2 (fun _ _ => b _) (by simpa using l.le)))).trans (tsum_congr fun j => ?_)
  rw [← re_mul_ofReal, weight, Real.rpow_def_of_pos (Nat.cast_pos.2 p.2.pos), cpow_def_of_ne_zero (Nat.cast_ne_zero.2 p.2.ne_zero), ← natCast_log]
  generalize Real.log (p : ℕ) = y
  congr 1
  simp only [← exp_nat_mul, ← exp_conj, mul_inv, ← Real.exp_neg, ofReal_mul, ofReal_exp, mul_mul_mul_comm _ (exp _), ← exp_add]
  congr 2 <;> simp <;> ring

end SteinbergRankThree.Full.Input
