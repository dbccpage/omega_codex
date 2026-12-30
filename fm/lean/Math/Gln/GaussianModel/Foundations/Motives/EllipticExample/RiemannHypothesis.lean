import Gln.GaussianModel.Foundations.Statement.EllipticGaloisExtensions
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Angles
import Gln.GaussianModel.Foundations.Motives.EllipticExample.Main
import Gln.GaussianModel.Foundations.Motives.EllipticExample.LocalFactors
import Gln.GaussianModel.Foundations.Motives.EllipticExample.EulerProducts

noncomputable section
namespace GaussianFoundations.Motives.Series
open Polynomial Filter Topology NumberField
open Statement (GaloisPower EllipticPower EllipticZeros)

def AllObey : Prop := ∀ {ℓ r : ℕ} [Fact ℓ.Prime] (S : System ℓ r), S.ObeysRiemann

theorem restore {ℓ r : ℕ} [Fact ℓ.Prime] {S : System ℓ r} (h : S.ObeysRiemann) (P : Nat.Primes → ℤ[X])
    (same : ∀ᶠ p in cofinite, P p = (S.χ p.1).reverse) (nz : ∀ (p : Nat.Primes) (s : ℂ), S.β < s.re → aeval ((p : ℂ) ^ (-s)) (P p) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∃ f : ℂ → ℂ, MeromorphicOn f {s | S.β < s.re} ∧
      (∀ s : ℂ, S.β + 1 < s.re → HasProd (fun p : Nat.Primes => (aeval ((p : ℂ) ^ (-s)) (P p))⁻¹ ^ m) (f s)) ∧
      ∀ s : ℂ, S.β < s.re → s.re ≠ S.β + 1 / 2 → s ≠ S.β + 1 → AnalyticAt ℂ f s ∧ f s ≠ 0 := by
  classical
  obtain ⟨m, pos, f, mer, prod, line⟩ := h
  have p0 (p : Nat.Primes) : ((p : ℕ) : ℂ) ≠ 0 := mod_cast p.2.ne_zero
  have x0 (p : Nat.Primes) (s : ℂ) : (p : ℂ) ^ (-s) ≠ 0 := by simp [p.2.ne_zero]
  let Q (p : Nat.Primes) : ℤ[X] := if S.Good p then (S.χ p).reverse else 1
  have factor (p : Nat.Primes) (g : S.Good p) (s : ℂ) :
      aeval ((p : ℂ) ^ (-s)) (Q p) = ((S.angles p).map fun z => 1 - z * (p : ℂ) ^ (-(s - S.β))).prod := by
    let _ := invertibleOfNonzero (inv_ne_zero (x0 p s))
    have e := eval₂_reverse_mul_pow (algebraMap ℤ ℂ) ((p : ℂ) ^ (-s))⁻¹ (S.χ p)
    rw [invOf_eq_inv, inv_inv, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (x0 p s)), ← aeval_def, ← eval_map,
      (IsAlgClosed.splits _).eval_eq_prod_roots_of_monic (g.monic.map _), ← IsAlgClosed.card_aroots_eq_natDegree (B := ℂ),
      ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul] at e
    rw [show Q p = _ from ite_eq_left g, e, System.angles, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
    have b : (p : ℂ) ^ (S.β : ℂ) ≠ 0 := by simp [p.2.ne_zero]
    have := x0 p s
    rw [Function.comp, neg_sub, sub_eq_add_neg _ s, Complex.cpow_add _ _ (p0 p), Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]
    field_simp
  have qz (p : Nat.Primes) (s : ℂ) (l : S.β < s.re) : aeval ((p : ℂ) ^ (-s)) (Q p) ≠ 0 := by
    by_cases g : S.Good p; swap; · simp [Q, g]
    rw [factor p g]
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨z, a, e⟩ := Multiset.mem_map.1 h
    refine (isUnit_one_sub_of_norm_lt_one ?_).ne_zero e
    rw [norm_mul, g.norm_angle a, one_mul, Complex.norm_natCast_cpow_of_pos p.2.pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg (mod_cast p.2.one_lt) (by simpa)
  have fin : {p | ¬Q p = P p}.Finite := eventually_cofinite.1 ((same.and S.eventually_good).mono fun p h => (ite_eq_left h.2).trans h.1.symm)
  have an (p : Nat.Primes) (q : ℤ[X]) (s) : AnalyticAt ℂ (fun s : ℂ => aeval ((p : ℂ) ^ (-s)) q) s :=
    ((differentiable_neg.const_cpow (.inl (p0 p))).analyticAt s).aeval_polynomial q
  let u (s : ℂ) (p : Nat.Primes) := (aeval ((p : ℂ) ^ (-s)) (Q p) / aeval ((p : ℂ) ^ (-s)) (P p)) ^ m
  have au (s : ℂ) (l : S.β < s.re) : AnalyticAt ℂ (fun s => ∏ p ∈ fin.toFinset, u s p) s :=
    Finset.analyticAt_fun_prod _ fun p _ => ((an p _ s).div (an p _ s) (nz p s l)).pow m
  have sh (s) : AnalyticAt ℂ (fun s : ℂ => s - S.β) s := by fun_prop
  refine ⟨m, pos, fun s => f (s - S.β) * ∏ p ∈ fin.toFinset, u s p, fun s (l : S.β < s.re) => ?_, fun s l => ?_, fun s l a b => ?_⟩
  · exact ((mer (s - S.β) (by simpa)).comp_analyticAt (g := fun s : ℂ => s - S.β) (sh s)).mul (au s l).meromorphicAt
  · have l' : S.β < s.re := by linarith
    have a : HasProd (fun p : Nat.Primes => (aeval ((p : ℂ) ^ (-s)) (Q p))⁻¹ ^ m) (f (s - S.β)) := by
      have i : Function.Injective (β := Nat.Primes) fun p : {p // S.Good p} => ⟨p.1, p.2.prime⟩ := fun _ _ e => Subtype.ext (congrArg Subtype.val e :)
      refine (i.hasProd_iff fun p n => ?_).1 ((prod (s - S.β) (by simp; linarith)).congr_fun fun p => congrArg (·⁻¹ ^ m) (factor ⟨p.1, p.2.prime⟩ p.2 s))
      have : ¬S.Good p := fun g => n ⟨⟨_, g⟩, rfl⟩
      simp [Q, this]
    have b : HasProd (u s) (∏ p ∈ fin.toFinset, u s p) := hasProd_prod_of_ne_finset_one fun p n => by
      have : Q p = P p := by simpa using n
      simp only [u, this, div_self (nz p s l'), one_pow]
    refine (a.mul b).congr_fun fun p => ?_
    simp only [u]; rw [← mul_pow, div_eq_mul_inv, inv_mul_cancel_left₀ (qz p s l')]
  · obtain ⟨x, y⟩ := line (s - S.β) (by simpa) (fun e => a (by simp at e; linarith)) fun e => b (by linear_combination e)
    exact ⟨(x.comp (f := fun s : ℂ => s - S.β) (sh s)).mul (au s l),
      mul_ne_zero y (Finset.prod_ne_zero_iff.2 fun p _ => pow_ne_zero _ (div_ne_zero (qz p s l) (nz p s l)))⟩

theorem agree {f g : ℂ → ℂ} {a b : ℝ} (l : a ≤ b) (hf : MeromorphicOn f {s | a < s.re}) (hg : MeromorphicOn g {s | a < s.re})
    (e : ∀ s : ℂ, b < s.re → f s = g s) {s : ℂ} (h : a < s.re) (x : ContinuousAt f s) (y : ContinuousAt g s) : f s = g s := by
  have o : {s : ℂ | b < s.re} ∈ 𝓝 ((b : ℂ) + 1) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  have i : (b : ℂ) + 1 ∈ {s : ℂ | a < s.re} := by simp; linarith
  have t := (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected (convex_halfSpace_re_gt a).isPreconnected i h <|
    meromorphicOrderAt_eq_top_iff.2 <| nhdsWithin_le_nhds <| mem_of_superset o fun s h => sub_eq_zero.2 (e s h)
  exact sub_eq_zero.1 <| tendsto_nhds_unique ((x.sub y).mono_left (nhdsWithin_le_nhds (s := {s}ᶜ)))
    (tendsto_const_nhds.congr' (EventuallyEq.symm (meromorphicOrderAt_eq_top_iff.1 t)))

theorem galoisPower (obey : AllObey) : GaloisPower := fun ℓ r _ ρ β χ bad c h => by
  have under {p : ℕ} (hp : p.Prime) {𝔭 : Ideal (𝓞 (AlgebraicClosure ℚ))} (i : 𝔭.IsPrime) (m : (p : 𝓞 _) ∈ 𝔭) : 𝔭.under ℤ = Ideal.span {(p : ℤ)} :=
    have := Fact.mk hp
    ((Int.ideal_span_isMaximal_of_prime p).eq_of_le (Ideal.IsPrime.ne_top inferInstance) ((Ideal.span_singleton_le_iff_mem _).2 (by simpa using m))).symm
  have out : ∀ᶠ p in cofinite, p ∉ bad := bad.eventually_cofinite_notMem
  let S : System ℓ r := ⟨⟨(Units.coeHom _).comp ρ, Units.continuous_val.comp c⟩, β, χ, (Nat.cofinite_eq_atTop ▸ out).mono fun p n hp => by
    obtain ⟨z, k⟩ := h p hp n
    refine ⟨hp, fun {σ} ⟨𝔭, i, m, e⟩ => congrArg Units.val ((k 𝔭 i (under hp i m)).1 σ e),
      fun {σ} ⟨𝔭, i, m, e⟩ => (k 𝔭 i (under hp i m)).2 σ fun x => ?_, fun _ a => z _ (mem_aroots.1 a).2⟩
    rw [under hp i m, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]; exact e x⟩
  refine restore (obey S) (fun p => if p.1 ∈ bad then 1 else (χ p).reverse)
    ((Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually out).mono fun p n => ite_eq_right n) fun p s (l : β < _) => ?_
  split_ifs with n; · simp
  intro e
  let _ := invertibleOfNonzero (show (p : ℂ) ^ s ≠ 0 by simp [p.2.ne_zero])
  rw [Complex.cpow_neg, ← invOf_eq_inv, aeval_def, eval₂_reverse_eq_zero_iff] at e
  have := (h p p.2 n).1 _ e
  rw [Complex.norm_natCast_cpow_of_pos p.2.pos] at this
  exact (Real.rpow_lt_rpow_of_exponent_lt (mod_cast p.2.one_lt) l).ne' this

theorem zeta_line (obey : AllObey) (s : ℂ) (l : 0 < s.re) (n : s ≠ 1) (z : riemannZeta s = 0) : s.re = 1 / 2 := by
  obtain ⟨m, pos, f, mer, prod, line⟩ := galoisPower obey 2 1 1 0 (fun _ => X - C 1) ∅ continuous_const fun p _ _ =>
    ⟨by simp +contextual [sub_eq_zero], fun _ _ _ => by simp [Matrix.charpoly_one]⟩
  by_contra k
  obtain ⟨a, b⟩ := line s l (by simpa using k) (by simpa)
  have r : (X - C 1 : ℤ[X]).reverse = 1 - X := by
    rw [reverse, natDegree_X_sub_C, reflect_sub, reflect_C, reflect_one_X]; simp
  have zm : Meromorphic riemannZeta := fun z => by
    have d : DifferentiableOn ℂ riemannZeta {1}ᶜ := fun _ h => (differentiableAt_riemannZeta h).differentiableWithinAt
    rcases eq_or_ne z 1 with rfl | n
    · refine ((((DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt 1).meromorphicAt).div
        (g := fun s => s - 1) (by fun_prop)).congr (eventually_nhdsWithin_of_forall fun s (h : s ≠ 1) => ?_)
      simp [DirichletCharacter.LFunctionTrivChar₁, DirichletCharacter.LFunctionTrivChar, h, sub_ne_zero.2 h]
    · exact (d.analyticAt (isOpen_compl_singleton.mem_nhds n)).meromorphicAt
  refine b ((agree (g := fun s => riemannZeta s ^ m) zero_le_one mer (fun s _ => (zm s).pow m) (fun s h => (prod s (by simpa)).unique ?_) l a.continuousAt
    ((differentiableAt_riemannZeta n).continuousAt.pow m)).trans (by simp [z, pos.ne']))
  simp only [r]; simpa using (riemannZeta_eulerProduct_hasProd h).pow m

section
variable (W : WeierstrassCurve ℤ) {p : ℕ} [hp : Fact p.Prime] (d : ¬(p : ℤ) ∣ W.Δ)
include d

theorem trace_eq : frobeniusTrace W p = p - count (W.map (Int.castRingHom (ZMod p))) := by
  have := card_point (W.map (Int.castRingHom (ZMod p))) (by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using d)
  rw [frobeniusTrace]; erw [this]; push_cast; ring

theorem hasse_good : Hasse p (1 - C ((p : ℤ) - count (W.map (Int.castRingHom (ZMod p)))) * X + C (p : ℤ) * X ^ 2) := by
  have h : ((p : ℤ) - count (W.map (Int.castRingHom (ZMod p)))) ^ 2 ≤ 4 * p := by
    rcases eq_or_ne p 2 with rfl | n
    · have : count (W.map (Int.castRingHom (ZMod 2))) ≤ 4 := (Finite.card_subtype_le _).trans (by simp)
      generalize count (W.map (Int.castRingHom (ZMod 2))) = n at *; interval_cases n <;> norm_num
    · exact trace_eq W d ▸ hasse hp.1 n d
  generalize (p : ℤ) - count (W.map (Int.castRingHom (ZMod p))) = t at *
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w ^ 2 = 4 * p - t ^ 2 := ⟨_, Real.sq_sqrt (sub_nonneg.2 (mod_cast h))⟩
  refine ⟨⟨t / 2, w / 2⟩, ⟨t / 2, -w / 2⟩, ?_, ?_, ?_⟩
  iterate 2 rw [Complex.norm_def, Complex.normSq_mk]; gcongr; linarith
  have a : (t : ℂ) = ⟨t / 2, w / 2⟩ + ⟨t / 2, -w / 2⟩ := by apply Complex.ext <;> simp; ring
  have b : ((p : ℤ) : ℂ) = ⟨t / 2, w / 2⟩ * ⟨t / 2, -w / 2⟩ := by apply Complex.ext <;> simp <;> linarith
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_one, map_C, map_X, Int.coe_castRingHom]
  rw [a, b, C_add, C_mul]; ring
end

open Rat.HeightOneSpectrum IsDedekindDomain in
theorem ellipticPower (obey : AllObey) : EllipticPower := fun E _ => by
  obtain ⟨W, c, Δ, model⟩ := exists_integral_model E
  obtain ⟨S, t⟩ := exists_isTate 2 W Δ
  let e := primesEquiv (R := 𝓞 ℚ)
  have _ (p : Nat.Primes) := Fact.mk p.2
  let P (v : HeightOneSpectrum (𝓞 ℚ)) := (E.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)
  have res (v : HeightOneSpectrum (𝓞 ℚ)) : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (e v) :=
    (IsLocalRing.ResidueField.mapEquiv (adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans PadicInt.residueField
  have H (v) : Hasse (e v) (P v) := by
    have one : (1 : ℝ) ≤ √(e v).1 := Real.one_le_sqrt.2 (mod_cast (e v).2.one_le)
    rcases local_cases _ (res v) (E.baseChange (v.adicCompletion ℚ)) with ⟨V, d, k⟩ | k | k | k <;> rw [show P v = _ from k]
    · exact hasse_good V d
    · exact ⟨1, 0, by rwa [norm_one], by simp, by simp⟩
    · exact ⟨-1, 0, by rwa [norm_neg, norm_one], by simp, by simp⟩
    · exact ⟨0, 0, by simp, by simp, by simp⟩
  have same : ∀ᶠ p in cofinite, P (e.symm p) = (S.χ p.1).reverse := by
    filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ eventually_gt_atTop W.Δ.natAbs)] with p l
    obtain ⟨v, rfl⟩ := e.surjective p
    have d : ¬((e v).1 : ℤ) ∣ W.Δ := fun d => l.not_ge (Nat.le_of_dvd (Int.natAbs_pos.2 Δ) (Int.natCast_dvd.1 d))
    have k := local_model _ (res v) (E.baseChange (v.adicCompletion ℚ)) W (c.map (algebraMap _ _)) (by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_variableChange, ← model]
      exact (congrArg (WeierstrassCurve.map W) (Subsingleton.elim ..)).trans (WeierstrassCurve.map_map W _ _).symm) d
    rw [e.symm_apply_apply, show P v = _ from k, ← trace_eq W d, t.χ]
    generalize frobeniusTrace W _ = a, ((e v).1 : ℤ) = b
    have n : (X ^ 2 - C a * X + C b).natDegree = 2 := by compute_degree!
    rw [reverse, n, reflect_add, reflect_sub, reflect_monomial, reflect_C_mul, reflect_C, show reflect 2 (X : ℤ[X]) = X by simpa using reflect_monomial (R := ℤ) 2 1]
    simp
  obtain ⟨m, pos, f, mer, prod, line⟩ := restore (obey S) (fun p => P (e.symm p)) same fun p s l =>
    ((e.apply_symm_apply p ▸ H (e.symm p)).series.2 _ (small p (t.β ▸ l))).1
  rw [t.β] at mer prod line
  have card (v) := (Nat.card_congr (res v).toEquiv).trans (Nat.card_zmod _)
  have series : E.LFunction = ArithmeticFunction.eulerProduct fun v => ArithmeticFunction.ofPowerSeries (e v).1 (PowerSeries.invOfUnit (P v : PowerSeries ℤ) 1) := by
    simp only [WeierstrassCurve.LFunction, WeierstrassCurve.localEulerFactor, WeierstrassCurve.localPowerSeries, card, P]
  simp only [WeierstrassCurve.LSeries, series]
  exact ⟨m, pos, f, mer, fun s l => (prod s (by linarith)).unique ((euler_hasProd e P H l).pow m),
    fun s l a b => line s l (by norm_num; exact a) (by norm_num; exact b)⟩

theorem ellipticZeros (obey : AllObey) : EllipticZeros := fun E _ g d e s l u z => by
  obtain ⟨m, pos, f, mer, eq, line⟩ := ellipticPower obey E
  by_contra k
  obtain ⟨a, b⟩ := line s l k (by rintro rfl; norm_num at u)
  exact b ((agree (g := fun s => g s ^ m) (b := 3 / 2) (by norm_num) mer (fun s _ => ((d.analyticAt s).pow m).meromorphicAt)
    (fun s h => by rw [eq s h, e s h]) l a.continuousAt ((d s).continuousAt.pow m)).trans (by simp [z, pos.ne']))

theorem values : frobeniusTrace ⟨0, -1, 1, 0, 0⟩ 7 = -2 ∧ frobeniusTrace ⟨0, -1, 1, 0, 0⟩ 13 = 4 := by
  have := Fact.mk Nat.prime_seven
  have : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  rw [trace_eq _ (by decide), trace_eq _ (by decide)]
  simp only [count, WeierstrassCurve.Affine.equation_iff, Nat.card_eq_fintype_card]
  decide +kernel

end GaussianFoundations.Motives.Series
