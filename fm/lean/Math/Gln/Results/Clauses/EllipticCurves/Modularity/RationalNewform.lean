import Gln.Results.Clauses.EllipticCurves.Modularity.Steps
import Gln.Results.Clauses.AutomorphicForms.Newforms.Assembly
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModels
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.NonunitaryBaseChange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Complex Polynomial
open scoped Classical

namespace MainClauses.ArithmeticGeometry.Elliptic.Rational
open Newform Factor GeneralLinearForms.MainStatements₂.Classical2

theorem two_spec (t d : ℂ) : (two t d).sum = t ∧ (two t d).prod = d ∧ (two t d).card = 2 := by
  obtain ⟨x, y, rfl, rfl, e⟩ := two_eq t d
  simp [e]

theorem two_map (c t d : ℂ) : (two t d).map (c * ·) = two (c * t) (c * c * d) := by
  obtain ⟨x, y, rfl, rfl, e⟩ := two_eq t d
  rw [e, two, show (X ^ 2 - C (c * (x + y)) * X + C (c * c * (x * y)) : ℂ[X]) = (X - C (c * x)) * (X - C (c * y)) by simp only [C_add, C_mul]; ring,
    roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
  rfl

theorem of_filter {t d t' d' : ℂ} (h : (two t d).filter (· ≠ 0) = two t' d') : t = t' ∧ d = d' := by
  have e : two t' d' = two t d := Multiset.eq_of_le_of_card_le (h ▸ Multiset.filter_le _ _) (by rw [(two_spec _ _).2.2, (two_spec _ _).2.2])
  exact ⟨by rw [← (two_spec t d).1, ← e, (two_spec _ _).1], by rw [← (two_spec t d).2.1, ← e, (two_spec _ _).2.1]⟩

theorem cpow_half_eq_rt (n : ℕ) : (n : ℂ) ^ (1 / 2 : ℂ) = rt n := by
  rw [rt, Real.sqrt_eq_rpow, ofReal_cpow n.cast_nonneg]
  simp

theorem rt_mul_rt (n : ℕ) : rt n * rt n = n := by
  rw [rt, ← ofReal_mul, Real.mul_self_sqrt n.cast_nonneg, ofReal_natCast]

theorem rt_ne_zero_of_prime {p : ℕ} (hp : p.Prime) : rt p ≠ 0 := fun h => hp.ne_zero (Nat.cast_injective (R := ℂ) (by rw [← rt_mul_rt, h]; simp))

theorem eq_one {N : ℕ} (pos : 0 < N) {χ : DirichletCharacter ℂ N} (h : ∀ᶠ p : ℕ in atTop, p.Prime → χ p = 1) : χ = 1 := MulChar.ext fun a => by
  have : NeZero N := ⟨pos.ne'⟩
  obtain ⟨n, hn⟩ := eventually_atTop.1 h
  obtain ⟨p, lt, hp, e⟩ := Nat.forall_exists_prime_gt_and_eq_mod a.isUnit n
  rw [MulChar.one_apply_coe, ← e, hn p lt.le hp]

theorem one_apply {N : ℕ} (pos : 0 < N) : ∀ᶠ p : ℕ in atTop, p.Prime → (1 : DirichletCharacter ℂ N) p = 1 :=
  (eventually_gt_atTop N).mono fun _ lt hp => MulChar.one_apply ((ZMod.isUnit_prime_iff_not_dvd hp).2 fun d => (Nat.le_of_dvd pos d).not_gt lt)

section
variable {K : Type} [Field K] [NumberField K] (σ : K ≃+* ℚ)
include σ

theorem primes {P : ℕ → Prop} : (∀ᶠ v : RamanujanSelberg.Pl K in cofinite, P (nm v)) ↔ ∀ᶠ p : ℕ in atTop, p.Prime → P p := by
  rw [← Nat.cofinite_eq_atTop]
  refine ⟨fun h => ((eventually_cofinite.1 h).image fun v => nm v).subset fun p m => ?_,
    fun h => ((nm_injective₂ σ).tendsto_cofinite.eventually h).mono fun v m => m (nm_prime_and_mem_asIdeal σ v).1⟩
  obtain ⟨hp, no⟩ := Classical.not_imp.1 m
  have h := span_prime σ hp
  exact ⟨⟨_, h.1.isPrime, h.2.1⟩, fun k => no (h.2.2 ▸ k), h.2.2⟩

theorem factorization_prod {f : RamanujanSelberg.Pl K → ℕ} (fin : (Function.support f).Finite) (v : RamanujanSelberg.Pl K) : (∏ᶠ v, nm v ^ f v).factorization (nm v) = f v := by
  have p (u : RamanujanSelberg.Pl K) : (nm u).Prime := (nm_prime_and_mem_asIdeal σ u).1
  have zero (u) (no : u ∉ fin.toFinset) : f u = 0 := by simpa using no
  rw [finprod_eq_prod_of_mulSupport_subset (s := fin.toFinset) _ fun u h => by_contra fun no => h (by simp [zero u no]),
    Nat.factorization_prod fun u _ => pow_ne_zero _ (p u).ne_zero, Finsupp.finsetSum_apply,
    Finset.sum_eq_single v (fun u _ ne => ?_) fun no => by simp [zero v no], (p v).factorization_pow, Finsupp.single_eq_same]
  rw [(p u).factorization_pow]
  exact Finsupp.single_eq_of_ne' fun h => ne (nm_injective₂ σ h)

theorem exists_newform {𝒢} (fr : Free) (on : OnGood 𝒢 ℚ) (W : WeierstrassCurve K) [W.IsElliptic] : ∃ (N : ℕ), ∃ g b η,
    Normal (.hol 1) (1 : DirichletCharacter ℂ N) g b 0 η ∧ ∀ᶠ v in cofinite, b (nm v) = TotallyRealModularity.a W v / rt (nm v) := by
  obtain ⟨pl, hpl, -⟩ := RamanujanSelberg.tr ℚ K σ.symm
  obtain ⟨P, root, rank, inf, card⟩ := on.elliptic (W.map (σ.symm.symm : K →+* ℚ))
  obtain ⟨ρ, rfl⟩ := Multiset.card_eq_one.1 (card ⟨Rat.castHom ℝ⟩)
  replace root := root.mono fun v m => (Multiset.singleton_bind ρ _).symm.trans m
  obtain ⟨N, χ, g, b, η, h, att⟩ := fr.correspondence.evenWeight ρ 1 ((Multiset.sum_singleton _).symm.trans rank)
    ⟨1, one_pos, root.mono fun v m => by rw [pow_one]; exact (congrArg _ m).trans (two_spec _ _).2.1⟩ odd_one fun τ => by
      rw [Nat.cast_one]
      exact (Multiset.singleton_bind ρ _).symm.trans (inf τ)
  replace root := root.mono fun v m => of_filter ((att.finite v).1.symm.trans m)
  obtain rfl : χ = 1 := eq_one h.pos ((primes (.refl ℚ)).1 (root.mono fun _ => And.right))
  refine ⟨N, g, b, η, h, ?_⟩
  filter_upwards [pl.injective.tendsto_cofinite.eventually root, (TotallyRealModularity.gm K W).2] with v m good
  obtain ⟨q, tr⟩ := TotallyRealModularity.goodModelTransport_holds ℚ K σ.symm v (pl v) (hpl v)
  obtain ⟨c, hc⟩ := ((TotallyRealModularity.gm K W).1 v).1.1 good
  rw [← ((TotallyRealModularity.gm K W).1 v).2 c hc, ((TotallyRealModularity.gm ℚ _).1 (pl v)).2 c (tr W c hc), ← show nm (pl v) = nm v from q]
  exact m.1
end

theorem glue {𝒢} (fr : Free) (on : OnGood 𝒢 ℚ) (lg : LocalGlobal) : St_rational := fun mod => ⟨lg.1, fun k _ ⟨σ⟩ W _ => by
  obtain ⟨N, g, b, η, h, ae⟩ := exists_newform σ fr on W
  obtain ⟨π, only, loc⟩ := lg.2.2 k ⟨σ⟩ _ N 1 g b 0 η h
  obtain ⟨A, U, D, f, L, ⟨c⟩, side⟩ := mod k W
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨⟨ι⟩, ⟨ρ, hρ⟩, G⟩ := side 2
  replace G := G c ι ρ hρ
  obtain ⟨⟨R, hR⟩, real⟩ := G.semisimplification
  have prime (v : AutomorphicTensorProduct.Pl k) : (TotallyRealModularity.q v).Prime := (nm_prime_and_mem_asIdeal σ v).1
  have tw : twist A 1 = {π} := (only _).1 ⟨unit (real R hR).2.1.compatible, by
    filter_upwards [ae, (TotallyRealModularity.gm k W).2, LocalLanglandsTheory.Dict.sph_ae LocalLanglandsTheory.compatibilityPrerequisites_holds.inn.glob (twist A 1), (primes σ).2 (one_apply h.pos)] with v e good sph one
    refine ⟨sph, (Multiset.bind_map ..).trans (.trans (Multiset.bind_congr fun τ mem => AutomorphicTensorProduct.sat_twAbs LocalLanglandsTheory.compatibilityPrerequisites_holds.inn τ.2 _
      (((L.satake v).1.1 good τ mem).elim fun _ m => m.1) (sph _ (Multiset.mem_map_of_mem _ mem))) ((Multiset.map_bind ..).symm.trans ?_))⟩
    have s : AutomorphicTensorProduct.satI A v = two (TotallyRealModularity.a W v) (nm v) := ((L.satake v).2 good).trans (by simp [aroots_def, two, TotallyRealModularity.q])
    have q : (SymplecticTransfer.qv v : ℂ) ^ (-(((1 : ℤ) : ℂ) / 2)) = (rt (nm v))⁻¹ := by rw [cpow_neg, Int.cast_one, ← cpow_half_eq_rt, SymplecticTransfer.qv, ofReal_natCast]
    have ne : rt (nm v) ≠ 0 := rt_ne_zero_of_prime (prime v)
    refine (congrArg _ s).trans ((two_map ..).trans ?_)
    rw [q, e, one, ← mul_inv, rt_mul_rt, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (prime v).ne_zero), div_eq_inv_mul]⟩
  have coeff (v) : rt (TotallyRealModularity.q v) * b (TotallyRealModularity.q v) = coefficient W v := by
    have q0 : (TotallyRealModularity.q v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (prime v).ne_zero
    have q1 : (TotallyRealModularity.q v : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (Nat.cast_ne_one.2 (prime v).ne_one)
    have ne := rt_ne_zero_of_prime (prime v)
    have e (z : ℂ) : 1 - b (TotallyRealModularity.q v) * (TotallyRealModularity.q v : ℂ) ^ (-z) + (1 : DirichletCharacter ℂ N) (TotallyRealModularity.q v) * ((TotallyRealModularity.q v : ℂ) ^ (-z)) ^ 2 =
        1 - coefficient W v * ((TotallyRealModularity.q v : ℂ) ^ (-z) * (rt (TotallyRealModularity.q v))⁻¹) + (if TotallyRealModularity.Good W v then 1 else 0) * ((TotallyRealModularity.q v : ℂ) ^ (-z)) ^ 2 := by
      refine (loc.euler v z).symm.trans ?_
      rw [← tw, linv_twist_eq_shift LocalLanglandsTheory.compatibilityPrerequisites_holds.supercuspidalCorrespondence₅, ← L.automorphic.1, (L.euler v _).2, Int.cast_one, neg_add, cpow_add _ _ q0, cpow_neg _ (1 / 2), cpow_half_eq_rt,
        show 1 - 2 * (z + 1 / 2) = -z + -z by ring, cpow_add _ _ q0, ite_mul, one_mul, zero_mul, sq]
    have e0 := e 0
    have e1 := e (-1)
    rw [neg_zero, cpow_zero] at e0
    rw [neg_neg, cpow_one] at e1
    have : b (TotallyRealModularity.q v) = coefficient W v * (rt (TotallyRealModularity.q v))⁻¹ := mul_left_cancel₀ (mul_ne_zero q0 q1) (by linear_combination e1 - (TotallyRealModularity.q v : ℂ) ^ 2 * e0)
    rw [this]
    field_simp
  have level (A' U' D' f') (L' : IsLFunction W A' U' D' f') : f' = fun v => N.factorization (TotallyRealModularity.q v) := by
    obtain rfl : A' = A := (G.unique A').1 (by
      filter_upwards [(G.unique A).2 rfl, (TotallyRealModularity.gm k W).2] with v m good
      rw [(L'.satake v).2 good, ← (L.satake v).2 good]
      exact ⟨(L'.satake v).1.1 good, m.2⟩)
    obtain ⟨M, -, Λ, w, hM, -, -, -, -, -, sgn, -, -, done⟩ := L'.equation
    have e1 := done.rootNumber.2 1
    have e0 := done.rootNumber.2 0
    have f1 := loc.rootNumber.2 (1 / 2)
    have f0 := loc.rootNumber.2 (-(1 / 2))
    rw [L'.automorphic.2] at e1 e0
    simp only [← tw, epsF_twist LocalLanglandsTheory.compatibilityPrerequisites_holds.supercuspidalCorrespondence₅] at f1 f0
    norm_num at e1 e0 f1 f0
    have w0 : w ≠ 0 := by rcases sgn with rfl | rfl <;> simp
    have s0 : sign (.hol 1) 0 η ≠ 0 := norm_ne_zero_iff.1 (by simp [sign, h.fricke.1])
    have eq : M = N := Nat.cast_injective (R := ℂ) (mul_left_cancel₀ (mul_ne_zero w0 s0) (by
      linear_combination congrArg₂ HMul.hMul e0 f1 - congrArg₂ HMul.hMul e1 f0))
    rw [discr_eq_discr_of_ringEquiv k σ, discr_rat, Int.natAbs_one, one_pow, one_mul] at hM
    funext v
    rw [← eq, hM]
    exact (factorization_prod σ L'.conductor.1 v).symm
  refine ⟨N, g, b, η, h, coeff, level A U D f L ▸ L.conductor.2.2, level, fun M g' b' η' h' ae' => fr.newforms.atkinLehner.unique h' h ?_⟩
  filter_upwards [(primes σ (P := fun p => b p = b' p)).1 (ae'.mono fun v m => mul_left_cancel₀ (rt_ne_zero_of_prime (prime v)) ((coeff v).trans m.symm)),
    one_apply h.pos, one_apply h'.pos] with p e x y hp
  exact ⟨e hp, (x hp).trans (y hp).symm⟩⟩

end MainClauses.ArithmeticGeometry.Elliptic.Rational
