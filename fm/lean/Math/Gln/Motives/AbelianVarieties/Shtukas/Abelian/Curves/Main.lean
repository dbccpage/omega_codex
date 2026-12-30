import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Patches
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Radius
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Zeros
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Transport
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.Curves.Peaks
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.BoundedHeightCongruence
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Elliptic.ProductFormula

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Abelian
open Filter Curves Theta MeasureTheory NumberField

variable {ℓ : ℕ} [Fact ℓ.Prime] {g : ℕ}

namespace Family
variable {X : Family ℓ g}

theorem HasCurves.exists_patches (h : X.HasCurves) : ∃ (N : ℕ) (P : Fin N → Patch X), (∀ π, (P π).Standard) ∧
    (∀ x, X.IsPointOfBase x → ∃ π, (P π).In x) ∧ ∀ᶠ q in atTop, ∀ x v, X.IsPointOfBase x → X.GoodAt q x v → ∃ π, (P π).Good v.p v.abs x := by
  obtain ⟨b, hb, s, hs, one⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h)
  obtain ⟨N, u, f, rfl⟩ := Submodule.mem_span_set'.1 hs
  choose P S e using fun π => (f π).2
  have sum (x : Fin X.m → Qbar) (hx : X.IsPointOfBase x) : ∑ π, MvPolynomial.aeval x (u π) * MvPolynomial.aeval x (P π).f = 1 := by
    simpa [hx b hb, e] using congrArg (MvPolynomial.aeval x) one
  refine ⟨N, P, S, fun x hx => ?_, ?_⟩
  · obtain ⟨π, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_zero_of_eq_one (sum x hx))
    exact ⟨π, hx, right_ne_zero_of_mul h⟩
  filter_upwards [eventually_all.2 fun π => (eventually_aeval (u π)).and (eventually_ge_atTop (P π).p₁)] with q h x v hx G
  have l := le_of_max_le_right G.large
  by_contra! no
  refine (sum x hx ▸ Finset.sum_induction _ (v.abs · < 1) (fun _ _ a b => (AlgebraicPrime.isNonarchimedean G.prime _ _).trans_lt (max_lt a b))
    (by simp) fun π _ => ?_ : v.abs 1 < 1).ne (map_one _)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.abs.nonneg _) ((h π).1 v G.prime l x G.integral).1).trans_lt
    (not_le.1 fun k => no π (Patch.good_of G.prime ((h π).2.trans l) hx G.integral k))

theorem HasCurves.toTheta (h : X.HasCurves) (B : X.Basic) (A : X.Arithmetic) (hg : 0 < g) :
    ∃ q, (Family.toTheta B A hg q).HasCurves := by
  have H (a : Qbar) : ∫ v : AlgebraicPrime, Real.log (max 1 (v.abs a)) ≤ absLogHeight₁ a := by
    simpa only [Real.posLog_eq_log_max_one (AbsoluteValue.nonneg _ _)] using Numbers.integral_posLog_le a
  obtain ⟨N, P, S, cover, cover'⟩ := h.exists_patches
  obtain ⟨C₀, one, near⟩ := Gluing.exists_near X.base
  choose C₁ tr using fun π => (S π).transports B
  choose C₂ pk using fun π => (S π).hasPeaks B
  obtain ⟨C, (le : C₀ ≤ C), int, all⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop C₀).and <|
    ((tendsto_add_atTop_nat 1).eventually cover').and <| eventually_all.2 fun π =>
    ((S π).exists_germs (S π).finiteRadius (S π).infiniteRadius).and <| ((P π).integral_localHeight H).and <|
    (eventually_aeval (P π).f).and <| (eventually_ge_atTop (P π).p₁).and <| (eventually_ge_atTop (P π).d).and <|
    (eventually_ge_atTop (C₁ π)).and (eventually_ge_atTop (C₂ π))).exists
  choose germs ht lip lp ld l₁ l₂ using all
  choose G fr hb using germs
  have card (n : ℕ) : Fintype.card (Tors ℓ (HomologyBasisIndex g) n) = (ℓ ^ n) ^ (2 * g) := by simp [two_mul]
  have prime {v : AlgebraicPrime} {n} (h : n < v.p) : v.p.Prime := v.zero_or_prime.resolve_left (by omega)
  refine ⟨C + 1, ⟨⟨{
    Patch := Fin N
    In π x := (P π).In x.1
    Int π x v := (P π).Good v.p v.abs x.1 ∧ C < v.p
    germs h n := G _ _ h n
    C := C
    one_le := one.le.trans le
    exists_in x := cover x.1 x.2
    exists_int {x v} h := (int x.1 v x.2 h).imp fun _ k => ⟨k, le_of_max_le_right h.large⟩
    int_in h := h.1.mem
    int_eventually {π x} h := ?_
    card_le {π x} h n := by rw [card, (fr _ _ h n).some.card]; exact Nat.le_mul_of_pos_left _ (S π).pos
    le_card {π x} h n := by rw [card, (fr _ _ h n).some.card]; exact_mod_cast Nat.mul_le_mul_right _ (ld π)
    height := ?_
    regular {π x v} h n k := (S π).zeros _ _ _ _ k.1 (fr _ _ h n).some (by simp [hb, rate, localHeight, k.1.integral, k.2])
    transport {π x y v e} h n he c k := ?_
    peaks := ?_
    near x := ?_ }⟩⟩⟩
  · obtain ⟨n, k⟩ := eventually_atTop.1 (eventually_all.2 fun i => eventually_integral ((P π).coord x.1 i))
    exact ⟨n + C, fun v l => ⟨⟨v.isPrimeOver (prime l), by have := lp π; omega, h, fun i => k v.p (by omega) i v rfl⟩, by omega⟩⟩
  · obtain ⟨K, hK⟩ := absorb (C * (C + ∫ v : AlgebraicPrime, if v.p ≤ C then (1 : ℝ) else 0)) 1
    have pos : 0 ≤ ∫ v : AlgebraicPrime, if v.p ≤ C then (1 : ℝ) else 0 := integral_nonneg fun v => by positivity
    refine ⟨K, fun {π x} h n => ?_⟩
    have := one_le_height x.1
    change _ ≤ height x.1 * _
    simp only [hb, rate]
    rw [integral_const_mul, integral_add (simple_localHeight _).integrable (simple_low C).integrable]
    grw [← hK (n + 2) (by simp)]
    calc _ ≤ C * (n + 2) * (C * height x.1 + height x.1 * ∫ v : AlgebraicPrime, if v.p ≤ C then (1 : ℝ) else 0) :=
          mul_le_mul (by gcongr; norm_num) (add_le_add (ht π _) (le_mul_of_one_le_left pos this))
            (add_nonneg (integral_nonneg (localHeight_nonneg _)) pos) (by positivity)
      _ = _ := by ring
  · have nr := c.1.near he c.2.2
    have p := c.1.prime
    have gy : (P π).Good v.p v.abs y.1 := Patch.good_of p k.1.large y.2 c.1.integral <| not_lt.1 fun l =>
      k.1.one_le.not_gt <| by
        simpa using ultra_sub_lt (AlgebraicPrime.isNonarchimedean p) l ((lip π v p k.2.le x.1 c.2.1.integral).2 _ nr)
    refine ⟨π, gy.mem, ⟨gy, k.2⟩, (fr _ _ _ n).some.card.trans (fr _ _ h n).some.card.symm, ?_⟩
    have := tr π C (by exact_mod_cast l₁ π) x.1 y.1 v n _ _ (e * Real.log v.p) ((l₁ π).trans k.2.le)
      (mul_pos he (Real.log_pos (by exact_mod_cast p.one_lt))) k.1 gy (fun i => (v.abs.map_sub _ _).trans_le (c.2.2 i))
      (fr _ _ h n).some (fr _ _ gy.mem n).some
    rwa [← toGL_val (B.isUnit_red' (v.isPrimeOver p) (le_of_max_le_left c.1.large) y.2 x.2 nr)] at this
  · obtain ⟨C', masser⟩ := A.integral_thinAt hg
    let u (x : Fin X.m → Qbar) : AlgebraicPrime → ℝ := localHeight fun j : Fin N × _ => (P j.1).coord x j.2
    have hu (x v) : u x v = ∑ π, localHeight ((P π).coord x) v := Fintype.sum_prod_type _
    refine ⟨fun x v => ((2 + (X.thinAt x.1 v + u x.1 v)) ^ (skewExp g + 1)) ^ C,
      mild_of_integral (u := fun x v => X.thinAt x.1 v + u x.1 v) (C := C' + N * C) (fun x => one_le_height x.1)
        (fun x => (locConst_thinAt _).map₂ (simple_localHeight _).loc _)
        (fun x v => add_nonneg (thinAt_nonneg _ _) (localHeight_nonneg _ _)) (fun x => ?_) fun x v _ => (pow_mul ..).ge,
      fun {π x} h n v z l => ?_⟩
    · have i : Integrable (u x.1) := (simple_localHeight _).integrable
      rw [integral_add (by simpa using! (locConst_thinAt x.1).integrableOn {0}) i.integrableOn, add_mul]
      refine add_le_add (masser _ x.2) ((setIntegral_le_integral i (.of_forall (localHeight_nonneg _))).trans ?_)
      simp only [hu]
      rw [integral_finsetSum _ fun π _ => (simple_localHeight _).integrable]
      exact (Finset.sum_le_sum fun π _ => ht π x.1).trans (by simp [mul_assoc, Family.toTheta])
    have a := thinAt_nonneg x.1 v
    have b : localHeight ((P π).coord x.1) v ≤ u x.1 v := hu .. ▸
      Finset.single_le_sum (fun π _ => localHeight_nonneg ((P π).coord x.1) v) (Finset.mem_univ π)
    have b' := localHeight_nonneg ((P π).coord x.1) v
    have c : 2 + (X.thinAt x.1 v + u x.1 v) ≤ (2 + (X.thinAt x.1 v + u x.1 v)) ^ (skewExp g + 1) :=
      le_self_pow₀ (by linarith) (by omega)
    have s : X.skew (emb v ∘ x.1) ≤ (2 + (X.thinAt x.1 v + u x.1 v)) ^ (skewExp g + 1) := by
      rw [skew, show X.thin (emb v ∘ x.1) = X.thinAt x.1 v by simp [thinAt, z]]
      exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))
    have R := B.isReduced hg (x.2.map (emb v))
    exact ⟨one_le_pow₀ (by linarith), pk π C (l₂ π) C (by exact_mod_cast l₂ π) x.1 v (emb v) n _ _ _ _ h (emb_spec z).1
      (fr _ _ h n).some (Units.isUnit _) (B.bettiAt_val x.2 z) (by linarith) (by linarith)
      (fun a => ⟨(R a).1.trans (by gcongr), (R a).2.trans (by gcongr)⟩) l⟩
  · obtain ⟨p₀, h⟩ := near x.1 x.2
    refine ⟨p₀ + X.p₀ + C, fun v l => ?_⟩
    obtain ⟨y, hy, small, c⟩ := h v (by omega)
    refine ⟨⟨y, hy⟩, small.trans le, ⟨prime l, by omega, fun i => (c i).2.1⟩, ⟨prime l, by omega, fun i => (c i).1⟩, fun i => ?_⟩
    refine ((v.abs.map_sub _ _).trans_le (c i).2.2).trans ?_
    rw [Real.rpow_def_of_pos (by exact_mod_cast (prime l).pos), mul_comm, neg_mul]
    have := Real.log_natCast_nonneg v.p
    gcongr

end Family

theorem Moduli.HasCurves.germs {M : Moduli ℓ} (h : M.HasCurves) : M.Germs :=
  ⟨fun hg => Classical.epsilon_spec ((h _ hg).toTheta (M.basic hg) (M.arithmetic hg) hg)⟩

end ShtukaTheory.Abelian
