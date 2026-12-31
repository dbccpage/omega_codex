import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Polynomials

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology RankTwoForms.Integers.Orbits Polynomial Finset
open GaussianFoundations.Motives (Qbar)

theorem mem_span_prod {R α : Type} [CommRing R] {s : Finset α} {f g : α → R} {d : R} (h : (s : Set α).Pairwise fun j k => IsCoprime (f j) (f k) ∧ IsCoprime (f j) (g k))
    (e : ∀ j ∈ s, f j - g j ∣ d) : ∃ u v, u * ∏ j ∈ s, f j + v * ∏ j ∈ s, g j = d := by
  classical
  let π := Ideal.Quotient.mk (.span {∏ j ∈ s, g j})
  have z : π (∏ j ∈ s, g j) = 0 := Ideal.Quotient.mk_singleton_self _
  obtain ⟨u, k⟩ : ∏ j ∈ s, π (f j) ∣ π d := prod_dvd_of_coprime (h.mono' fun _ _ h => h.1.map π) fun j m => by
    obtain ⟨u, v, k⟩ := IsCoprime.prod_right (t := s.erase j) fun k n => (h m (mem_of_mem_erase n) (ne_of_mem_erase n).symm).2
    obtain ⟨r, rfl⟩ := e j m
    replace z := (congrArg π (mul_prod_erase s g m)).trans z
    replace k := congrArg π k
    simp only [map_add, map_mul, map_one, map_sub] at k z ⊢
    exact ⟨(1 - π u * π (g j)) * π r, by linear_combination π r * (π (g j) * k - π v * z)⟩
  obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [← map_prod, ← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at k
  exact k.elim fun v k => ⟨u, v, by linear_combination k⟩

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] [Countable F.I] (P : F.Polys) {a b : F.I → Qbar} {α : Type}

omit [Countable F.I] in
theorem distinct_of_sub {i} {x y : Qbar} {n : FldInt} (e : x - y = intEmb n) (h : ¬(F.p i).gen ∣ n) : Distinct (W.Integral (W.primes.div (F.p i))) x y :=
  ⟨sub_ne_zero.1 (e ▸ fun z => h (by simp_all [intEmb])), e ▸ powers_inv_intEmb h⟩

namespace Polys

theorem coprime_modulus (x : a ∈ F.integralSequences) (y : b ∈ F.integralSequences) {J t} (d : F.Density J t) {ε : ℝ} (z : 0 ≤ ε)
    (h : ∀ᶠ i in F.𝒰, (∃ r, Powers (W.Integral (W.primes.div (F.p i))) r ∧ (b i - a i) * r = (F.q i : ℕ)) ∧ (J i : Set FldInt).Pairwise fun j k =>
      Distinct (W.Integral (W.primes.div (F.p i))) (a i + intEmb j) (a i + intEmb k) ∧ Distinct (W.Integral (W.primes.div (F.p i))) (a i + intEmb j) (b i + intEmb k)) :
    Coprime P.high.toActs (F.modulus a J ε) (F.modulus b J ε) := by
  classical
  let c (i : F.scale) : Qbar := (F.q i.1 : ℕ) ^ F.low.len ε i * (F.q i.1 : ℕ) ^ F.low.len ε i
  have inv : c ∈ invertibles P.high.toActs := mul_mem (P.isLimit_high.invertible z) (P.isLimit_high.invertible z)
  let good (i) := ∃ v, IsPoly (W.Integral (W.primes.div (F.p i))) v ∧ ∀ n, F.modulus a J ε (i, n) ∣ C (c (i, n)) - v n * F.modulus b J ε (i, n)
  have k : ∀ᶠ i in F.𝒰, good i := by
    filter_upwards [h, F.mem_integers_iff_eventually_powers_integral.1 x, F.mem_integers_iff_eventually_powers_integral.1 y] with i ⟨⟨r, p, e⟩, h⟩ x y
    let f {w} (p : Powers (W.Integral (W.primes.div (F.p i))) w) (j : FldInt) : powerRing (W.Integral (W.primes.div (F.p i))) :=
      ⟨X - C (w + intEmb j), sub_mem X_mem_powerRing (p.add (powers_intEmb _ j)).mem⟩
    have co {w} (p : Powers _ w) {j k : FldInt} (d : Distinct (W.Integral (W.primes.div (F.p i))) (a i + intEmb j) (w + intEmb k)) : IsCoprime (f x j) (f p k) :=
      ⟨-⟨_, d.2.mem⟩, ⟨_, d.2.mem⟩, Subtype.ext (by
        have := congrArg C (inv_mul_cancel₀ (sub_ne_zero.2 d.1))
        rw [C_mul, C_sub, C_1] at this; push_cast [f]; linear_combination this)⟩
    obtain ⟨u, v, e⟩ := mem_span_prod (s := J i) (f := f x) (g := f y) (d := (F.q i : ℕ)) (h.mono' fun _ _ h => ⟨co x h.1, co y h.2⟩)
      fun j _ => ⟨⟨_, p.mem⟩, Subtype.ext (by simpa [f] using (congrArg C e).symm)⟩
    obtain ⟨U, V, -, p, k⟩ := exists_add_pow (u * ∏ j ∈ J i, f x j).2 (v * ∏ j ∈ J i, f y j).2 ((Width.N τ).short_len ε) ((Width.N τ).short_len ε)
    refine ⟨_, p.mul (.pow v.2 ((Width.N τ).short_len ε)), fun n => ⟨U n * u.1 ^ (Width.N τ).len ε n, ?_⟩⟩
    specialize k n
    rw [← Subring.coe_add, e] at k
    simp only [Subring.coe_mul, SubmonoidClass.coe_finsetProd, Subring.coe_natCast, f] at k
    simp only [c, modulus, equation, widthAlong_len, C_mul, C_pow, map_natCast]; linear_combination -k
  choose! v p e using fun i (h : good i) => h
  let c' (i : F.scale) := if good i.1 then c i else 0
  let v' (i : F.scale) := (if good i.1 then v i.1 i.2 else 0) %ₘ F.modulus a J ε i
  have m := F.isMonic_modulus x d z
  have eq : ∀ᶠ i in F.scale.𝒰, c i = c' i := eventually_along.2 (k.mono fun _ h => .of_forall fun _ => (ite_eq_left h).symm)
  have int := SumClosed.congr inv.1 eq
  have w : IsPoly F.Integral v' := isPoly_along ((k.and (F.mem_integers_iff_eventually_powers_integral.1 x)).mono fun i h => by
    simpa only [v', h.1, ite_true] using (F.isMonic_modulus_at h.2 J z).rem.poly (p i h.1)) (m.poly.short.mono (.of_forall fun i => natDegree_modByMonic_le _ (m.monic i)))
  refine ⟨_, v', c', ⟨int, P.high.act_congr (.scalar inv.1) (eq.mono fun _ => congrArg (· • _)) ▸ inv.2⟩,
    m.quo.poly ((Planes.IsPoly.const int).sub (w.mul (F.isMonic_modulus y d z).poly)), w, fun i => ?_⟩
  have dv : F.modulus a J ε i ∣ C (c' i) - v' i * F.modulus b J ε i := by
    by_cases h : good i.1
    · convert dvd_sub (e i.1 h i.2) ((dvd_modByMonic_sub (v i.1 i.2) (F.modulus a J ε i)).mul_right (F.modulus b J ε i)) using 1; simp only [c', v', h, ite_true]; ring
    · simp [c', v', h]
  have := modByMonic_add_div (C (c' i) - v' i * F.modulus b J ε i) (F.modulus a J ε i)
  rw [(modByMonic_eq_zero_iff_dvd (m.monic i)).2 dv] at this
  linear_combination this

structure Spread (a : α → F.I → Qbar) : Prop where
  int (x) : a x ∈ F.integralSequences
  coprime (θ) {S} {ε : ℝ} : Angle.Jordan S → 0 ≤ ε →
    Pairwise fun x y => Coprime P.high.toActs (F.modulus (a x) (F.arc θ S) ε) (F.modulus (a y) (F.arc θ S) ε)

theorem spread_of_apart {a : α → F.I → Qbar} (h : ∀ x, a x ∈ F.integralSequences) (d : Pairwise fun x y => F.Apart (a x) (a y)) : P.Spread a :=
  ⟨h, fun _ _ _ l z x y n => P.coprime_modulus (h x) (h y) (F.density_arc _ l) z <| Eventually.mono (d n) fun i d =>
    have e : Distinct _ (a y i) (a x i) := by simpa only [map_zero, add_zero] using (d 0 0).symm
    ⟨⟨_, e.2.mul (.nat (F.q i)), mul_inv_cancel_left₀ (sub_ne_zero.2 e.1) _⟩, fun j u k v e => ⟨distinct_of_sub (by simp) (RayPrime.not_dvd_of_mem_arc u v e), d j k⟩⟩⟩

theorem spread_fixed : P.Spread fun (k : ℕ) i => k * intEmb (F.p i).gen := by
  have h (k : ℕ) := mul_mem (F.const_mem k) F.gen_mem
  refine ⟨h, fun _ _ _ l z x y n => P.coprime_modulus (h x) (h y) (F.density_arc _ l) z <|
    (F.mem_integers_iff_eventually_powers_integral.1 (mul_mem (F.const_mem (y - x)⁻¹) F.div_gen_mem)).mono fun i p => ⟨⟨_, p, ?_⟩, fun j u k v e => ⟨distinct_of_sub (by simp) (RayPrime.not_dvd_of_mem_arc u v e),
      distinct_of_sub (n := (F.p i).gen * (x - y) + (j - k)) (by simp; ring) ((dvd_add_right (dvd_mul_right ..)).not.2 (RayPrime.not_dvd_of_mem_arc u v e))⟩⟩⟩
  have : (y - x : Qbar) ≠ 0 := sub_ne_zero.2 (mod_cast n.symm)
  have := intEmb_gen_ne_zero (F.p i)
  simp only [Pi.mul_apply]; field_simp

end Polys
end RankTwoForms.Points.Far
