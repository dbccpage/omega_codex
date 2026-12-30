import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Ideals
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.IntegralNumbers

noncomputable section
namespace RankTwoForms.Points.Far
open GaussianFoundations Maass Planes Filter Polynomial Topology RankTwoForms.Integers.Orbits
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} [Sheaves L] [Places L] (F : Far W) [F.Principal]

def integersAtPrime (i : F.I) : Subring Qbar := (powerRing (W.Integral (W.primes.div (F.p i)))).comap C

theorem mem_integersAtPrime {i x} : x ∈ F.integersAtPrime i ↔ Powers (W.Integral (W.primes.div (F.p i))) x := C_mem_powerRing

theorem intEmb_memAt (i j) : intEmb j ∈ F.integersAtPrime i := F.mem_integersAtPrime.2 (powers_intEmb ..)

theorem mem_integers_iff_eventually_integersAtPrime {a} : a ∈ F.integralSequences ↔ ∀ᶠ i in F.𝒰, a i ∈ F.integersAtPrime i := by simp only [mem_integersAtPrime, mem_integers_iff_eventually_powers_integral]

def bases : Subring (F.I → Qbar[X]) where
  carrier := {g | ∃ n : ℕ, ∀ᶠ i in F.𝒰, g i ∈ liftsRing (F.integersAtPrime i).subtype ∧ (g i).natDegree ≤ n * F.q i}
  one_mem' := ⟨0, by simp⟩
  zero_mem' := ⟨0, by simp⟩
  mul_mem' := fun ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, (h.and k).mono fun _ h => ⟨mul_mem h.1.1 h.2.1, add_mul m n _ ▸ natDegree_mul_le_of_le h.1.2 h.2.2⟩⟩
  add_mem' := fun ⟨m, h⟩ ⟨n, k⟩ => ⟨m + n, (h.and k).mono fun _ h => ⟨add_mem h.1.1 h.2.1, (natDegree_add_le_of_le h.1.2 h.2.2).trans (by rw [add_mul]; omega)⟩⟩
  neg_mem' h := by simpa using h

variable {F} {a a' b : F.I → Qbar} {g G : F.I → Qbar[X]} {s t s' t' ε θ : ℝ}

theorem C_mem_bases (h : a ∈ F.integralSequences) : (fun i => C (a i)) ∈ F.bases := ⟨0, (F.mem_integers_iff_eventually_integersAtPrime.1 h).mono fun _ h => ⟨⟨C ⟨_, h⟩, by simp⟩, by simp⟩⟩

theorem linear_pow_mem (h : a ∈ F.integralSequences) (k : b ∈ F.integralSequences) {n : F.I → ℕ} (l : ∀ i, n i ≤ F.q i) : (fun i => (C (a i) * X + C (b i)) ^ n i) ∈ F.bases :=
  ⟨1, ((F.mem_integers_iff_eventually_integersAtPrime.1 h).and (F.mem_integers_iff_eventually_integersAtPrime.1 k)).mono fun i h => ⟨(liftsRing (F.integersAtPrime i).subtype).pow_mem ⟨C ⟨_, h.1⟩ * X + C ⟨_, h.2⟩, by simp⟩ _,
    (natDegree_pow_le_of_le _ natDegree_linear_le).trans (by simpa using l i)⟩⟩

theorem comp_mem_bases (m : g ∈ F.bases) (h : a ∈ F.integralSequences) (k : b ∈ F.integralSequences) : (fun i => (g i).comp (C (a i) * X + C (b i))) ∈ F.bases := m.imp fun n m => by
  filter_upwards [m, F.mem_integers_iff_eventually_integersAtPrime.1 h, F.mem_integers_iff_eventually_integersAtPrime.1 k] with i ⟨⟨f, e⟩, d⟩ h k
  exact ⟨⟨f.comp (C ⟨_, h⟩ * X + C ⟨_, k⟩), by simp [← e, Polynomial.map_comp]⟩, natDegree_comp_le.trans ((Nat.mul_le_mul d natDegree_linear_le).trans (by simp))⟩

theorem equation_mem {J} (h : a ∈ F.integralSequences) (d : F.Density J t) : F.equation a J ∈ F.bases := (exists_nat_gt t).imp fun n l => by
  filter_upwards [F.mem_integers_iff_eventually_integersAtPrime.1 h, Tendsto.eventually_le_const l d] with i h d
  exact ⟨(liftsRing (F.integersAtPrime i).subtype).prod_mem fun j _ => ⟨X - C ((⟨_, h⟩ : F.integersAtPrime i) + ⟨_, F.intEmb_memAt i j⟩), by simp⟩, by rw [natDegree_equation]; exact_mod_cast (div_le_iff₀ (F.q_pos i)).1 d⟩

variable (F g G) in
def Divides : Prop := ∃ A ∈ F.bases, ∃ w ∈ F.bases, ∀ᶠ i in F.𝒰, g i * A i + C ((F.q i : ℕ) : Qbar) * w i = G i

variable (F) in
def PairwiseIncongruent (J : F.I → Finset FldInt) : Prop := ∀ i, (J i : Set FldInt).Pairwise fun j k => ¬(F.p i).gen ∣ j - k

theorem divides_of_eval (h : a ∈ F.integralSequences) {J} (l : F.PairwiseIncongruent J) (m : G ∈ F.bases)
    (z : ∀ᶠ i in F.𝒰, ∀ j ∈ J i, ∃ y ∈ F.integersAtPrime i, (G i).eval (a i + intEmb j) = (F.q i : ℕ) * y) : F.Divides (F.equation a J) G := by
  obtain ⟨n, m⟩ := m
  suffices ∀ᶠ i in F.𝒰, ∃ x : Qbar[X] × Qbar[X], (x.1 ∈ liftsRing (F.integersAtPrime i).subtype ∧ x.1.natDegree ≤ n * F.q i) ∧
      (x.2 ∈ liftsRing (F.integersAtPrime i).subtype ∧ x.2.natDegree ≤ n * F.q i) ∧ F.equation a J i * x.1 + C ((F.q i : ℕ) : Qbar) * x.2 = G i from
    have ⟨x, k⟩ := this.choice
    ⟨fun i => (x i).1, ⟨n, k.mono fun _ k => k.1⟩, fun i => (x i).2, ⟨n, k.mono fun _ k => k.2.1⟩, k.mono fun _ k => k.2.2⟩
  filter_upwards [m, z, F.mem_integers_iff_eventually_integersAtPrime.1 h] with i ⟨⟨f, e⟩, d⟩ z h
  let x (j) : F.integersAtPrime i := ⟨_, h⟩ + ⟨_, F.intEmb_memAt i j⟩
  let π := Ideal.Quotient.mk (Ideal.span {((F.q i : ℕ) : F.integersAtPrime i)})
  have zero y : π y = 0 ↔ ((F.q i : ℕ) : F.integersAtPrime i) ∣ y := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have o : (∏ j ∈ J i, (X - C (x j))).Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have k : (f %ₘ ∏ j ∈ J i, (X - C (x j))).map π = 0 := by
    rw [map_modByMonic _ o, modByMonic_eq_zero_iff_dvd (o.map _)]
    simp only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_dvd_of_coprime (fun j a k b n => isCoprime_X_sub_C_of_isUnit_sub ?_) fun j m => ?_
    · rw [← map_sub]
      exact (IsUnit.of_mul_eq_one (a := x j - x k) ⟨_, F.mem_integersAtPrime.2 (powers_inv_intEmb (l i a b n))⟩
        (Subtype.ext (by simp [x, sub_eq_zero, intEmb_injective.ne n]))).map π
    · obtain ⟨y, m, z⟩ := z j m
      rw [dvd_iff_isRoot, IsRoot, eval_map_apply, zero]
      exact ⟨⟨y, m⟩, Subtype.ext ((eval_map_apply (f := (F.integersAtPrime i).subtype) (p := f) (x j)).symm.trans (by simpa [← e, x] using z))⟩
  obtain ⟨w, r⟩ := (C_dvd_iff_dvd_coeff ((F.q i : ℕ) : F.integersAtPrime i) _).2 fun n => (zero _).1 ((coeff_map ..).symm.trans (congrArg (coeff · n) k))
  rw [← e, coe_mapRingHom, natDegree_map_eq_of_injective (Subring.subtype_injective _)] at d
  refine ⟨(_, _), ⟨⟨f /ₘ ∏ j ∈ J i, (X - C (x j)), rfl⟩, natDegree_map_le.trans ((natDegree_le_natDegree (degree_divByMonic_le ..)).trans d)⟩,
    ⟨⟨w, rfl⟩, natDegree_map_le.trans (le_trans ?_ d)⟩, ?_⟩
  · rw [← natDegree_C_mul (a := ((F.q i : ℕ) : F.integersAtPrime i)) (by simp), ← r]; exact natDegree_modByMonic_le_left
  · conv_rhs => rw [← e, ← modByMonic_add_div f (∏ j ∈ J i, (X - C (x j))), r, add_comm]
    simp [equation, Polynomial.map_prod, x]

variable [Countable F.I]

instance : F.high.Full := ⟨fun _ => le_rfl⟩

variable (F g ε) in
def pow (i : F.scale) : Qbar[X] := g i.1 ^ F.low.len ε i

theorem isPoly_pow_of_le (m : g ∈ F.bases) {n : F.scale → ℕ} (l : ∀ᶠ i in F.scale.𝒰, n i ≤ F.low.len ε i) : IsPoly F.Integral fun i => g i.1 ^ n i := by
  obtain ⟨k, m⟩ := m
  refine isPoly_along ((m.and (short_at ((F.low.short_len ε).mono l))).mono fun i ⟨⟨⟨f, e⟩, _⟩, s⟩ =>
    Planes.IsPoly.pow (g := g i) (mem_powerRing fun n => F.mem_integersAtPrime.1 (by simp [← e])) s) ⟨k * ⌈ε⌉₊, ?_⟩
  filter_upwards [l, (eventually_along (τ := τ) (q := F.q) (p := fun i => (g i.1).natDegree ≤ k * F.q i.1)).2 (m.mono fun _ m => .of_forall fun _ => m.2)] with i l d
  refine (natDegree_pow_le_of_le _ d).trans ((Nat.mul_le_mul_right _ (l.trans (F.low.len_mono (Nat.le_ceil ε) i))).trans ?_)
  rw [Width.len_nat]; exact (show ⌈ε⌉₊ * τ.N i.2 * (k * F.q i.1) = k * ⌈ε⌉₊ * (F.q i.1 * τ.N i.2) by ring).le

theorem isPoly_pow (m : g ∈ F.bases) (ε) : IsPoly F.Integral (F.pow g ε) := isPoly_pow_of_le m (.of_forall fun _ => le_rfl)

theorem _root_.RankTwoForms.Planes.Width.len_add_len_le {τ : Scale} (Q : Width τ) (h : 0 ≤ s) (k : 0 ≤ t) (i) : Q.len s i + Q.len t i ≤ Q.len (s + t) i :=
  Nat.le_floor (by rw [Nat.cast_add, add_mul]; exact add_le_add (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity)))

variable (P : F.Polys)

theorem Divides.exists_smul (d : F.Divides g G) (m : g ∈ F.bases) (z : 0 ≤ ε) (p : 0 < θ) :
    ∃ A, IsPoly F.Integral A ∧ ∀ y, P.high.res.smul (F.pow G (ε + θ)) y = P.high.res.smul (F.pow g ε) (P.high.res.smul A y) := by
  obtain ⟨A, a, w, b, e⟩ := d
  have l := F.low.len_add_len_le z p.le
  have c := mul_mem (C_mem_bases (F.nat_mem (F.q ·))) b
  obtain ⟨u, v, hu, hv, k⟩ := exists_add_pow_of_le (R := F.Integral) ((F.low.short_len ε).add (F.low.short_len θ)) fun j h =>
    have h := h.mono fun i h => h.trans (l i); ⟨isPoly_pow_of_le (mul_mem m a) h, isPoly_pow_of_le c h⟩
  have r := isPoly_pow_of_le (ε := ε + θ) (add_mem (mul_mem m a) c) (.of_forall fun i => Nat.sub_le _ (F.low.len ε i + F.low.len θ i))
  have x := r.mul (hu.mul (isPoly_pow a ε))
  have y := r.mul (hv.mul (isPoly_pow b θ))
  have q := Planes.IsPoly.const (P.kills p).2.1
  refine ⟨_, x, fun f => (P.high.res.smul_congr (((isPoly_pow m ε).mul x).add (q.mul y)) (eventually_along.2 (e.mono fun i e => .of_forall fun n => ?_)) f).symm.trans ?_⟩
  · have k := k (i, n)
    simp only [Pi.mul_apply, Pi.add_apply, e, pow] at k ⊢
    rw [← pow_sub_mul_pow (G i) (l (i, n)), ← k, C_pow]; ring
  · rw [Acts.add_smul _ ((isPoly_pow m ε).mul x) (q.mul y), ← Acts.smul_smul _ q y, Acts.smul_kills _ (P.kills p).2, add_zero, Acts.smul_smul _ (isPoly_pow m ε) x]

theorem Divides.run_mem {T J} {m : F.I → Qbar[X]} (d : F.Divides (F.equation a J) G) (h : a ∈ F.integralSequences) (j : F.Density J s) (b : G ∈ F.bases)
    (o : IsOper F.Integral T) (l : ∀ i p, (T i p).degree ≤ p.degree) (q : ∀ ε ≥ 0, IsMonic F.Integral F.high (F.pow m ε) (ε * t))
    (e : ∀ i n p, T i (m i.1 ^ n * p) = G i.1 ^ n * T i p) (z : 0 ≤ ε) {y} (k : y ∈ P.high.res.ideal (F.pow m ε)) :
    P.high.res.run T y ∈ P.high.res.ideal (F.modulus a J ε) := by
  refine Acts.run_mem_of_forall _ o l (q ε z) (F.isMonic_modulus h j z) (fun η p => ?_) k
  obtain ⟨θ, p, lt⟩ := exists_pos_mul_lt p t
  have q := q (ε + θ) (by positivity)
  obtain ⟨A, -, k⟩ := d.exists_smul P (equation_mem h j) z p
  refine ⟨_, _, by linarith, q, fun i => pow_dvd_pow _ (F.low.len_mono (by linarith) i), fun y => ?_⟩
  rw [Acts.run_smul _ o q.poly (isPoly_pow b (ε + θ)) (.of_forall fun i => e i _), k]; exact ⟨_, rfl⟩

end RankTwoForms.Points.Far
