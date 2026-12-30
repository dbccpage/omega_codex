import Gln.Results.Clauses.AutomorphicForms.MaassForms.IntermediateStatements

set_option autoImplicit false

open Complex
open UpperHalfPlane hiding I

namespace MainClauses.ArithmeticGeometry.MaassFormsAdelic
open GeneralLinearForms.MainStatements₂ GeneralLinearForms.MainStatements₂.Classical2
open Quarter (maassHecke)

namespace Relation
variable {N : ℕ} (χ : DirichletCharacter ℂ N)

theorem sqrtNat_map_mul (m n : ℕ) : rt (m * n) = rt m * rt n := by
  simp only [rt, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg m), ofReal_mul]

theorem rt_mul_self_eq (n : ℕ) : rt n * rt n = n := by
  simp only [rt]
  rw [← ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n), ofReal_natCast]

theorem rt_ne_zero₃ {n : ℕ} (h : n ≠ 0) : rt n ≠ 0 := fun h0 => h (by
  have := rt_mul_self_eq n
  rw [h0, zero_mul] at this
  exact_mod_cast this.symm)

noncomputable def term (c : ℤ → ℂ) (n : ℕ) (k : ℤ) (a : ℕ) : ℂ := χ a * ((n : ℂ) / a) * c (n * k / (a * a))

theorem term_eq (c : ℤ → ℂ) {a : ℕ} (ha : a ≠ 0) (d : ℕ) (j : ℤ) : term χ c (a * d) (a * j) a = χ a * d * c (d * j) := by
  have h1 : (a : ℤ) ≠ 0 := by exact_mod_cast ha
  have h2 : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have e1 : ((a * d : ℕ) : ℤ) * (a * j) / (a * a) = d * j := by
    rw [show ((a * d : ℕ) : ℤ) * (a * j) = (a * a) * (d * j) by push_cast; ring]
    exact Int.mul_ediv_cancel_left _ (mul_ne_zero h1 h1)
  rw [term, e1, Nat.cast_mul, mul_div_cancel_left₀ _ h2]

theorem act_eq (n : ℕ) (c : ℤ → ℂ) (k : ℤ) :
    act χ n c k = (rt n)⁻¹ * ∑ a ∈ n.divisors, if (a : ℤ) ∣ k then term χ c n k a else 0 := by
  rw [act, Nat.sum_divisorsAntidiagonal fun a d : ℕ => if (a : ℤ) ∣ k then χ a * d * c (d * (k / a)) else 0]
  congr 1
  refine Finset.sum_congr rfl fun a ha => ?_
  obtain ⟨⟨d, rfl⟩, h0⟩ := Nat.mem_divisors.1 ha
  have ha0 : a ≠ 0 := left_ne_zero_of_mul h0
  split_ifs with h
  · obtain ⟨j, rfl⟩ := h
    rw [term_eq χ c ha0, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0), Int.mul_ediv_cancel_left _ (by exact_mod_cast ha0)]
  · rfl

theorem act_prime {p : ℕ} (hp : p.Prime) (c : ℤ → ℂ) (k : ℤ) :
    act χ p c k = (rt p)⁻¹ * ((if (p : ℤ) ∣ k then χ p * c (k / p) else 0) + p * c (p * k)) := by
  rw [act, Nat.sum_divisorsAntidiagonal fun a d : ℕ => if (a : ℤ) ∣ k then χ a * d * c (d * (k / a)) else 0, hp.sum_divisors,
    Nat.div_self hp.pos]
  simp

theorem term_left (c : ℤ → ℂ) (p n : ℕ) (k : ℤ) (a : ℕ) : p * term χ c n (p * k) a = term χ c (p * n) k a := by
  rw [term, term, show (n : ℤ) * (p * k) = ((p * n : ℕ) : ℤ) * k by push_cast; ring, Nat.cast_mul (α := ℂ)]
  ring

theorem term_all (c : ℤ → ℂ) {p : ℕ} (hp : p ≠ 0) (n : ℕ) (k : ℤ) (a : ℕ) :
    χ p * term χ c n k a = term χ c (p * n) (p * k) (p * a) := by
  have h1 : (0 : ℤ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have h2 : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  rw [term, term, show ((p * n : ℕ) : ℤ) * (p * k) = (p * p) * (n * k) by push_cast; ring,
    show ((p * a : ℕ) : ℤ) * ((p * a : ℕ) : ℤ) = (p * p) * (a * a) by push_cast; ring,
    Int.mul_ediv_mul_of_pos _ _ (mul_pos h1 h1), Nat.cast_mul (α := ℂ), Nat.cast_mul (α := ℂ), Nat.cast_mul (α := ZMod N), map_mul,
    mul_div_mul_left _ _ h2]
  ring

theorem sum_multiples {p : ℕ} (hp : p ≠ 0) (n : ℕ) (F : ℕ → ℂ) :
    ∑ a ∈ n.divisors, F (p * a) = ∑ a ∈ (p * n).divisors, if p ∣ a then F a else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => p * a) (fun a ha => ?_) (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp) h)
    (fun b hb => ?_) fun _ _ => rfl
  · rw [Nat.mem_divisors] at ha
    exact Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨mul_dvd_mul_left _ ha.1, mul_ne_zero hp ha.2⟩, dvd_mul_right _ _⟩
  · obtain ⟨h1, a, rfl⟩ := Finset.mem_filter.1 hb
    rw [Nat.mem_divisors] at h1
    exact ⟨a, Nat.mem_divisors.2 ⟨(mul_dvd_mul_iff_left hp).1 h1.1, right_ne_zero_of_mul h1.2⟩, rfl⟩

theorem sum_split {p : ℕ} (hp : p.Prime) (n : ℕ) (k : ℤ) (T : ℕ → ℂ) :
    (∑ a ∈ (p * n).divisors, if p ∣ a then (if (a : ℤ) ∣ k then T a else 0) else 0) + (∑ a ∈ n.divisors, if (a : ℤ) ∣ p * k then T a else 0) =
      (∑ a ∈ (p * n).divisors, if (a : ℤ) ∣ k then T a else 0) +
        ∑ a ∈ n.divisors, if p ∣ a then (if (a : ℤ) ∣ p * k then T a else 0) else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [← Nat.divisors_filter_dvd_of_dvd (mul_ne_zero hp.ne_zero hn) (dvd_mul_left n p), Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h : p ∣ a
  · simp [h]
  · have hc : a.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm
    have h1 : a ∣ n := hc.dvd_of_dvd_mul_left (Nat.mem_divisors.1 ha).1
    have h2 : (a : ℤ) ∣ p * k ↔ (a : ℤ) ∣ k :=
      ⟨(Nat.isCoprime_iff_coprime.2 hc).dvd_of_dvd_mul_left, fun h => h.mul_left _⟩
    simp [h, h1, h2]

theorem act_act {p : ℕ} (hp : p.Prime) (n : ℕ) (c : ℤ → ℂ) (k : ℤ) :
    act χ p (act χ n c) k = act χ (p * n) c k + (if p ∣ n then χ p else 0) * act χ (n / p) c k := by
  have hp0 := hp.ne_zero
  have hz : (p : ℤ) ≠ 0 := by exact_mod_cast hp0
  have hB : (if (p : ℤ) ∣ k then χ p * act χ n c (k / p) else 0) = (rt n)⁻¹ *
      ∑ a ∈ (p * n).divisors, if p ∣ a then (if (a : ℤ) ∣ k then term χ c (p * n) k a else 0) else 0 := by
    rw [← sum_multiples hp0 n fun a => if (a : ℤ) ∣ k then term χ c (p * n) k a else 0]
    split_ifs with h
    · obtain ⟨j, rfl⟩ := h
      rw [act_eq, Int.mul_ediv_cancel_left _ hz, mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_ite, mul_zero, term_all χ c hp0]
      exact if_congr (by rw [Nat.cast_mul, mul_dvd_mul_iff_left hz]) rfl rfl
    · rw [Finset.sum_eq_zero, mul_zero]
      exact fun a _ => ite_eq_right fun h' => h (dvd_of_mul_right_dvd (by rwa [Nat.cast_mul] at h'))
  have hA : p * act χ n c (p * k) = (rt n)⁻¹ * ∑ a ∈ n.divisors, if (a : ℤ) ∣ p * k then term χ c (p * n) k a else 0 := by
    rw [act_eq, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_ite, mul_zero, term_left]
  have hD : (if p ∣ n then χ p else 0) * act χ (n / p) c k = (rt p)⁻¹ * (rt n)⁻¹ *
      ∑ a ∈ n.divisors, if p ∣ a then (if (a : ℤ) ∣ p * k then term χ c (p * n) k a else 0) else 0 := by
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      rw [← sum_multiples hp0 m fun a => if (a : ℤ) ∣ p * k then term χ c (p * (p * m)) k a else 0, act_eq,
        Nat.mul_div_cancel_left _ hp.pos, mul_left_comm, Finset.mul_sum]
      have : (rt m)⁻¹ = (rt p)⁻¹ * (rt (p * m))⁻¹ * p := by
        have := rt_ne_zero₃ hp0
        rw [sqrtNat_map_mul, ← rt_mul_self_eq p, mul_inv]
        generalize (rt m)⁻¹ = u
        generalize rt p = v at this ⊢
        field_simp
      rw [this, mul_assoc _ (p : ℂ), Finset.mul_sum _ _ (p : ℂ)]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_ite, mul_zero, mul_ite, mul_zero, term_all χ c hp0, term_left]
      exact if_congr (by rw [Nat.cast_mul, mul_dvd_mul_iff_left hz]) rfl rfl
    · rw [Finset.sum_eq_zero, mul_zero, zero_mul]
      exact fun a ha => ite_eq_right fun h' => h (h'.trans (Nat.mem_divisors.1 ha).1)
  rw [act_prime χ hp, hB, hA, hD, act_eq χ (p * n), sqrtNat_map_mul, mul_inv, ← mul_add, sum_split hp]
  ring

theorem act_nat (c : ℤ → ℂ) (b : ℕ → ℂ) (hb : ∀ n : ℕ, b n = rt n * c n) (m n : ℕ) :
    rt m * act χ n c m = ∑ d ∈ (m.gcd n).divisors, χ d * b (m * n / d ^ 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [act, hb 0, rt]
  have hg : (m.gcd n).divisors = n.divisors.filter fun a : ℕ => (a : ℤ) ∣ (m : ℤ) := by
    ext a
    simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff, Int.natCast_dvd_natCast, ne_eq, Nat.gcd_eq_zero_iff, hn]
    tauto
  rw [act_eq, hg, Finset.sum_filter, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Int.natCast_dvd_natCast.1 h
    obtain ⟨d, rfl⟩ := (Nat.mem_divisors.1 ha).1
    have ha0 : a ≠ 0 := left_ne_zero_of_mul hn
    have h1 := rt_ne_zero₃ ha0
    have h2 := rt_ne_zero₃ (right_ne_zero_of_mul hn)
    rw [show a * j * (a * d) = a ^ 2 * (d * j) by ring, Nat.mul_div_cancel_left _ (by positivity), hb, Nat.cast_mul (α := ℤ) a j,
      term_eq χ c ha0, Nat.cast_mul (α := ℤ) d j, sqrtNat_map_mul, sqrtNat_map_mul, sqrtNat_map_mul, ← rt_mul_self_eq d]
    generalize rt a = u at h1 ⊢
    generalize rt d = v at h2 ⊢
    field_simp
  · rw [mul_zero]

variable {t : ℝ}

theorem hasSum {f : ℍ → ℂ} {c : ℤ → ℂ} (h : Expands (.maass t) f c) (z : ℍ) :
    HasSum (fun n : ℤ => c n * (Kind.maass t).W (|(n : ℝ)| * z.im) * exp (2 * Real.pi * I * n * z.re)) (f z) := by
  have := h.2.2 z
  rwa [show (Kind.maass t).k = 0 from rfl, zpow_zero, one_mul] at this

theorem eq_add {f g h : ℍ → ℂ} {a b c : ℤ → ℂ} (x y : ℂ) (hf : Expands (.maass t) f a) (hg : Expands (.maass t) g b)
    (hh : Expands (.maass t) h c) (e : ∀ k, a k = x * b k + y * c k) : f = x • g + y • h := by
  funext z
  refine (hasSum hf z).unique ?_
  have := ((hasSum hg z).mul_left x).add ((hasSum hh z).mul_left y)
  convert this using 2
  rw [e]
  ring

theorem smul {f : ℍ → ℂ} {c : ℤ → ℂ} (x : ℂ) (h : Expands (.maass t) f c) : Expands (.maass t) (x • f) fun k => x * c k := by
  obtain ⟨h0, ⟨C, hC⟩, hs⟩ := h
  refine ⟨by simp [h0], ⟨‖x‖ * C, fun n => ?_⟩, fun z => ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
  · convert (hs z).mul_left x using 1
    · funext n
      ring
    · rw [Pi.smul_apply, smul_eq_mul]
      ring

end Relation
open _root_.MainClauses.ArithmeticGeometry.MaassFormsAdelic.Relation

theorem s_relation : St_relation := by
  intro hE t N χ f
  have hT : ∀ g c n, Expands (.maass t) g c → Expands (.maass t) (maassHecke χ n g) (act χ n c) :=
    fun g c n h => ((hE t).1 g c h).2.1 N χ n
  have rel : ∀ c (p n : ℕ), Expands (.maass t) f c → p.Prime →
      maassHecke χ p (maassHecke χ n f) = maassHecke χ (p * n) f + if p ∣ n then χ p • maassHecke χ (n / p) f else 0 := by
    intro c p n h hp
    rw [eq_add 1 (if p ∣ n then χ p else 0) (hT _ _ p (hT _ _ n h)) (hT _ _ (p * n) h) (hT _ _ (n / p) h)
      fun k => by rw [act_act χ hp, one_mul], one_smul]
    split_ifs <;> simp
  refine ⟨rel, fun b e η hN hp => ?_⟩
  obtain ⟨b1, c, hc, hb⟩ := hN.coeff
  have uniq := ((hE t).1 f c hc).1 hN.ne
  have lin : ∀ n (x : ℂ), maassHecke χ n (x • f) = x • maassHecke χ n f := by
    intro n x
    rw [eq_add x 0 (hT _ _ n (smul x hc)) (hT _ _ n hc) hc fun k => ?_, zero_smul, add_zero]
    rw [zero_mul, add_zero, act, act, mul_left_comm, Finset.mul_sum _ _ x]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> ring
  have ex : ∀ n, ∃ x : ℂ, maassHecke χ n f = x • f := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases eq_or_ne n 0 with rfl | h0
      · exact ⟨0, by rw [eq_add 0 0 (hT _ _ 0 hc) hc hc fun k => by simp [act]]; simp⟩
      rcases eq_or_ne n 1 with rfl | h1
      · exact ⟨1, by rw [eq_add 1 0 (hT _ _ 1 hc) hc hc fun k => by simp [act, rt]]; simp⟩
      obtain ⟨p, pp, m, rfl⟩ := Nat.exists_prime_and_dvd h1
      have hm : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul h0)) pp.one_lt
      obtain ⟨x, hx⟩ := ih m hm
      obtain ⟨y, hy⟩ := ih (m / p) ((Nat.div_le_self _ _).trans_lt hm)
      have := rel c p m hc pp
      rw [hx, hy, lin, hp p pp] at this
      refine ⟨x * b p - if p ∣ m then χ p * y else 0, ?_⟩
      rw [sub_smul, mul_smul, this]
      split_ifs <;> simp [mul_smul]
  have key : ∀ n (x : ℂ), maassHecke χ n f = x • f → ∀ m, b m * x = ∑ d ∈ (m.gcd n).divisors, χ d * b (m * n / d ^ 2) := by
    intro n x hx m
    rw [← act_nat χ c b hb, uniq _ _ _ (hT _ _ n hc) (hx ▸ smul x hc), hb]
    ring
  have all : ∀ n, maassHecke χ n f = b n • f := by
    intro n
    obtain ⟨x, hx⟩ := ex n
    have := key n x hx 1
    simp [b1] at this
    rw [hx, this]
  refine ⟨all, ?_, fun m n => key n _ (all n) m⟩
  have par := uniq _ _ _ ((hE t).1 f c hc).2.2 (hN.parity.2 ▸ smul ((-1 : ℂ) ^ e) hc)
  convert hc using 1
  funext n
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  all_goals rcases eq_or_ne k 0 with rfl | hk
  · simp [hc.1]
  · rw [ite_eq_right (by omega), Int.natAbs_natCast, hb, one_mul, mul_div_cancel_left₀ _ (rt_ne_zero₃ hk)]
  · simp [hc.1]
  · rw [ite_eq_left (by omega), Int.natAbs_neg, Int.natAbs_natCast, hb, mul_div_assoc, mul_div_cancel_left₀ _ (rt_ne_zero₃ hk)]
    exact (congrFun par k).symm

end MainClauses.ArithmeticGeometry.MaassFormsAdelic
