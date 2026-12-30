import Gln.GaussianModel.RankTwo.Planes.Polynomials.Defs

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Filter Polynomial Finset Topology
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {α : Type} {P P' P'' R : (τ → Qbar) → Prop} {f g m m' : τ → Qbar[X]} {k n : τ → ℕ} {x : τ → Qbar} {Q : Width τ} {s t ε : ℝ} {a c c' : Qbar}
  {S T : τ → Qbar[X] → Qbar[X]}

namespace Width

instance : (N τ).Linear := ⟨1, by simp⟩
instance [Q.Linear] (n) : (Q.times n).Linear := ⟨Linear.short.mul _⟩

variable (Q)

theorem ratio_len (h : 0 ≤ t) : Q.Ratio (Q.len t) t := Q.ratio_floor h

theorem len_mono (l : s ≤ t) (i) : Q.len s i ≤ Q.len t i := by unfold len; gcongr

@[simp] theorem len_zero (i) : Q.len 0 i = 0 := by simp [len]

theorem len_nat (n : ℕ) (i) : Q.len n i = n * Q i := by rw [len, ← Nat.cast_mul, Nat.floor_natCast]

theorem short_len [Q.Linear] (t) : Short (Q.len t) :=
  (Linear.short.mul ⌈t⌉₊).mono (.of_forall fun i => (Q.len_mono (Nat.le_ceil t) i).trans_eq (Q.len_nat ..))

theorem le_len (h : Q.Ratio n s) (l : s < t) : ∀ᶠ i in τ.𝒰, n i ≤ Q.len t i :=
  (h.eventually_le_const l).mono fun i h => Nat.le_floor ((div_le_iff₀ (mod_cast Q.pos i)).1 h)

theorem short_of_ratio [Q.Linear] (h : Q.Ratio n t) : Short n := (Q.short_len _).mono (Q.le_len h (lt_add_one t))

theorem ratio_scale [Q.Linear] : (N τ).Ratio Q Q.scale := tendsto_nhds_limUnder (Linear.short (Q := Q)).exists_ratio

theorem scale_nonneg [Q.Linear] : 0 ≤ Q.scale := ge_of_tendsto' Q.ratio_scale fun _ => by positivity

theorem ratio_N [Q.Linear] (h : Q.Ratio n t) : (N τ).Ratio n (t * Q.scale) :=
  (Tendsto.mul h Q.ratio_scale).congr fun i => div_mul_div_cancel₀ (mod_cast (Q.pos i).ne')

@[simp] theorem scale_N : (N τ).scale = 1 := (tendsto_const_nhds.congr fun i => (div_self (mod_cast (τ.N_pos i).ne')).symm).limUnder_eq

@[simp] theorem scale_times [Q.Linear] (n : ℕ+) : (Q.times n).scale = n * Q.scale :=
  ((Tendsto.const_mul (n : ℝ) Q.ratio_scale).congr fun i => by simp [mul_div_assoc]).limUnder_eq

end Width

namespace Coeffs

theorem mono (h : Coeffs P f) (l : ∀ x, P x → P' x) : Coeffs P' f := fun n => l _ (h n)

variable [SumClosed P]

theorem congr (h : Coeffs P f) (e : ∀ᶠ i in τ.𝒰, f i = g i) : Coeffs P g := fun n => SumClosed.congr (h n) (e.mono fun _ e => by rw [e])

theorem zero : Coeffs P fun _ => 0 := fun _ => SumClosed.zero

theorem add (h : Coeffs P f) (h' : Coeffs P g) : Coeffs P fun i => f i + g i := fun n => by simpa using SumClosed.add (h n) (h' n)

theorem neg (h : Coeffs P f) : Coeffs P fun i => -f i := fun n => by simpa using SumClosed.neg (h n)

theorem sub (h : Coeffs P f) (h' : Coeffs P g) : Coeffs P fun i => f i - g i := fun n => by simpa using SumClosed.sub (h n) (h' n)

theorem const (h : P x) : Coeffs P fun i => C (x i) := fun n => by simpa only [coeff_C] using SumClosed.ite (fun _ => h) fun _ => SumClosed.zero

theorem X_pow_mul (h : Coeffs P f) (k : τ → ℕ) : Coeffs P fun i => X ^ k i * f i := fun n => by
  simpa only [coeff_X_pow_mul'] using SumClosed.ite (fun _ => h _) fun _ => SumClosed.zero

theorem _root_.RankTwoForms.Planes.coeff_modByMonic_X_pow (p : Qbar[X]) (k n) : (p %ₘ X ^ k).coeff n = if n < k then p.coeff n else 0 := by
  split_ifs with h
  · simp [modByMonic_eq_sub_mul_div, coeff_X_pow_mul', h.not_ge]
  · exact coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ (monic_X_pow k)).trans_le (by simpa using h))

theorem cut (h : Coeffs P f) (k : τ → ℕ) : Coeffs P fun i => f i %ₘ X ^ k i := fun n => by
  simpa only [coeff_modByMonic_X_pow] using SumClosed.ite (fun _ => h _) fun _ => SumClosed.zero

theorem sum {f : τ → ℕ → Qbar[X]} (s : Short k) (h : ∀ j : τ → ℕ, (∀ᶠ i in τ.𝒰, j i ≤ k i) → Coeffs P fun i => f i (j i)) :
    Coeffs P fun i => ∑ j ∈ range (k i + 1), f i j := fun n => by
  obtain ⟨C, s⟩ := s.add (.const 1)
  simp only [finsetSum_coeff]
  refine SumClosed.long_sum (ι := fun _ => ℕ) (((Scale.Poly.const C).mul .N).mono (by simpa using s)) fun x e => ?_
  obtain ⟨j, e⟩ := e.choice
  exact SumClosed.congr (h j (e.mono fun _ h => mem_range_succ_iff.1 h.1) n) (e.mono fun _ h => h.2)

theorem mul (h : Coeffs P' f) (h' : Coeffs P'' g) (s : Short fun i => (f i).natDegree) (m : ∀ x y, P' x → P'' y → P fun i => x i * y i) :
    Coeffs P fun i => f i * g i := by
  refine (sum (f := fun i j => X ^ j * (C ((f i).coeff j) * g i)) s fun j _ => X_pow_mul (fun n => ?_) j).congr (.of_forall fun i => ?_)
  · simpa using m _ _ (h j) (h' n)
  · conv_rhs => rw [(f i).as_sum_range_C_mul_X_pow, sum_mul]
    exact sum_congr rfl fun _ _ => by ring

end Coeffs

instance : PolyClosed (Adm (τ := τ)) := ⟨Adm.choose⟩

@[simp] theorem Powers.adm (c) : Powers (Adm (τ := τ)) c := fun _ => Adm.pow c

@[simp] theorem distinct_adm : Distinct (Adm (τ := τ)) c c' ↔ c ≠ c' := by simp [Distinct]

namespace IsPoly

theorem mono (h : IsPoly P f) (l : ∀ x, P x → P' x) : IsPoly P' f := ⟨h.1, h.2.mono l⟩

variable [RingClosed R]

theorem congr (h : IsPoly R f) (e : ∀ᶠ i in τ.𝒰, f i = g i) : IsPoly R g := ⟨h.1.mono (e.mono fun _ e => by rw [e]), h.2.congr e⟩

theorem const (h : R x) : IsPoly R fun i => C (x i) := ⟨by simpa using .const 0, .const h⟩

theorem one : IsPoly R fun _ => 1 := const RingClosed.one

theorem zero : IsPoly R fun _ => 0 := ⟨.const 0, .zero⟩

theorem X_pow (h : Short n) : IsPoly R fun i => X ^ n i := ⟨by simpa, by simpa using (one (R := R)).2.X_pow_mul n⟩

theorem add (h : IsPoly R f) (h' : IsPoly R g) : IsPoly R fun i => f i + g i :=
  ⟨(h.1.add h'.1).mono (.of_forall fun _ => (natDegree_add_le ..).trans (by omega)), h.2.add h'.2⟩

theorem neg (h : IsPoly R f) : IsPoly R fun i => -f i := ⟨by simpa using h.1, h.2.neg⟩

theorem sub (h : IsPoly R f) (h' : IsPoly R g) : IsPoly R fun i => f i - g i := by simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul (h : IsPoly R f) (h' : IsPoly R g) : IsPoly R fun i => f i * g i :=
  ⟨(h.1.add h'.1).mono (.of_forall fun _ => natDegree_mul_le), h.2.mul h'.2 h.1 fun _ _ => RingClosed.mul⟩

theorem prod {s : Finset α} {f : α → τ → Qbar[X]} (h : ∀ j ∈ s, IsPoly R (f j)) : IsPoly R fun i => ∏ j ∈ s, f j i := by
  simpa only [prod_fn] using prod_induction f (IsPoly R) (fun _ _ => mul) one h

theorem sum {f : τ → ℕ → Qbar[X]} (s : Short k) (h : ∀ j, Short j → IsPoly R fun i => f i (j i)) : IsPoly R fun i => ∑ j ∈ range (k i + 1), f i j := by
  choose j m l using fun i => (range (k i + 1)).exists_max_image (fun j => (f i j).natDegree) (by simp)
  exact ⟨(h j (s.mono (.of_forall fun i => mem_range_succ_iff.1 (m i)))).1.mono (.of_forall fun i => natDegree_sum_le_of_forall_le _ _ (l i)),
    .sum s fun j l => (h j (s.mono l)).2⟩

end IsPoly

namespace IsOper

theorem id : IsOper R fun _ p => p := ⟨fun _ => LinearMap.id.isLinear, fun h => h⟩

theorem comp (h : IsOper R T) (h' : IsOper R S) : IsOper R fun i p => T i (S i p) :=
  ⟨fun i => (((h.1 i).mk' _).comp ((h'.1 i).mk' _)).isLinear, fun k => h.2 (h'.2 k)⟩

theorem congr (h : IsOper R T) (e : ∀ i p, T i p = S i p) : IsOper R S := funext₂ e ▸ h

variable [RingClosed R]

theorem of_monomials (l : ∀ i, IsLinearMap Qbar (T i)) (h : ∀ n, Short n → IsPoly R fun i => T i (X ^ n i)) : IsOper R T := by
  refine ⟨l, fun {f} k => (IsPoly.sum (f := fun i j => C ((f i).coeff j) * T i (X ^ j)) k.1 fun j s => .mul (.const (k.2 j)) (h j s)).congr (.of_forall fun i => ?_)⟩
  conv_rhs => rw [(f i).as_sum_range_C_mul_X_pow, ← (l i).mk'_apply, map_sum]
  simp [← smul_eq_C_mul]

theorem mul (h : IsPoly R f) : IsOper R fun i p => f i * p := ⟨fun i => (LinearMap.mulLeft Qbar (f i)).isLinear, h.mul⟩

theorem add (h : IsOper R T) (h' : IsOper R S) : IsOper R fun i p => T i p + S i p :=
  ⟨fun i => ((h.1 i).mk' _ + (h'.1 i).mk' _).isLinear, fun k => (h.2 k).add (h'.2 k)⟩

theorem sub (h : IsOper R T) (h' : IsOper R S) : IsOper R fun i p => T i p - S i p :=
  ⟨fun i => ((h.1 i).mk' _ - (h'.1 i).mk' _).isLinear, fun k => (h.2 k).sub (h'.2 k)⟩

theorem zero : IsOper R fun _ _ => 0 := by simpa using (id (R := R)).sub id

theorem sum {s : Finset α} {T : α → τ → Qbar[X] → Qbar[X]} (h : ∀ j ∈ s, IsOper R (T j)) : IsOper R fun i p => ∑ j ∈ s, T j i p := by
  simpa only [sum_fn] using sum_induction T (IsOper R) (fun _ _ => add) zero h

theorem cut (n : τ → ℕ) : IsOper R fun i p => p %ₘ X ^ n i :=
  ⟨fun _ => (modByMonicHom _).isLinear, fun h => ⟨h.1.mono (.of_forall fun _ => natDegree_modByMonic_le_left), h.2.cut n⟩⟩

theorem entries (h : IsOper R T) (s : Short n) : Entries R (operMatrix k n T) :=
  .of_nat (fun i u v => (T i (X ^ v)).coeff u) fun u _ _ l => (h.2 (.X_pow (s.mono (l.mono fun _ => le_of_lt)))).2 u

end IsOper

variable [PolyClosed R]

theorem IsPoly.choose (h : Short n) (k : τ → ℕ) : IsPoly R fun i => ((n i).choose (k i) : Qbar[X]) := .const (PolyClosed.choose h k)

variable (R) in
def powerRing : Subring Qbar[X] where
  carrier := {g | ∀ ⦃n⦄, Short n → IsPoly R fun i => g ^ n i}
  one_mem' _ _ := by simpa using .one
  mul_mem' h h' _ s := by simpa only [mul_pow] using (h s).mul (h' s)
  zero_mem' n _ := by simpa [zero_pow_eq] using IsPoly.const (SumClosed.ite (P := R) (p := (n · = 0)) (fun _ => RingClosed.one) fun _ => SumClosed.zero)
  add_mem' h h' n s := by
    simp only [add_pow]
    exact .sum s fun j k => ((h k).mul (h' (s.mono (.of_forall fun _ => Nat.sub_le ..)))).mul (.choose s j)
  neg_mem' h n s := (τ.𝒰.em (Even <| n ·)).elim (fun e => (h s).congr (e.mono fun _ e => (e.neg_pow _).symm))
    fun e => (h s).neg.congr (e.mono fun _ e => ((Nat.not_even_iff_odd.1 e).neg_pow _).symm)

theorem IsPoly.pow {g} (h : g ∈ powerRing R) (s : Short n) : IsPoly R fun i => g ^ n i := h s

@[simp] theorem X_mem_powerRing : X ∈ powerRing R := fun _ => .X_pow

@[simp] theorem C_mem_powerRing : C c ∈ powerRing R ↔ Powers R c :=
  ⟨fun h _ s => by simpa only [← C_pow, coeff_C_zero] using (h s).2 fun _ => 0, fun h _ s => by simpa using IsPoly.const (h s)⟩

theorem mem_powerRing {g : Qbar[X]} (h : ∀ n, Powers R (g.coeff n)) : g ∈ powerRing R :=
  g.as_sum_range_C_mul_X_pow ▸ sum_mem fun n _ => mul_mem (C_mem_powerRing.2 (h n)) (pow_mem X_mem_powerRing _)

namespace Powers

theorem mem (h : Powers R c) : C c ∈ powerRing R := C_mem_powerRing.2 h
@[simp] theorem int (n : ℤ) : Powers R n := C_mem_powerRing.1 (by simp)
@[simp] theorem nat (n : ℕ) : Powers R n := by simpa using int (R := R) n
@[simp] theorem zero : Powers R 0 := by simpa using nat (R := R) 0
@[simp] theorem one : Powers R 1 := by simpa using nat (R := R) 1
theorem add (h : Powers R c) (h' : Powers R c') : Powers R (c + c') := C_mem_powerRing.1 (by simpa using add_mem h.mem h'.mem)
theorem mul (h : Powers R c) (h' : Powers R c') : Powers R (c * c') := C_mem_powerRing.1 (by simpa using mul_mem h.mem h'.mem)
theorem sub (h : Powers R c) (h' : Powers R c') : Powers R (c - c') := C_mem_powerRing.1 (by simpa using sub_mem h.mem h'.mem)
theorem neg (h : Powers R c) : Powers R (-c) := by simpa using zero.sub h

end Powers

theorem Distinct.symm (h : Distinct R c c') : Distinct R c' c := ⟨h.1.symm, by simpa [← inv_neg] using h.2.neg⟩

namespace IsOper

theorem subst {g} (h : g ∈ powerRing R) : IsOper R fun _ p => p.comp g := of_monomials (fun _ => ⟨by simp, by simp⟩) fun _ s => by simpa using h s

theorem affine (h : Powers R a) (h' : Powers R c) : IsOper R fun _ p => p.comp (C a * X + C c) := subst (add_mem (mul_mem h.mem X_mem_powerRing) h'.mem)

theorem taylor (h : Powers R c) : IsOper R fun _ p => taylor c p := subst (add_mem X_mem_powerRing h.mem)

theorem jet (h : Powers R c) (n : τ → ℕ) : IsOper R fun i p => Polynomial.taylor c p %ₘ X ^ n i := (cut n).comp (taylor h)

end IsOper

theorem divByMonic_linear {m : Qbar[X]} (h : m.Monic) : IsLinearMap Qbar fun p : Qbar[X] => p /ₘ m := by
  have e p : m * (p /ₘ m) = p - p %ₘ m := eq_sub_of_add_eq' (modByMonic_add_div ..)
  constructor <;> intros <;> apply mul_left_cancel₀ h.ne_zero
  · simp only [mul_add, e, add_modByMonic]; ring
  · simp only [mul_smul_comm, e, smul_modByMonic, smul_sub]

theorem taylor_div_mod (c : Qbar) (p : Qbar[X]) (n : ℕ) :
    taylor c p /ₘ X ^ n = taylor c (p /ₘ (X - C c) ^ n) ∧ taylor c p %ₘ X ^ n = taylor c (p %ₘ (X - C c) ^ n) := by
  have e : taylor c ((X - C c) ^ n) = X ^ n := by simp [taylor_apply]
  refine div_modByMonic_unique _ _ (monic_X_pow n) ⟨?_, ?_⟩
  · rw [← e, ← taylor_mul, ← map_add, modByMonic_add_div]
  · rw [← e, degree_taylor, degree_taylor]; exact degree_modByMonic_lt p ((monic_X_sub_C c).pow n)

namespace IsMonic

theorem rem (h : IsMonic R Q m t) : IsOper R fun i p => p %ₘ m i :=
  (IsOper.id.sub ((IsOper.mul h.poly).comp h.quo)).congr fun _ _ => (modByMonic_eq_sub_mul_div ..).symm

omit [PolyClosed R] in
theorem nonneg (h : IsMonic R Q m t) : 0 ≤ t := ge_of_tendsto' h.ratio fun _ => by positivity

theorem one : IsMonic R Q (fun _ => 1) 0 := ⟨by simp, .one, by simpa using .id, by simpa only [natDegree_one] using Q.ratio_const 0⟩

theorem mul (h : IsMonic R Q m s) (h' : IsMonic R Q m' t) : IsMonic R Q (fun i => m i * m' i) (s + t) := by
  have k i := (h.1 i).mul (h'.1 i)
  refine ⟨k, h.2.mul h'.2, (h'.3.comp h.3).congr fun i p => ?_, by simpa only [(h.1 _).natDegree_mul (h'.1 _)] using Q.ratio_add h.4 h'.4⟩
  have l := degree_modByMonic_lt p (k i)
  conv_lhs => rw [← modByMonic_add_div p (m i * m' i), (h.3.1 i).1, (h'.3.1 i).1]
  simp only [mul_assoc, mul_divByMonic_cancel_left _ (h.1 i), mul_divByMonic_cancel_left _ (h'.1 i), add_eq_right]
  by_cases z : (p %ₘ (m i * m' i)).degree < (m i).degree
  · simp [(divByMonic_eq_zero_iff (h.1 i)).2 z]
  rw [← degree_add_divByMonic (h.1 i) (not_lt.1 z), degree_mul] at l
  exact (divByMonic_eq_zero_iff (h'.1 i)).2 (lt_of_add_lt_add_left l)

theorem prod {s : Finset α} {m : α → τ → Qbar[X]} {t : α → ℝ} (h : ∀ j ∈ s, IsMonic R Q (m j) (t j)) :
    IsMonic R Q (fun i => ∏ j ∈ s, m j i) (∑ j ∈ s, t j) := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons j s _ k => rw [forall_mem_cons] at h; simpa only [prod_cons, sum_cons] using h.1.mul (k h.2)

variable [Q.Linear]

theorem X_pow (h : Q.Ratio n t) : IsMonic R Q (fun i => X ^ n i) t := by
  refine ⟨fun _ => monic_X_pow _, .X_pow (Q.short_of_ratio h), ⟨fun _ => divByMonic_linear (monic_X_pow _), fun {f} k =>
    ⟨k.1.mono (by simp [natDegree_divByMonic]), fun j => SumClosed.congr (k.2 fun i => j i + n i) (.of_forall fun i => ?_)⟩⟩, by simpa only [natDegree_X_pow]⟩
  conv_lhs => rw [← modByMonic_add_div (f i) (X ^ n i)]
  simp [coeff_modByMonic_X_pow]

theorem pow (p : Powers R c) (h : Q.Ratio n t) : IsMonic R Q (fun i => (X - C c) ^ n i) t :=
  ⟨fun _ => (monic_X_sub_C c).pow _, .pow (sub_mem X_mem_powerRing p.mem) (Q.short_of_ratio h),
    ((IsOper.taylor p.neg).comp ((X_pow h).quo.comp (.taylor p))).congr fun i p => by simp [(taylor_div_mod ..).1, taylor_taylor],
    by simpa only [natDegree_pow, natDegree_X_sub_C, mul_one]⟩

theorem root (p : Powers R c) (h : 0 ≤ ε) : IsMonic R Q (Q.root c ε) ε := pow p (Q.ratio_len h)

theorem equation {s : Finset α} {c : α → Qbar} {ε : α → ℝ} (p : ∀ j ∈ s, Powers R (c j)) (h : ∀ j ∈ s, 0 ≤ ε j) :
    IsMonic R Q (Q.equation s c ε) (∑ j ∈ s, ε j) := prod fun j m => root (p j m) (h j m)

end IsMonic

theorem exists_add_pow {a b : Qbar[X]} (h : a ∈ powerRing R) (h' : b ∈ powerRing R) (s : Short n) (s' : Short k) :
    ∃ u v, IsPoly R u ∧ IsPoly R v ∧ ∀ i, u i * a ^ n i + v i * b ^ k i = (a + b) ^ (n i + k i) := by
  have sub {j : τ → ℕ} (h : Short j) (l : τ → ℕ) : Short fun i => j i - l i := h.mono (.of_forall fun _ => Nat.sub_le ..)
  have c (p : τ → Prop) [DecidablePred p] (j : τ → ℕ) := IsPoly.const (SumClosed.ite (P := R) (p := p) (fun _ => PolyClosed.choose (s.add s') j) fun _ => SumClosed.zero)
  refine ⟨_, _, .sum (f := fun i j => C (if n i ≤ j then ((n i + k i).choose j : Qbar) else 0) * (a ^ (j - n i) * b ^ (n i + k i - j))) (s.add s')
    fun j t => (c _ j).mul ((h (sub t _)).mul (h' (sub (s.add s') _))),
    .sum (f := fun i j => C (if ¬n i ≤ j then ((n i + k i).choose j : Qbar) else 0) * (a ^ j * b ^ (n i - j))) (s.add s')
    fun j t => (c _ j).mul ((h t).mul (h' (sub s _))), fun i => ?_⟩
  rw [add_pow, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases l : n i ≤ j
  · rw [← pow_sub_mul_pow a l]; simp [l]; ring
  · rw [show n i + k i - j = n i - j + k i by omega]; simp [l]; ring

namespace Bezout

omit [PolyClosed R] in
theorem symm : Bezout R f g → Bezout R g f | ⟨u, v, h, h', e⟩ => ⟨v, u, h', h, fun i => (add_comm ..).trans (e i)⟩

theorem one : Bezout R f fun _ => 1 := ⟨_, _, .zero, .one, by simp⟩

theorem mul (p : IsPoly R m) : Bezout R f m → Bezout R f m' → Bezout R f fun i => m i * m' i
  | ⟨_, v, a, b, e⟩, ⟨_, _, a', b', e'⟩ => ⟨_, _, a.add ((b.mul p).mul a'), b.mul b', fun i => by linear_combination e i + v i * m i * e' i⟩

theorem prod {s : Finset α} {m : α → τ → Qbar[X]} (p : ∀ j ∈ s, IsPoly R (m j)) (h : ∀ j ∈ s, Bezout R f (m j)) : Bezout R f fun i => ∏ j ∈ s, m j i := by
  induction s using Finset.cons_induction with
  | empty => exact one
  | cons j s _ k => rw [forall_mem_cons] at h p; simpa only [prod_cons] using h.1.mul p.1 (k p.2 h.2)

theorem pow (p : Powers R c) (p' : Powers R c') (d : Distinct R c c') (s : Short n) (s' : Short k) :
    Bezout R (fun i => (X - C c) ^ n i) fun i => (X - C c') ^ k i := by
  obtain ⟨u, v, a, b, e⟩ := exists_add_pow (mul_mem d.2.neg.mem (sub_mem X_mem_powerRing p.mem)) (mul_mem d.2.mem (sub_mem X_mem_powerRing p'.mem)) s s'
  have one : C (-(c - c')⁻¹) * (X - C c) + C (c - c')⁻¹ * (X - C c') = 1 := by
    rw [← C_1, ← inv_mul_cancel₀ (sub_ne_zero.2 d.1), C_mul, C_sub, C_neg]; ring
  exact ⟨_, _, a.mul (d.2.neg.mem s), b.mul (d.2.mem s'), fun i => by simpa only [one, one_pow, mul_pow, mul_assoc] using e i⟩

variable [Q.Linear]

theorem root (p : Powers R c) (p' : Powers R c') (d : Distinct R c c') : Bezout R (Q.root c s) (Q.root c' t) := pow p p' d (Q.short_len s) (Q.short_len t)

theorem _root_.RankTwoForms.Planes.IsPoly.root (p : Powers R c) : IsPoly R (Q.root c t) := .pow (sub_mem X_mem_powerRing p.mem) (Q.short_len t)

theorem root_equation {s : Finset α} {c : α → Qbar} {ε : α → ℝ} (p : Powers R a) (p' : ∀ j ∈ s, Powers R (c j)) (d : ∀ j ∈ s, Distinct R a (c j)) :
    Bezout R (Q.root a t) (Q.equation s c ε) := prod (fun j m => .root (p' j m)) fun j m => root p (p' j m) (d j m)

theorem equation {β : Type} {s : Finset α} {s' : Finset β} {c c' ε ε'} (p : ∀ j ∈ s, Powers R (c j)) (p' : ∀ k ∈ s', Powers R (c' k))
    (d : ∀ j ∈ s, ∀ k ∈ s', Distinct R (c j) (c' k)) : Bezout R (Q.equation s c ε) (Q.equation s' c' ε') :=
  (prod (fun j m => .root (p j m)) fun j m => (root_equation (p j m) p' (d j m)).symm).symm

end Bezout

theorem exists_idempotents {s : Finset α} {m : α → τ → Qbar[X]} (p : ∀ j ∈ s, IsPoly R (m j)) (d : (s : Set α).Pairwise fun j k => Bezout R (m j) (m k)) :
    ∃ e : α → τ → Qbar[X], (∀ j ∈ s, IsPoly R (e j)) ∧ ∀ i (q : α → Qbar[X]), ∀ k ∈ s, m k i ∣ ∑ j ∈ s, e j i * q j - q k := by
  classical
  choose! u v _ b e using fun j (h : j ∈ s) => Bezout.prod (s := s.erase j) (fun k l => p k (mem_of_mem_erase l))
    fun k l => d h (mem_of_mem_erase l) (ne_of_mem_erase l).symm
  refine ⟨fun j i => v j i * ∏ k ∈ s.erase j, m k i, fun j h => (b j h).mul (.prod fun k l => p k (mem_of_mem_erase l)), fun i q k h => ?_⟩
  rw [← sum_erase_add _ _ h, add_sub_assoc]
  exact dvd_add (dvd_sum fun j l => ((dvd_prod_of_mem (m · i) (mem_erase.2 ⟨(ne_of_mem_erase l).symm, h⟩)).mul_left _).mul_right _)
    ⟨-u k i * q k, by linear_combination q k * e k h i⟩

theorem modByMonic_eq_of_forall {s : Finset α} {m : α → τ → Qbar[X]} (d : (s : Set α).Pairwise fun j k => Bezout P (m j) (m k)) {i} {p q : Qbar[X]}
    (o : ∀ j ∈ s, (m j i).Monic) (h : ∀ j ∈ s, m j i ∣ p - q) : p %ₘ ∏ j ∈ s, m j i = q %ₘ ∏ j ∈ s, m j i :=
  modByMonic_eq_of_dvd_sub (monic_prod_of_monic _ _ o) (prod_dvd_of_coprime (d.mono' fun _ _ ⟨_, _, _, _, e⟩ => ⟨_, _, e i⟩) h)

theorem exists_hermite_opers {s : Finset α} {c : α → Qbar} {n : α → τ → ℕ} (p : ∀ j ∈ s, Powers R (c j)) (l : ∀ j ∈ s, Short (n j))
    (d : (s : Set α).Pairwise fun j k => Distinct R (c j) (c k)) : ∃ T : α → τ → Qbar[X] → Qbar[X], (∀ j ∈ s, IsOper R (T j)) ∧
      ∀ i (f : Qbar[X]), f.degree < (∑ j ∈ s, n j i : ℕ) → ∑ j ∈ s, T j i (taylor (c j) f %ₘ X ^ n j i) = f := by
  choose! t r using fun j h => (l j h).exists_ratio
  have m j (h : j ∈ s) := IsMonic.pow (p j h) (r j h)
  have b : (s : Set α).Pairwise fun j k => Bezout R (fun i => (X - C (c j)) ^ n j i) fun i => (X - C (c k)) ^ n k i :=
    fun j h k h' n => .pow (p j h) (p k h') (d h h' n) (l j h) (l k h')
  obtain ⟨e, q, h⟩ := exists_idempotents (fun j h => (m j h).poly) b
  refine ⟨fun j i f => (e j i * taylor (-c j) f) %ₘ ∏ j ∈ s, (X - C (c j)) ^ n j i,
    fun j h => (IsMonic.prod m).rem.comp ((IsOper.mul (q j h)).comp (.taylor (p j h).neg)), fun i f low => ?_⟩
  simp only [(taylor_div_mod ..).2, taylor_taylor, neg_add_cancel, taylor_zero]
  refine (map_sum (modByMonicHom _) ..).symm.trans ((modByMonic_eq_of_forall b (fun j h => (m j h).1 i) fun k l => ?_).trans
    ((modByMonic_eq_self_iff ((IsMonic.prod m).1 i)).2 (by simpa [degree_prod] using low)))
  exact (dvd_add (h i (fun j => f %ₘ (X - C (c j)) ^ n j i) k l) (dvd_modByMonic_sub f _)).trans (dvd_of_eq (by ring))

end RankTwoForms.Planes
