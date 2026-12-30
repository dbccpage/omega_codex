import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Place

namespace SteinbergForms.Abelian
open Filter Topology
open scoped NNReal Nat

theorem exists_pow_sub_pow {R : Type*} [CommRing R] (x y : R) (p : ℕ) : ∃ a b, x ^ p - y ^ p = (x - y) * (p * a + (x - y) * b) := by
  obtain ⟨b, e⟩ := sq_dvd_add_pow_sub_sub (x - y) y p
  rw [add_sub_cancel] at e
  exact ⟨y ^ (p - 1), b, by linear_combination e⟩

namespace QPlace
variable (P : QPlace) {I : Type*} {l : Filter I} {x y : I → Qbar} {a b : Qbar}

theorem p_ne_zero : (P.p : Qbar) ≠ 0 := mod_cast P.prime.ne_zero
theorem v_p_pos : 0 < P.v P.p := P.v.pos_iff.2 P.p_ne_zero
theorem v_natCast_le (k : ℕ) : P.v k ≤ 1 := P.v_le k

def Tends (l : Filter I) (x : I → Qbar) (a : Qbar) : Prop := Tendsto (fun i => P.v (x i - a)) l (𝓝 0)

variable {P}

theorem Tends.of_le {u : I → ℝ≥0} (h : Tendsto u l (𝓝 0)) (k : ∀ᶠ i in l, P.v (x i - a) ≤ u i) : P.Tends l x a :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (.of_forall fun _ => zero_le) k

theorem Tends.of_eq (h : ∀ᶠ i in l, x i = a) : P.Tends l x a := .of_le tendsto_const_nhds (h.mono fun _ e => by simp [e])
theorem Tends.const : P.Tends l (fun _ => a) a := .of_eq (by simp)

theorem Tends.add (h : P.Tends l x a) (k : P.Tends l y b) : P.Tends l (fun i => x i + y i) (a + b) :=
  .of_le (by simpa using Tendsto.max h k) (.of_forall fun i => by rw [add_sub_add_comm]; exact P.v.map_add ..)

theorem Tends.mul (h : P.Tends l x a) (k : P.Tends l y b) : P.Tends l (fun i => x i * y i) (a * b) := by
  have e : P.Tends l (fun i => (x i - a) * (y i - b)) 0 := by simpa [Tends] using Tendsto.mul h k
  have f : P.Tends l (fun i => (x i - a) * b) 0 := by simpa [Tends] using Tendsto.mul_const (P.v b) h
  have g : P.Tends l (fun i => (y i - b) * a) 0 := by simpa [Tends] using Tendsto.mul_const (P.v a) k
  convert ((e.add f).add g).add (.const (a := a * b)) using 1 <;> ring_nf

theorem Tends.sum {J : Type*} (s : Finset J) {x : J → I → Qbar} {a : J → Qbar} (h : ∀ j, P.Tends l (x j) (a j)) :
    P.Tends l (fun i => ∑ j ∈ s, x j i) (∑ j ∈ s, a j) := by
  induction s using Finset.cons_induction with
  | empty => exact .const
  | cons j s _ k => simpa using (h j).add k

theorem Tends.eventually (h : P.Tends l x a) {ε} (e : 0 < ε) : ∀ᶠ i in l, P.v (x i - a) < ε := Tendsto.eventually_lt_const e h

theorem Tends.v_lt [l.NeBot] (h : P.Tends l x a) {ε} (k : ∀ i, P.v (x i) < ε) : P.v a < ε := by
  obtain ⟨j⟩ := l.nonempty_of_neBot
  obtain ⟨i, e⟩ := (h.eventually (zero_le.trans_lt (k j))).exists
  simpa using P.v.map_sub_lt (k i) e

theorem Tends.mem_ring [l.NeBot] (h : P.Tends l x a) (k : ∀ i, x i ∈ P.ring) : a ∈ P.ring := by
  refine P.mem_ring.2 ⟨le_of_forall_gt fun ε e => h.v_lt fun i => (P.v_le ⟨_, k i⟩).trans_lt e, fun σ s => ?_⟩
  by_contra n
  obtain ⟨i, e⟩ := (h.eventually (P.v.pos_iff.2 (sub_ne_zero.2 n))).exists
  have f : P.Frobenius 0 σ := by simpa [Frobenius] using s.near
  simpa [(P.mem_ring.1 (k i)).2 σ s] using P.v.map_sub_lt e ((f.v_eq _).trans_lt e)

theorem v_pow_sub_le (ha : P.v a ≤ 1) (hb : P.v b ≤ 1) (k : ℕ) : P.v (a ^ k - b ^ k) ≤ P.v (a - b) :=
  (Valuation.integer.integers P.v).le_of_dvd (sub_dvd_pow_sub_pow (⟨a, ha⟩ : P.v.integer) ⟨b, hb⟩ k)

theorem v_pow_pow_sub_le (ha : P.v a ≤ 1) (hb : P.v b ≤ 1) (k : ℕ) : P.v (a ^ P.p ^ k - b ^ P.p ^ k) ≤ max (P.v P.p) (P.v (a - b)) ^ k := by
  induction k with
  | zero => simpa using P.v.map_sub_le ha hb
  | succ k h =>
    obtain ⟨c, d, e⟩ := exists_pow_sub_pow ((⟨a, ha⟩ : P.v.integer) ^ P.p ^ k) (⟨b, hb⟩ ^ P.p ^ k) P.p
    replace e := congrArg Subtype.val e
    push_cast at e
    rw [pow_succ, pow_mul, pow_mul, e, map_mul, pow_succ]
    refine mul_le_mul' h ((P.v.map_add ..).trans (max_le_max ?_ ?_)) <;> rw [map_mul]
    exacts [mul_le_of_le_one_right' c.2, (mul_le_of_le_one_right' d.2).trans (v_pow_sub_le ha hb _)]

theorem exists_pow_near (h : P.v a = 1) {ε} (e : 0 < ε) : ∃ k > 0, P.v (a ^ k - 1) < ε := by
  obtain ⟨y, n⟩ := P.exists_near h.le
  obtain ⟨r, p, f⟩ := P.exists_pow_eq_self (P.res y)
  have z : P.res y ≠ 0 := fun z => by simpa [h] using P.v.map_add_lt n (P.res_eq_zero.1 z)
  have q := Nat.one_lt_pow p.ne' P.prime.one_lt
  have u : P.res (y ^ (P.p ^ r - 1)) = P.res 1 := by rw [map_pow, pow_sub₀ _ z q.le, f]; simp [z]
  have l : P.v (a ^ (P.p ^ r - 1) - 1) < 1 := by
    simpa using P.v.map_add_lt ((v_pow_sub_le h.le (P.v_le y) (P.p ^ r - 1)).trans_lt n) (P.res_eq_res.1 u)
  obtain ⟨j, s⟩ := NNReal.exists_pow_lt_of_lt_one e (max_lt P.v_lt l)
  exact ⟨(P.p ^ r - 1) * P.p ^ j, Nat.mul_pos (by omega) (pow_pos P.prime.pos _), by
    simpa [pow_mul] using (v_pow_pow_sub_le (by simp [h]) (by simp) j).trans_lt s⟩

theorem tends_pow_factorial (h : P.v a = 1) : P.Tends atTop (fun m => a ^ m !) 1 := tendsto_order.2 ⟨by simp, fun ε e => by
  obtain ⟨k, p, l⟩ := exists_pow_near h e
  filter_upwards [eventually_ge_atTop k] with m g
  obtain ⟨c, f⟩ := Nat.dvd_factorial p g
  simpa [f, pow_mul] using (v_pow_sub_le (by simp [h]) (by simp) c).trans_lt l⟩

theorem tends_pow_pred (h : P.v a ≤ 1) : P.Tends atTop (fun m => a ^ (Nat.factorial m - 1)) (if P.v a = 1 then a⁻¹ else 0) := by
  split_ifs with e
  · have z : a ≠ 0 := by rintro rfl; simp at e
    simpa [pow_sub₀ _ z (Nat.factorial_pos _)] using (tends_pow_factorial e).mul (.const (a := a⁻¹))
  · simpa [Tends, Function.comp_def] using
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (h.lt_of_ne e)).comp ((tendsto_sub_atTop_nat 1).comp factorial_tendsto_atTop)

end QPlace
end SteinbergForms.Abelian
