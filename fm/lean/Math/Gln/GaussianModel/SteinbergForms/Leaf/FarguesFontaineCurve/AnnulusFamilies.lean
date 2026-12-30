import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.Logarithm

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
namespace Curve
variable [SteinbergRankThree.Datum] {S : Type} {ρ r r' u : ℝ} {ε C : ℝ≥0}

theorem teich_sum (p : 0 < ρ) {ι} (I : Finset ι) {a : ι → Tilted} (h : ∀ i ∈ I, ‖a i‖₊ ≤ C) : gauss ρ (∑ i ∈ I, teich (a i) - teich (∑ i ∈ I, a i)) ≤ pw ρ * C := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons j I _ i =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sum_cons, Finset.sum_cons]; refine val_trans _ (teich (a j) + teich (∑ i ∈ I, a i)) (by simpa using i h.2) ?_
    grw [Valuation.map_sub_swap, teich_add p]; exact mul_le_mul' le_rfl (max_le h.1 (NormedField.valuation.map_sum_le h.2))
theorem teich_neg (p : 0 < ρ) (a) : gauss ρ (teich (-a) + teich a) ≤ pw ρ * ‖a‖₊ := by simpa [-neg_add_rev] using teich_add p (-a) a
theorem le_of_le_max_negPower_mul (p : 0 < ρ) (h : ε ≤ max (pw ρ * ε) C) : ε ≤ C :=
  not_lt.1 fun l => h.not_gt (max_lt (mul_lt_of_lt_one_left l.pos (powNeg_lt_one_iff.2 p)) l)
theorem gauss_ell_sub (p : 0 < ρ) (a) : gauss ρ (ℓ - teich a) = max (pw ρ) ‖a‖₊ := by
  have : ‖a‖₊ ≤ gauss ρ (ℓ - teich a) := le_of_le_max_negPower_mul p <| by
    grw [← teich_neg p, ← Valuation.map_add]
    simpa [digits, Nat.cast_smul_eq_nsmul] using (digits_le p (I := {0, 1}) (a := Function.update 1 0 (-a))).1 le_rfl 0 (by simp)
  rw [← gauss_ell p]; exact le_antisymm (by grw [Valuation.map_sub, gauss_teich]) (max_le (val_le _ _ le_rfl (by simpa)) this)
omit [SteinbergRankThree.Datum] in
theorem val_geom {A} [CommRing A] (v : Valuation A ℝ≥0) {p : ℕ} (h : p.Prime) {x} (l : v x ≤ 1) : v (∑ i ∈ .range p, (x + 1) ^ i - p - x ^ (p - 1)) ≤ v p * v x := by
  have := congr(Polynomial.eval x $(Polynomial.geom_sum_X_comp_X_add_one_eq_sum (R := A) p))
  simp only [Polynomial.eval_comp, Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_natCast] at this
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h.two_le
  convert v.map_sum_le (s := .range k) (f := fun i => (k + 2).choose (i + 2) * x ^ (i + 1)) fun i m => ?_ using 2
  · rw [this, Finset.sum_range_succ, Finset.sum_range_succ']; simp; ring
  obtain ⟨c, e⟩ := h.dvd_choose_self (k := i + 2) (by simp) (by simpa using m)
  grw [e, Nat.cast_mul, map_mul, map_mul, val_nat v c, mul_one, map_pow, pow_le_of_le_one (by simp) l (by simp)]

variable {y : Roots ℂ_[ℓ]}
def xi (y : Roots ℂ_[ℓ]) : Curve := ∑ i ∈ .range ℓ, ex ((ℓ : ℚ_[ℓ])⁻¹ • y) ^ i
def spot (y : Roots ℂ_[ℓ]) : Tilted := -(tilt ((ℓ : ℚ_[ℓ])⁻¹ • y) - 1) ^ (ℓ - 1)
theorem xi_mul (y) : xi y * (ex ((ℓ : ℚ_[ℓ])⁻¹ • y) - 1) = ex y - 1 := by rw [xi, geom_sum_mul, ← ex_nsmul, smul_inv_smul₀ ell_ne]
theorem tilt_root (y : Roots ℂ_[ℓ]) : (tilt ((ℓ : ℚ_[ℓ])⁻¹ • y) - 1) ^ ℓ = tilt y - 1 := by rw [sub_pow_char, one_pow, ← tilt_nsmul, smul_inv_smul₀ ell_ne]
theorem pow_eq_negPower_iff : C ^ ℓ = pw (ℓ * u) ↔ C = pw u := by rw [mul_comm, ← negPower_pow, pow_left_inj₀ (by simp) (by simp) prime.ne_zero]
theorem nnnorm_root (e : ‖y‖₊ = pw (ℓ * u)) : ‖(ℓ : ℚ_[ℓ])⁻¹ • y‖₊ = pw u := by rwa [← nnnorm_tilt_sub, ← tilt_root, nnnorm_pow, nnnorm_tilt_sub, pow_eq_negPower_iff] at e
theorem nnnorm_spot (o : y ≠ 0) : ‖spot y‖₊ = pw y.size := by
  obtain ⟨u, -, e, s⟩ := exists_size o
  simp [spot, nnnorm_root e, s, negPower_pow, Nat.cast_pred prime.pos, mul_comm]
theorem ne_of_size (p : 0 < y.size) : y ≠ 0 := by rintro rfl; simp at p
theorem xi_sub (p : 0 < r) (a : r ≤ y.size) (b : r ≤ ρ) : gauss ρ (xi y - (ℓ - teich (spot y))) ≤ pw (r / ℓ ^ 2) * gauss ρ (ℓ - teich (spot y)) := by
  have := two_le
  have q := p.trans_le b
  obtain ⟨u, o, e, s⟩ := exists_size (ne_of_size (p.trans_le a))
  obtain ⟨u, rfl⟩ := exists_ell_mul u
  have e := nnnorm_root e
  rw [gauss_ell_sub q, mul_max, xi, spot]
  generalize (ℓ : ℚ_[ℓ])⁻¹ • y = x at e
  have k : pw ρ ≤ pw (r / ℓ ^ 2) := negPower_anti ((div_le_self p.le (by nlinarith)).trans b)
  have l : pw u ≤ pw (r / ℓ ^ 2) := negPower_anti ((div_le_iff₀ (by positivity)).2 (by linarith))
  have one : pw (r / ℓ ^ 2) ≤ 1 := negPower_le_one.2 (by positivity)
  have X := (ex_sub_one q x).trans (max_le k (e.trans_le (l.trans' (negPower_anti (by nlinarith)))))
  have A := (val_geom _ prime (X.trans one)).trans (mul_le_mul' (gauss_ell q).le X)
  have B : gauss ρ ((ex x - 1) ^ (ℓ - 1) - teich (tilt x - 1) ^ (ℓ - 1)) ≤ pw ρ * pw (r / ℓ ^ 2) := by
    refine (val_pow_sub_pow _ (X.trans one) (by simpa [e] using o.le) _).trans ?_
    obtain ⟨c, h⟩ := (tilt x - 1).exists_root
    rw [← nnnorm_tilt_sub, ← h, nnnorm_pow, pow_eq_negPower_iff] at e
    have n := e.trans_le l
    simpa [h, ex, sub_sub] using (carry_pow q nnnorm_one.le (n.trans one)).trans (mul_le_mul' le_rfl (max_le n ((carry_one q nnnorm_one.le (n.trans one)).trans k)))
  convert (Valuation.map_add ..).trans (max_le_max (Valuation.map_add_le _ A B) ((teich_neg q ((tilt x - 1) ^ (ℓ - 1))).trans (mul_le_mul' k le_rfl))) using 2
  · simp only [sub_add_cancel, map_pow]; abel
  · exact mul_comm ..
  · simp
theorem gauss_xi (o : y ≠ 0) (p : 0 < ρ) : gauss ρ (xi y) = max (pw ρ) (pw y.size) := by
  have := lt_min (Roots.size_pos o) p
  have e := nnnorm_spot o ▸ gauss_ell_sub p (spot y)
  exact (Valuation.map_eq_of_sub_lt _ ((xi_sub this (min_le_left ..) (min_le_right ..)).trans_lt
    (mul_lt_of_lt_one_left (by simp [e]) (powNeg_lt_one_iff.2 (by have := two_le; positivity))))).trans e

namespace Nice
variable (R : Nice S) {f : S → Curve} {a : S → Tilted}

def Near (r r' : ℝ) (f : S → Curve) : Prop := ∀ ε > 0, ∃ g ∈ R.formal, ∀ s, ∀ ρ ∈ Set.Icc r r', gauss ρ (f s - of (g s)) ≤ ε
variable {R}
theorem Near.digits (p : 0 < r) (h : R.Near r r' f) (e : 0 < ε) :
    ∃ (I : Finset ℤ) (a : ℤ → R.alg), ∀ s, ∀ ρ ∈ Set.Icc r r', gauss ρ (f s - digits I fun i => (a i).1 s) ≤ ε := by
  obtain ⟨g, m, l⟩ := h ε e
  obtain ⟨I, a, k⟩ := R.exists_digits p e m
  exact ⟨I, a, fun s ρ m => val_trans _ _ (l s ρ m) (by simpa [← gauss_of, Curve.digits] using k s ρ _ m.1 (digitExpansion_fit_of_pos (p.trans_le m.1)))⟩
theorem Near.bdd (p : 0 < r) (h : R.Near r r' f) : ∃ C > 0, ∀ s, ∀ ρ ∈ Set.Icc r r', gauss ρ (f s) ≤ C := by
  obtain ⟨I, a, l⟩ := h.digits p one_pos
  choose C b using fun i => R.bdd (a i).2
  refine ⟨max 1 (I.sup fun i => max (pw (i * r)) (pw (i * r')) * C i), by simp, fun s ρ m => val_le _ _ (le_max_of_le_left (l s ρ m))
    (le_max_of_le_right ((digits_le (p.trans_le m.1)).2 fun i n => Finset.le_sup_of_le n (mul_le_mul' ?_ (b i s))))⟩
  simpa using (le_total 0 (i : ℝ)).imp (mul_le_mul_of_nonneg_left m.1) (mul_le_mul_of_nonpos_left m.2)
variable (R) in
def near (p : 0 < r) (r' : ℝ) : Subalgebra Curve (S → Curve) where
  carrier := {f | R.Near r r' f}
  add_mem' a b ε e := by
    obtain ⟨g, m, k⟩ := a ε e
    obtain ⟨h, n, l⟩ := b ε e
    exact ⟨_, add_mem m n, fun s ρ m => by simpa [add_sub_add_comm] using Valuation.map_add_le _ (k s ρ m) (l s ρ m)⟩
  mul_mem' {f f'} a b ε e := by
    obtain ⟨C, c, x⟩ := a.bdd p
    obtain ⟨h, n, l⟩ := b _ (div_pos e c)
    obtain ⟨D, d, y⟩ := Near.bdd (R := R) (r' := r') (f := fun s => of (h s)) p fun _ _ => ⟨h, n, by simp⟩
    obtain ⟨g, m, k⟩ := a _ (div_pos e d)
    refine ⟨_, mul_mem m n, fun s ρ m => val_trans _ (f s * of (h s)) ?_ ?_⟩
    · grw [Pi.mul_apply, ← mul_sub, map_mul, x s ρ m, l s ρ m, mul_div_cancel₀ _ c.ne']
    · grw [Pi.mul_apply, map_mul, ← sub_mul, map_mul, y s ρ m, k s ρ m, div_mul_cancel₀ _ d.ne']
  algebraMap_mem' f ε e :=
    have ⟨x, h⟩ := dense_of.mem_nhds ((Continuous.tendsto' (f := fun g => max (gauss r (f - g)) (gauss r' (f - g))) (by fun_prop) f 0 (by simp)).eventually_le_const e)
    ⟨_, R.const_mem x, fun _ _ m => (maximum p m.1 m.2 _).trans h⟩
variable {p : 0 < r}
theorem teich_mem (h : a ∈ R.alg) : (fun s => teich (a s)) ∈ R.near p r' := fun _ _ => ⟨_, R.syms_mem_formal h, by simp⟩
theorem closed (h : ∀ ε > 0, ∃ g ∈ R.near p r', ∀ s, ∀ ρ ∈ Set.Icc r r', gauss ρ (f s - g s) ≤ ε) : f ∈ R.near p r' := fun ε e =>
  have ⟨_, m, l⟩ := h ε e
  have ⟨g, m, k⟩ := m ε e
  ⟨g, m, fun s ρ m => val_trans _ _ (l s ρ m) (k s ρ m)⟩

variable (R) in
structure Base (r r' : ℝ) (y : S → Roots ℂ_[ℓ]) : Prop where
  size (s) : (y s).size ∈ Set.Icc r r'
  mem : (fun s => tilt (y s) - 1) ∈ R.alg
  inv : (fun s => (tilt (y s) - 1)⁻¹) ∈ R.alg
variable {y : S → Roots ℂ_[ℓ]} (B : R.Base r r' y)
include B

theorem Base.root : (fun s => tilt ((ℓ : ℚ_[ℓ])⁻¹ • y s) - 1) ∈ R.alg := R.root (by simpa only [Pi.pow_def, tilt_root] using B.mem)
theorem Base.xi_mem : (fun s => xi (y s)) ∈ R.near p r' := by
  simpa [xi, ex, Finset.sum_fn] using sum_mem (t := .range ℓ) fun i _ => pow_mem (teich_mem (p := p) (r' := r') (add_mem B.root (one_mem _))) i
theorem Base.spot_mem (i : ℤ) : (fun s => spot (y s) ^ i) ∈ R.alg := by
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · simp only [zpow_natCast]; exact pow_mem (neg_mem (pow_mem B.root _)) n
  have : (fun s => (tilt ((ℓ : ℚ_[ℓ])⁻¹ • y s) - 1)⁻¹) ∈ R.alg := R.root (by simpa only [Pi.pow_def, inv_pow, tilt_root] using B.inv)
  simp only [zpow_neg, zpow_natCast, ← inv_pow, spot, inv_neg]; exact pow_mem (neg_mem (pow_mem this _)) n
theorem Base.step (m : f ∈ R.near p r') (e : 0 < ε) : ∃ h ∈ R.near p r', ∃ b ∈ R.alg, ∀ s C, ε ≤ C → gauss (y s).size (f s) ≤ C → ‖b s‖₊ ≤ C ∧
    ∀ ρ ∈ Set.Icc r r', gauss ρ (f s) ≤ C → gauss ρ (f s - xi (y s) * h s - teich (b s)) ≤ pw (r / ℓ ^ 2) * C := by
  obtain ⟨I, a, l⟩ := Near.digits p m (mul_pos (negPower_pos (r / ℓ ^ 2)) e)
  have o (s) := p.trans_le (B.size s).1
  have z (s) := nnnorm_spot (ne_of_size (o s))
  have D (i : ℤ) : ∃ h ∈ R.near p r', ∀ s, (ℓ : ℚ_[ℓ]) ^ i • 1 - teich (spot (y s) ^ i) = (ℓ - teich (spot (y s))) * h s := by
    obtain ⟨n, k⟩ := i.eq_nat_or_neg
    obtain ⟨h, e⟩ := sub_dvd_pow_sub_pow (ℓ : R.near p r') ⟨_, teich_mem (B.spot_mem 1)⟩ n
    have e (s) : (ℓ : ℚ_[ℓ]) ^ (n : ℤ) • 1 - teich (spot (y s) ^ (n : ℤ)) = (ℓ - teich (spot (y s))) * h.1 s := by simpa [Algebra.smul_def] using congr(($e).1 s)
    rcases k with rfl | rfl
    · exact ⟨h, h.2, e⟩
    refine ⟨_, mul_mem h.2 (Subalgebra.smul_mem _ (teich_mem (B.spot_mem (-n))) (-(ℓ : ℚ_[ℓ]) ^ (-n : ℤ) • 1)), fun s => ?_⟩
    rw [Pi.mul_apply, ← mul_assoc, ← e]
    simp [sub_mul, -map_pow, ← map_mul, smul_sub, ell_ne, show spot (y s) ≠ 0 by simp [← nnnorm_ne_zero_iff, z]]
  choose h n d using D
  refine ⟨_, sum_mem (t := I) fun i _ => mul_mem (n i) (teich_mem (a i).2), _, sum_mem (t := I) fun i _ => mul_mem (B.spot_mem i) (a i).2, fun s C c k => ?_⟩
  have l (ρ m) := (l s ρ m).trans (mul_le_mul' le_rfl c)
  have b (ρ m) (k : gauss ρ (f s) ≤ C) := sub_sub_cancel (f s) _ ▸
    Valuation.map_sub_le _ k ((l ρ m).trans (mul_le_of_le_one_left' (negPower_le_one.2 (by positivity))))
  have t (i) (m : i ∈ I) : ‖spot (y s) ^ i * (a i).1 s‖₊ ≤ C := by
    rw [nnnorm_mul, nnnorm_zpow, z, ← NNReal.rpow_intCast, negPower_rpow, mul_comm _ (i : ℝ)]; exact (digits_le (o s)).1 (b _ (B.size s) k) i m
  simp only [Finset.sum_apply, Pi.mul_apply]
  refine ⟨NormedField.valuation.map_sum_le t, fun ρ m k => ?_⟩
  have q := p.trans_le m.1
  have E : (ℓ - teich (spot (y s))) * ∑ i ∈ I, h i s * teich ((a i).1 s) = digits I (fun i => (a i).1 s) - ∑ i ∈ I, teich (spot (y s) ^ i * (a i).1 s) := by
    simp only [Finset.mul_sum, ← mul_assoc, ← d]; simp [sub_mul, digits]
  generalize ∑ i ∈ I, h i s * teich ((a i).1 s) = g at E
  have X := (teich_sum q I t).trans (mul_le_mul' (negPower_anti (v := r / ℓ ^ 2) ((div_le_self p.le (by nlinarith [two_le])).trans m.1)) le_rfl)
  have Y : gauss ρ ((xi (y s) - (ℓ - teich (spot (y s)))) * g) ≤ pw (r / ℓ ^ 2) * C := by
    grw [map_mul, xi_sub p (B.size s).1 m.1, mul_assoc, ← map_mul, E]
    exact mul_le_mul' le_rfl (Valuation.map_sub_le _ (b ρ m k) (Valuation.map_sum_le _ (by simpa only [gauss_teich] using t)))
  convert Valuation.map_sub_le _ (Valuation.map_add_le _ (l ρ m) X) Y using 2; linear_combination -E
theorem Base.reduce (m : f ∈ R.near p r') (e : 0 < ε) :
    ∃ b ∈ R.alg, ∀ s, ∃ h, gauss (y s).size (f s - xi (y s) * h - teich (b s)) ≤ max (pw (y s).size * ‖b s‖₊) ε := by
  obtain ⟨C, c, l⟩ := Near.bdd p m
  have k : pw (r / ℓ ^ 2) < 1 := powNeg_lt_one_iff.2 (by have := two_le; positivity)
  obtain ⟨n, t⟩ := (eventually_geometric k C e).exists
  suffices ∃ b ∈ R.alg, ∃ h ∈ R.near p r', ∀ s, gauss (y s).size (f s - xi (y s) * h s - teich (b s)) ≤ max (pw (y s).size * ‖b s‖₊) (pw (r / ℓ ^ 2) ^ n * C) from
    have ⟨b, m, _, _, l⟩ := this
    ⟨b, m, fun s => ⟨_, (l s).trans (max_le_max le_rfl t)⟩⟩
  clear t
  induction n with
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, fun s => by simpa using l s _ (B.size s)⟩
  | succ n i =>
    obtain ⟨a, ma, g, mg, l⟩ := i
    obtain ⟨h, mh, b, mb, t⟩ := B.step (sub_mem (sub_mem m (mul_mem B.xi_mem mg)) (teich_mem ma)) (mul_pos (pow_pos (negPower_pos (r / ℓ ^ 2)) n) c)
    refine ⟨_, add_mem ma mb, _, add_mem mg mh, fun s => ?_⟩
    obtain ⟨x, t⟩ := t s _ (le_max_right ..) (l s)
    have q := p.trans_le (B.size s).1
    have w := negPower_anti (v := r / ℓ ^ 2) ((div_le_self p.le (by nlinarith [two_le])).trans (B.size s).1)
    refine le_trans (le_of_eq (congrArg _ (by dsimp; ring))) (((Valuation.map_sub ..).trans (max_le_max (t _ (B.size s) (l s)) (teich_add q (a s) (b s)))).trans ?_)
    rw [pow_succ' _ n, mul_assoc]; generalize pw (r / ℓ ^ 2) ^ n * C = δ at x
    rcases le_or_gt ‖a s‖₊ δ with u | u
    · rw [max_eq_right (mul_le_of_le_one_of_le (w.trans k.le) u)] at x ⊢
      exact le_max_of_le_right (max_le le_rfl (mul_le_mul' w (max_le u x)))
    have := x.trans_lt (max_lt (mul_lt_of_lt_one_left u.pos (w.trans_lt k)) u)
    rw [show ‖(a + b) s‖₊ = ‖a s‖₊ from NormedField.valuation.map_add_eq_of_lt_left this, max_eq_left this.le, mul_max]
    exact max_le (max_le_max (mul_le_of_le_one_left' k.le) le_rfl) (le_max_left ..)

end Nice
end Curve
end SteinbergForms.Leaf
