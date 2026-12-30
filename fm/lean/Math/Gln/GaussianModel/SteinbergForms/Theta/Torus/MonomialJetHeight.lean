import Gln.GaussianModel.SteinbergForms.Theta.Torus.PolarisationClasses
import Gln.GaussianModel.SteinbergForms.Theta.Adic.Radius
import Gln.GaussianModel.SteinbergForms.Theta.Adic.Jets

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology Maass Abelian Matrix MvPowerSeries

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {τ : Scale} {κ : τ → Type}

structure IsEisensteinProduct (s : Finset Qbar) (q n : ℕ) (f : MvPowerSeries ι Qbar) : Prop where
  mem (d) : coeff d f ∈ Subfield.closure (s : Set Qbar)
  integral (d : ι →₀ ℕ) : IsIntegral ℤ ((q : Qbar) ^ (n + d.degree) * coeff d f)
  sum_le (e : Qbar →+* ℂ) (T : Finset (ι →₀ ℕ)) : ∑ d ∈ T, ‖e (coeff d f)‖ / q ^ d.degree ≤ q ^ n

theorem isIntegral_pow_mul {q m n : ℕ} {x : Qbar} (h : IsIntegral ℤ ((q : Qbar) ^ m * x)) (l : m ≤ n) : IsIntegral ℤ ((q : Qbar) ^ n * x) := by
  rw [← Nat.sub_add_cancel l, pow_add, mul_assoc]; exact ((isIntegral_natCast q).pow _).mul h

namespace IsEisensteinProduct
variable {s : Finset Qbar} {q m n : ℕ} {f g : MvPowerSeries ι Qbar}
omit [Fintype ι]

theorem one : IsEisensteinProduct (ι := ι) s q 0 1 := by
  classical
  refine ⟨fun d => ?_, fun d => ?_, fun e T => ?_⟩ <;> simp [coeff_one, apply_ite norm, ite_div] <;> split <;> simp [*, isIntegral_one, isIntegral_zero]

theorem mul (a : IsEisensteinProduct s q m f) (b : IsEisensteinProduct s q n g) : IsEisensteinProduct s q (m + n) (f * g) := by
  classical
  refine ⟨fun d => coeff_mul d f g ▸ sum_mem fun _ _ => mul_mem (a.mem _) (b.mem _), fun d => ?_, fun e T => ?_⟩
  · rw [coeff_mul, Finset.mul_sum]; refine .sum _ fun p h => ?_
    convert (a.integral p.1).mul (b.integral p.2) using 1
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 h, map_add]; ring
  grw [pow_add, ← a.sum_le e (.Iic (T.sup id)), ← b.sum_le e (.Iic (T.sup id)), Finset.sum_mul_sum, ← Finset.sum_product',
    ← Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg (t := T) (g := fun p : _ × _ => p.1 + p.2) (s := _ ×ˢ _) fun _ _ => by positivity]
  refine Finset.sum_le_sum fun d m => ?_
  grw [coeff_mul, map_sum, norm_sum_le, Finset.sum_div]
  refine (Finset.sum_congr (Finset.ext fun p => ?_) fun p h => ?_).le
  · simpa using fun h : p.1 + p.2 = d => ⟨le_self_add.trans (h.trans_le (T.le_sup (f := id) m)), le_add_self.trans (h.trans_le (T.le_sup (f := id) m))⟩
  rw [← (Finset.mem_filter.1 h).2, map_add, map_mul, norm_mul]; ring

theorem add (a : IsEisensteinProduct s q m f) (b : IsEisensteinProduct s q n g) (l : 2 ≤ q) : IsEisensteinProduct s q (m + n + 1) (f + g) := by
  refine ⟨fun d => add_mem (a.mem d) (b.mem d), fun d => ?_, fun e T => ?_⟩
  · rw [map_add, mul_add]; exact (isIntegral_pow_mul (a.integral d) (by omega)).add (isIntegral_pow_mul (b.integral d) (by omega))
  simp only [map_add]
  grw [norm_add_le]; simp only [add_div]
  grw [Finset.sum_add_distrib, a.sum_le, b.sum_le]; norm_cast; rw [Nat.pow_succ]
  linarith [Nat.mul_le_mul_left (q ^ (m + n)) l, Nat.pow_le_pow_right (n := q) (by omega) (m.le_add_right n), Nat.pow_le_pow_right (n := q) (by omega) (n.le_add_left m)]

theorem prod {S : Multiset (MvPowerSeries ι Qbar)} (h : ∀ f ∈ S, IsEisensteinProduct s q n f) : IsEisensteinProduct s q (S.card * n) S.prod := by
  induction S using Multiset.induction with
  | empty => simpa using one
  | cons f S ih => rw [Multiset.forall_mem_cons] at h; simpa [add_mul, add_comm] using h.1.mul (ih h.2)

theorem mono (a : IsEisensteinProduct s q m f) (z : 0 < q) (l : m ≤ n) : IsEisensteinProduct s q n f :=
  ⟨a.mem, fun d => isIntegral_pow_mul (a.integral d) (by omega), fun e T => (a.sum_le e T).trans (pow_le_pow_right₀ (mod_cast z) l)⟩

end IsEisensteinProduct

theorem eisenstein_monomial (d : ι →₀ ℕ) (c : Qbar) : Eisenstein (monomial d c) := by
  classical
  have i : IsIntegral ℚ c := (AlgebraicClosure.isAlgebraic ℚ).1 c |>.isIntegral
  obtain ⟨m, z, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 i.isAlgebraic).exists_integral_multiple
  obtain ⟨C, l⟩ := (((minpoly ℚ c).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨⟨{c}, fun e => ?_⟩, ⟨m.natAbs * m.natAbs, by positivity, fun e => isIntegral_pow_mul (m := 1) ?_ (by simp)⟩, max C 1, fun j e => ?_⟩ <;> rw [coeff_monomial] <;> split
  · exact Subfield.subset_closure (by simp)
  · simp
  · rw [← Int.cast_natCast, Int.natAbs_mul_self]; simpa [mul_assoc] using (isIntegral_intCast m).mul h
  · simpa using isIntegral_zero
  · exact (l ⟨_, Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero i, minpoly.aeval_algHom ℚ j.toRatAlgHom c⟩, rfl⟩).trans ((le_max_left ..).trans (le_self_pow₀ (by simp) (by simp)))
  · simp

theorem exists_eventually_heightBound_of_mem_adjoin {f : MvPowerSeries ι Qbar} (h : f ∈ Algebra.adjoin Qbar {f | Eisenstein f}) :
    ∃ n, ∀ᶠ B : Finset Qbar × ℕ in atTop, IsEisensteinProduct B.1 B.2.factorial n f := by
  classical
  have key {f : MvPowerSeries ι Qbar} : Eisenstein f → ∃ n, ∀ᶠ B : Finset Qbar × ℕ in atTop, IsEisensteinProduct B.1 B.2.factorial n f := by
    rintro ⟨⟨s, m⟩, ⟨N, z, i⟩, C, b⟩
    refine ⟨1 + Fintype.card ι, ?_⟩
    filter_upwards [eventually_ge_atTop (s, N), eventually_ge_atTop (s, 2), eventually_ge_atTop (s, ⌈2 * |C|⌉₊)] with B l two big
    have two : (2 : ℝ) ≤ B.2.factorial := mod_cast two.2.trans B.2.self_le_factorial
    have big := Nat.ceil_le.1 (big.2.trans B.2.self_le_factorial)
    refine ⟨fun d => Subfield.closure_mono l.1 (m d), fun d => isIntegral_pow_mul (m := d.degree + 1) ?_ (by omega), fun e T => ?_⟩
    · obtain ⟨c, e⟩ := Nat.dvd_factorial z l.2
      rw [e, mul_comm N, Nat.cast_mul, mul_pow, mul_assoc]; exact ((isIntegral_natCast c).pow _).mul (i d)
    generalize B.2.factorial = q at two big
    calc _ ≤ ∑ d ∈ T.image (⇑), q * ∏ i, (1 / 2 : ℝ) ^ d i := by
          rw [Finset.sum_image DFunLike.coe_injective.injOn]; gcongr with d
          grw [b, le_abs_self (C ^ _), abs_pow, show |C| ≤ q / 2 by linarith, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, _root_.pow_succ', mul_div_assoc, ← div_pow]
          gcongr 1; exacts [by linarith, le_of_eq (by field_simp)]
      _ ≤ ∑ d ∈ Fintype.piFinset fun i => .range (T.sup id i + 1), q * ∏ i, (1 / 2 : ℝ) ^ d i := by
          gcongr; exact Finset.image_subset_iff.2 fun d m => Fintype.mem_piFinset.2 fun i => Finset.mem_range_succ_iff.2 (T.le_sup (f := id) m i)
      _ ≤ q * ∏ _ : ι, (q : ℝ) := by rw [← Finset.mul_sum, ← Finset.prod_univ_sum]; gcongr; exact (sum_geometric_two_le _).trans two
      _ = _ := by simp [pow_add]
  induction h using Algebra.adjoin_induction with
  | mem f h => exact key h
  | algebraMap c => exact key (eisenstein_monomial 0 c)
  | add f g _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b
      ⟨_, ((a.and b).and (eventually_ge_atTop (∅, 2))).mono fun B h => h.1.1.add h.1.2 (h.2.2.trans B.2.self_le_factorial)⟩
  | mul f g _ _ a b => exact let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, (a.and b).mono fun _ h => h.1.mul h.2⟩

theorem adm_of_products {α : Type} {s : Set α} (fin : s.Finite) {g : α → MvPowerSeries ι Qbar} (c : ∀ a ∈ s, g a ∈ Algebra.adjoin Qbar {f | Eisenstein f}) {C : ℝ}
    {f : ∀ i, κ i → MvPowerSeries ι Qbar} (h : ∀ᶠ i in τ.𝒰, ∀ u, ∃ m : Multiset α, (∀ a ∈ m, a ∈ s) ∧ m.card ≤ C * τ.N i ∧ (m.map g).prod = f i u)
    (P : Matrix ι ι Qbar) {ω : ι → ℝ} (p : ∀ i, 0 < ω i) (ν : ℝ) :
    Adm fun i => .of fun (d : (finite_weight_lt p (ν * τ.N i)).toFinset) u => coeff d.1 ((Germ.ofMatrix P).pull (f i u)) := by
  classical
  have up {f : MvPowerSeries ι Qbar} (h : f ∈ Algebra.adjoin Qbar {f | Eisenstein f}) : ∀ᶠ n in atTop, ∀ᶠ B : Finset Qbar × ℕ in atTop, IsEisensteinProduct B.1 B.2.factorial n f :=
    let ⟨n, h⟩ := exists_eventually_heightBound_of_mem_adjoin h; (eventually_ge_atTop n).mono fun _ l => h.mono fun B h => h.mono B.2.factorial_pos l
  obtain ⟨n, a, b⟩ := ((fin.eventually_all.2 fun a m => up (c a m)).and (eventually_all.2 fun i => up (f := Germ.ofMatrix P i)
    (sum_mem fun k _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (eisenstein_monomial _ 1)) _))).exists
  obtain ⟨⟨K, q⟩, a, b⟩ := ((fin.eventually_all.2 a).and (eventually_all.2 b)).exists
  have z := q.factorial_pos
  dsimp only at a b; generalize q.factorial = q at a b z
  have mono d : IsEisensteinProduct K q (d.degree * n) ((Germ.ofMatrix P).mono d) := by
    induction d using exponent_induction with
    | zero => simpa using .one
    | step d i ih => simpa [add_mul] using ih.mul (b i)
  obtain ⟨D, D0, deg⟩ := exists_degree_le p
  refine .of_integral (s := K) (C := (⌈C⌉₊ * n + ⌈D * ν⌉₊ * (n + 2) : ℕ) * Real.log q) (pow_pos z (⌈C⌉₊ * n + ⌈D * ν⌉₊ * (n + 2))) (h.mono fun i h ⟨d, l⟩ u => ?_)
  obtain ⟨m, mem, k, e⟩ := h u
  have t : IsEisensteinProduct K q (⌈C⌉₊ * τ.N i * n) (f i u) := e ▸ (IsEisensteinProduct.prod (Multiset.forall_mem_map_iff.2 fun x h => a x (mem x h))).mono z
    (Nat.mul_le_mul_right _ (by rify; grw [Multiset.card_map, k, ← Nat.le_ceil]))
  have l : d.degree ≤ ⌈D * ν⌉₊ * τ.N i := by rify; grw [deg, ((finite_weight_lt p _).mem_toFinset.1 l).out, ← Nat.le_ceil, mul_assoc]
  have le e (m : e ∈ (Finsupp.finite_of_degree_le (σ := ι) d.degree).toFinset) : e.degree + (e.degree * n + d.degree) ≤ ⌈D * ν⌉₊ * τ.N i * (n + 2) := by
    grw [show e.degree ≤ d.degree by simpa using m, l]; linarith
  simp only [of_apply, Germ.coeff_pull]
  refine ⟨sum_mem fun e _ => mul_mem (t.mem e) ((mono e).mem d), ?_, fun j => ?_⟩
  · rw [Finset.mul_sum, Nat.cast_pow, ← pow_mul]
    refine .sum _ fun e m => isIntegral_pow_mul (m := ⌈C⌉₊ * τ.N i * n + e.degree + (e.degree * n + d.degree)) ?_ (by linarith [le e m])
    rw [pow_add, mul_mul_mul_comm]; exact (t.integral e).mul ((mono e).integral d)
  rw [mul_right_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity), add_mul, pow_add, mul_right_comm, mul_right_comm _ (n + 2)]
  grw [← t.sum_le j (Finsupp.finite_of_degree_le d.degree).toFinset, map_sum, norm_sum_le, Finset.sum_mul]
  gcongr with e m
  have := (mono e).sum_le j {d}
  rw [Finset.sum_singleton, div_le_iff₀ (by positivity)] at this
  grw [map_mul, norm_mul, this, ← pow_le_pow_right₀ (mod_cast z) (le e m)]; exact le_of_eq (by field)

variable [A.Algebraic] {Λ : Submodule ℤ V} [Λ.IsLattice ℚ]

variable (Λ) in
theorem exists_gauge (t : A.Coords) (a : V) : ∃ g : Matrix ι ι ℂ → MvPowerSeries ι Qbar, (∀ H, constantCoeff (g H) = 1) ∧
    (∀ m : Multiset _, (∀ H ∈ m, A.Ample Λ H) → (m.map g).prod = g m.sum) ∧
    ∀ H, A.Ample Λ H → ∀ F ∈ A.Θ Λ H, t.log.pull (g H * F a) ∈ Algebra.adjoin Qbar {f | Eisenstein f} := by
  obtain ⟨k, z, m⟩ := exists_nsmul_mem Λ a
  obtain ⟨L, _, e⟩ := exists_lattice_smul Λ (q := (k : ℚ)⁻¹) (by positivity)
  have l : L ≤ Λ := fun v h => by simpa [← Nat.cast_smul_eq_nsmul ℚ, z.ne'] using nsmul_mem ((e v).1 h) k
  obtain ⟨G, s, eis, one, mul, h⟩ := t.exists_gauge L
  obtain ⟨X, x⟩ := A.exists_ample L
  have u := MvPowerSeries.inv_mul_cancel (G X) (by simp [one])
  have eq {H} (h : A.Ample Λ H) : (G (H + X))⁻¹ * G X = (G H)⁻¹ := by rw [mul _ _ (h.mono l) x, MvPowerSeries.mul_inv_rev, mul_right_comm, u, one_mul]
  refine ⟨fun H => (G (H + X))⁻¹ * G X, by simp [one], fun m h => And.right (a := A.Ample L (m.sum + X)) ?_, fun H p F f => ?_⟩
  · induction m using Multiset.induction with
    | empty => simp [x, u]
    | cons H m ih =>
      rw [Multiset.forall_mem_cons] at h
      obtain ⟨p, e⟩ := ih h.2
      simp only [Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons, e, eq h.1, add_assoc, mul _ _ (h.1.mono l) p, MvPowerSeries.mul_inv_rev]
      exact ⟨(h.1.mono l).add p, by ring⟩
  have := h H (p.mono l) _ (A.translate_mem_Θ p.rational (A.Θ_mono l f) (b := a) fun v h => by simpa [z.ne'] using p.2.int m ((e v).1 h))
  simpa [eq p, mul_comm (F a), show phase 0 = 1 from toC.injective (by simp [toComplex_phase ⟨0, Rat.cast_zero.symm⟩])] using Algebra.adjoin_mono (t := {f | Eisenstein f}) eis this

namespace Polarised
variable (y : Polarised A)

def pull : MvPowerSeries ι Qbar →ₐ[Qbar] MvPowerSeries ι Qbar := (Germ.ofMatrix y.frame).pull

omit [A.Algebraic] in
theorem pull_mem_above {ν f} : y.pull f ∈ above y.weight ν ↔ f ∈ y.ideal ν := y.mem_ideal.symm

omit [A.Algebraic] in
theorem exists_inverse : ∃ Q : Matrix ι ι Qbar, (∀ f, y.pull ((Germ.ofMatrix Q).pull f) = f) ∧ ∀ f, (Germ.ofMatrix Q).pull (y.pull f) = f := by
  classical
  obtain ⟨P, e⟩ := mulVec_injective_iff_isUnit.1 y.injective
  exact ⟨P⁻¹.1, by simp [pull, ← e, ← Germ.comp_pull, Germ.ofMatrix_comp]⟩

theorem exists_adm {H} {F : ∀ i, κ i → V → MvPowerSeries ι Qbar} (h : Monomials A Λ H F) (a : V) (ν : ℝ) : ∃ (u : τ → MvPowerSeries ι Qbar) (x : Germ ι ι Qbar),
    (Adm fun i => .of fun (d : (finite_weight_lt y.weight_pos (ν * τ.N i)).toFinset) k => coeff d.1 (x.pull (u i * y.pull (F i k a)))) ∧
    (∀ i, IsUnit (u i)) ∧ (∀ n f, x.pull f ∈ above y.weight n ↔ f ∈ above y.weight n) ∧
    ∀ [SteinbergRankThree.Datum] num, (Mild num fun i (_ : κ i) => u i) ∧ ∀ i, Converges num (x i) := by
  obtain ⟨s, C, fin, amp, h⟩ := h
  obtain ⟨k, big⟩ := (eventually_all.2 fun i => eventually_all.2 fun j => (tendsto_natCast_atTop_atTop.atTop_mul_const (y.weight_pos j)).eventually_ge_atTop (y.weight i)).exists
  obtain ⟨t, agree⟩ := A.exists_coords (k + 1)
  obtain ⟨g, one, prod, eis⟩ := exists_gauge Λ t a
  obtain ⟨Q, q, q'⟩ := y.exists_inverse
  have lg (i : ι) : t.log i - X i ∈ deep ι Qbar (k + 2) := mem_deep.2 fun d l => sub_eq_zero.2 (agree i d (by omega))
  have ex (i : ι) : t.exp i - X i ∈ deep ι Qbar (k + 2) := by simpa [← Germ.comp_apply, t.log_exp] using neg_mem (t.exp.pull_deep (lg i))
  let conj (z : Germ ι ι Qbar) := ((Germ.ofMatrix Q).comp z).comp (.ofMatrix y.frame)
  have e z f : (conj z).pull f = y.pull (z.pull ((Germ.ofMatrix Q).pull f)) := by simp only [conj, Germ.comp_pull]; rfl
  have pres {z : Germ ι ι Qbar} (h : ∀ i, z i - X i ∈ deep ι Qbar (k + 2)) {n f} : f ∈ above y.weight n → (conj z).pull f ∈ above y.weight n := pull_above y.weight_pos fun i d l => by
    have m : y.pull _ ∈ _ := Germ.pull_deep _ (Germ.pull_sub_mem (y := .id) (f := (Germ.ofMatrix Q).pull (X i)) (m := 0) h (by simp))
    rw [map_sub, ← e, Germ.id_pull, q, Germ.pull_X] at m
    refine (sub_eq_zero.1 (mem_deep.1 m d ?_)).trans (X_above i d l)
    have := weight_le_weight (ρ := fun _ => y.weight i) (ρ' := (k : ℝ) • y.weight) (big i) d
    grw [weight_const, weight_smul, l.le] at this
    have := Nat.cast_le.1 (le_of_mul_le_mul_right this (y.weight_pos i)); omega
  have pr (m : Multiset _) (h : ∀ x ∈ m, x ∈ s) : (m.map (g ·.1)).prod = g (m.map Prod.fst).sum := by
    rw [← prod _ (Multiset.forall_mem_map_iff.2 fun x k => (amp x (h x k)).1), Multiset.map_map]; rfl
  refine ⟨fun i => y.pull (g (H i)), conj t.log, ?_, fun i => .map _ (isUnit_iff_constantCoeff.2 (by simp [one])), fun n f => ⟨fun h => ?_, pres lg⟩, fun num => ⟨?_, fun i => ?_⟩⟩
  · simp only [← map_mul y.pull, e, q']
    refine adm_of_products fin (fun x m => eis _ (amp x m).1 _ (amp x m).2) (h.mono fun i h u => (h u).imp fun m ⟨a, b, c, d⟩ => ⟨a, b, ?_⟩) _ y.weight_pos _
    rw [← c, ← d, ← pr m a, Pi.multiset_prod_apply, Multiset.map_map, ← Multiset.prod_map_mul, map_multiset_prod, Multiset.map_map]; rfl
  · simpa only [e, q', ← Germ.comp_pull t.log, t.log_exp, Germ.id_pull, q] using pres ex h
  · refine .pull (.prod fin (g := (g ·.1)) (fun x m => ?_) C (h.mono fun i h u => (h u).imp fun m ⟨a, b, c, _⟩ => ⟨a, b, c ▸ pr m a⟩)) (.ofMatrix _)
    have p := (amp x m).1
    obtain ⟨G, m, u⟩ := A.exists_Θ_unit p.1 p.even {a}
    have c : Converges num _ := Algebra.adjoin_induction (p := fun f _ => Converges num f) (fun _ h => h.converges num) (.monomial 0) (fun _ _ _ _ => .add) (fun _ _ _ _ => .mul) (eis _ p G m)
    simpa only [← Germ.comp_pull, t.log_exp, Germ.id_pull, mul_assoc, MvPowerSeries.mul_inv_cancel _ (u a (by simp)), mul_one] using
      (c.pull (converges_exp num t)).mul (converges_jet num p m a).inv
  refine ((Converges.ofMatrix Q i).pull fun i => .of_pull (converges_exp num t) (fun i => deep_anti (by simp) (ex i)) ?_).pull (.ofMatrix _)
  rw [← Germ.comp_apply, t.log_exp]; exact .monomial ..

end SteinbergForms.Theta.Polarised
