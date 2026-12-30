import Gln.GaussianModel.Foundations.Motives.ArtinInduction.GeometricProgressions
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Angles

noncomputable section
namespace GaussianFoundations.Motives.Induction
open Complex Filter Set
open Nat (Primes)
variable {a b : Primes → ℕ → ℂ} {s : ℂ}

def term (a : Primes → ℕ → ℂ) (s : ℂ) (q : Primes × ℕ) : ℂ := a q.1 q.2 * ((((q.1 : ℕ) : ℂ) ^ (-s)) ^ (q.2 + 1) / (q.2 + 1))

theorem exists_bound {t : Set ℕ} {C σ : ℝ} (pos : 0 < σ) (sum : Summable (t.indicator fun p => (p : ℝ) ^ (-σ))) (le : ∀ p k, ‖a p k‖ ≤ C)
    (zero : ∀ p : Primes, p.1 ∉ t → a p = 0) : ∃ u, Summable u ∧ ∀ q s, σ ≤ s.re → ‖term a s q‖ ≤ u q := by
  refine ⟨_, summable_mul_of_summable_norm ((sum.comp_injective Nat.Primes.coe_nat_injective).mul_left C).norm
    (summable_geometric_of_lt_one (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos pos))).norm, fun ⟨p, k⟩ s l => ?_⟩
  change _ ≤ C * t.indicator (fun p => (p : ℝ) ^ (-σ)) p.1 * (2 ^ (-σ)) ^ k
  by_cases m : p.1 ∈ t
  swap; · simp [term, zero p m, m]
  have two : (2 : ℝ) ≤ (p : ℕ) := mod_cast p.2.two_le
  have x : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ ((p : ℕ) : ℝ) ^ (-σ) :=
    (norm_natCast_cpow_of_pos p.2.pos _).trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simpa))
  have y := x.trans (Real.rpow_le_rpow_of_nonpos two_pos two (by linarith))
  have := (norm_nonneg _).trans (le p k)
  simp only [term, indicator_of_mem m, norm_mul, norm_div, mul_assoc]
  gcongr ?_ * ?_
  · exact le p k
  refine (div_le_self (norm_nonneg _) (by norm_cast; simp)).trans ?_
  rw [norm_pow, pow_succ']; gcongr

theorem summable_term {C : ℝ} (le : ∀ p k, ‖a p k‖ ≤ C) (l : 1 < s.re) : Summable (term a s) :=
  have ⟨_, u, h⟩ := exists_bound (t := univ) (zero_lt_one.trans l) (by simpa) le (by simp)
  u.of_norm_bounded fun q => h q s le_rfl

def obey : AddSubgroup (Primes → ℕ → ℂ) where
  carrier := {a | ∃ f : ℂ → ℂ, MeromorphicOn f {s | 0 < s.re} ∧ (∀ s : ℂ, 1 < s.re → ∃ l, HasSum (term a s) l ∧ f s = exp l) ∧
    ∀ s : ℂ, 0 < s.re → s.re ≠ 1 / 2 → s ≠ 1 → AnalyticAt ℂ f s ∧ f s ≠ 0}
  zero_mem' := ⟨fun _ => 1, .const _, fun _ _ => ⟨0, by unfold term; simp⟩, by simp [analyticAt_const]⟩
  add_mem' := fun ⟨f, m, e, r⟩ ⟨f', m', e', r'⟩ => ⟨f * f', m.mul m', fun s h =>
    have ⟨l, a, b⟩ := e s h
    have ⟨l', a', b'⟩ := e' s h
    ⟨_, (a.add a').congr_fun fun _ => add_mul .., by simp [b, b', exp_add]⟩,
    fun s a b c => ⟨(r s a b c).1.mul (r' s a b c).1, mul_ne_zero (r s a b c).2 (r' s a b c).2⟩⟩
  neg_mem' := fun ⟨f, m, e, r⟩ => ⟨f⁻¹, m.inv, fun s h =>
    have ⟨l, a, b⟩ := e s h
    ⟨_, a.neg.congr_fun fun _ => neg_mul .., by simp [b, exp_neg]⟩, fun s a b c => ⟨(r s a b c).1.inv (r s a b c).2, inv_ne_zero (r s a b c).2⟩⟩

theorem summable_sparse {t : Set ℕ} (h : Sparse t) {σ : ℝ} (pos : 0 < σ) : Summable (t.indicator fun p => (p : ℝ) ^ (-σ)) := by
  classical
  refine (LSeriesSummable_of_sum_norm_bigO (f := t.indicator 1) (s := σ) ((Asymptotics.isBigO_of_le _ fun x => ?_).trans (h _ (half_pos pos)))
    (half_pos pos).le (half_lt_self pos)).norm.congr fun n => ?_
  · simp only [indicator_apply, apply_ite, Pi.one_apply, norm_one, norm_zero, Finset.sum_boole, Real.norm_natCast, Nat.cast_le, ← ncard_coe_finset]
    exact ncard_le_ncard (fun _ => by simp +contextual) (toFinite _)
  · rw [LSeries.norm_term_eq]
    by_cases m : n ∈ t <;> simp +contextual [m, Real.rpow_neg, pos.ne']

theorem obey_of_sparse {t : Set ℕ} (h : Sparse t) (x : ∃ C, ∀ p k, ‖a p k‖ ≤ C) (y : ∃ C, ∀ p k, ‖b p k‖ ≤ C)
    (e : ∀ᶠ p in atTop, ∀ q : p.Prime, p ∉ t → b ⟨p, q⟩ = a ⟨p, q⟩) (m : a ∈ obey) : b ∈ obey := by
  obtain ⟨⟨A, x⟩, B, y⟩ := And.intro x y
  have le (p k) : ‖(b - a) p k‖ ≤ B + A := norm_sub_le_of_le (y p k) (x p k)
  have an (s : ℂ) (pos : 0 < s.re) : AnalyticAt ℂ (fun s => exp (∑' q, term (b - a) s q)) s := by
    obtain ⟨N, e⟩ := eventually_atTop.1 e
    obtain ⟨u, sum, k⟩ := exists_bound (t := t ∪ Iio N) (half_pos pos) ((summable_sparse h (half_pos pos)).congr_atTop
      ((eventually_ge_atTop N).mono fun p l => by by_cases m : p ∈ t <;> simp [m, l.not_gt])) le
      fun p n => sub_eq_zero.2 (e p (not_lt.1 (not_or.1 n).2) p.2 (not_or.1 n).1)
    have o : IsOpen {z : ℂ | s.re / 2 < z.re} := isOpen_lt continuous_const continuous_re
    exact ((differentiableOn_tsum_of_summable_norm sum (fun q => (((differentiableOn_id.neg.const_cpow (.inl (mod_cast q.1.2.ne_zero))).pow _).div_const
      _).const_mul _) o fun q z m => k q z (le_of_lt m)).analyticAt (o.mem_nhds (half_lt_self pos))).cexp
  simpa using obey.add_mem m (y := b - a) ⟨_, fun s p => (an s p).meromorphicAt, fun s l => ⟨_, (summable_term le l).hasSum, rfl⟩,
    fun s p _ _ => ⟨an s p, exp_ne_zero _⟩⟩

def powers (A : Primes → Multiset ℂ) (p : Primes) (k : ℕ) : ℂ := ((A p).map (· ^ (k + 1))).sum

variable {A : Primes → Multiset ℂ} {n : ℕ}

theorem norm_powers (h : ∀ p, ∀ z ∈ A p, ‖z‖ ≤ 1) (c : ∀ p, (A p).card ≤ n) (p k) : ‖powers A p k‖ ≤ n :=
  (norm_multiset_sum_le _).trans <| (Multiset.sum_le_card_nsmul _ 1 (by simpa using fun z m => pow_le_one₀ (norm_nonneg z) (h p z m))).trans (by simpa using c p)

theorem hasProd_powers (h : ∀ p, ∀ z ∈ A p, ‖z‖ ≤ 1) (pos : 1 < s.re) {l} (sum : HasSum (term (powers A) s) l) :
    HasProd (fun p => ((A p).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) (exp l) := by
  refine (sum.prod_fiberwise fun p => (sum.summable.prod_factor p).hasSum).cexp.congr_fun fun p => ?_
  have : Real.log (p : ℕ) ≠ 0 := (Real.log_pos (mod_cast p.2.one_lt)).ne'
  rw [← Zeros.factorAt_roots (a := fun x => ((A p).map (· ^ ⌊x / Real.log (p : ℕ)⌋₊)).sum) p.2 (h p) (by simp [this]) (by linarith),
    Statement.factorAt, ← Equiv.pnatEquivNat.symm.tsum_eq]
  simp only [mul_div_cancel_right₀ _ this, Nat.floor_natCast, neg_mul_comm, cpow_nat_mul]
  exact congrArg exp (tsum_congr fun k => by simp [term, powers]; ring)

theorem hasProd_iff {P : ℕ → Prop} [DecidablePred P] (h : ∀ p, P p → p.Prime) (A : ℕ → Multiset ℂ) {z : ℂ} :
    HasProd (fun p : {p // P p} => ((A p).map fun z => 1 - z * (p.1 : ℂ) ^ (-s)).prod⁻¹) z ↔
      HasProd (fun p : Primes => ((if P p then A p else 0).map fun z => 1 - z * ((p : ℕ) : ℂ) ^ (-s)).prod⁻¹) z := by
  let e (p : {p // P p}) : Primes := ⟨p, h p p.2⟩
  rw [← Function.Injective.hasProd_iff (g := e) (Subtype.impEmbedding _ _ h).injective]
  · exact iff_of_eq (congrArg (HasProd · z) (funext fun p =>
      congrArg (fun A => (Multiset.map (fun z => 1 - z * (p.1 : ℂ) ^ (-s)) A).prod⁻¹) (show A p = if P p then A p else 0 by simp [p.2])))
  · exact fun p n => by simp [show ¬P p from fun m => n ⟨⟨p, m⟩, rfl⟩]

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] {N : ℕ} {g : ℕ → G} {φ : G → ℂ}

theorem bounded (c : Continuous φ) (g : ℕ → G) : ∃ C, ∀ (p : Primes) (k : ℕ), ‖φ (g p ^ (k + 1))‖ ≤ C :=
  (c.bounded_above_of_compact_support (.of_compactSpace _)).imp fun _ h _ _ => h _

open scoped Matrix.Norms.L2Operator in
theorem norm_root (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ) (g) : ∀ z ∈ (π g).charpoly.roots, ‖z‖ ≤ 1 := fun z m => not_lt.1 fun l => by
  obtain ⟨C, le⟩ := (map_continuous π).bounded_above_of_compact_support (.of_compactSpace _)
  obtain ⟨k, h⟩ := pow_unbounded_of_one_lt (C * ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖) l
  have := spectrum.norm_le_norm_mul_of_mem (spectrum.pow_mem_pow _ k (Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m)))
  rw [norm_pow, ← map_pow] at this
  exact h.not_ge (this.trans (by gcongr; exact le _))

def Obeys (g : ℕ → G) : Prop := ∀ (n : ℕ) (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ), (fun (p : Primes) k => (π (g p ^ (k + 1))).trace) ∈ obey

omit [CompactSpace G] in
theorem obey_rational (h : Obeys g) (r : IsRationalCharacter φ) :
    Continuous φ ∧ ∃ m > 0, (m : ℕ) • (fun (p : Primes) k => φ (g p ^ (k + 1))) ∈ obey := by
  induction r using Submodule.span_induction with
  | mem _ m => obtain ⟨n, π, rfl⟩ := m; exact ⟨(map_continuous π).matrix_trace, 1, one_pos, by simpa only [one_smul] using h n π⟩
  | zero => exact ⟨continuous_const, 1, one_pos, obey.nsmul_mem obey.zero_mem _⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨c, m, p, a⟩, d, n, q, b⟩ := And.intro a b
    refine ⟨c.add d, m * n, by positivity, ?_⟩
    convert add_mem (nsmul_mem a n) (nsmul_mem b m)
    ext; simp; ring
  | smul q φ _ a =>
    obtain ⟨c, m, p, a⟩ := a
    refine ⟨c.const_smul q, m * q.den, by positivity, ?_⟩
    convert zsmul_mem a q.num using 1
    rw [smul_comm, mul_smul, ← Int.cast_smul_eq_zsmul ℚ, ← q.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul]; rfl

end Induction

open Induction Filter in
theorem System.obeysRiemann_of_trace {ℓ r : ℕ} [Fact ℓ.Prime] (S : System ℓ r) {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    {g : ℕ → G} {φ : G → ℂ} {t : Set ℕ} (h : Obeys g) (rat : IsRationalCharacter φ) (sparse : Sparse t)
    (e : ∀ᶠ p in atTop, S.Good p → p ∉ t → ∀ k ≥ 1, S.trace p k = φ (g p ^ k)) : S.ObeysRiemann := by
  classical
  obtain ⟨c, m, pos, o⟩ := obey_rational h rat
  let A (p : Nat.Primes) := if S.Good p then m • S.angles p else 0
  have norm (p) : ∀ z ∈ A p, ‖z‖ ≤ 1 := by
    unfold A; split; exacts [fun z m => (System.Good.norm_angle ‹_› (Multiset.mem_of_mem_nsmul m)).le, by simp]
  have le := norm_powers (n := m * r) norm fun p => by unfold A; split; exacts [by simp [System.Good.card_angles ‹_›], by simp]
  obtain ⟨f, a, b, z⟩ := obey_of_sparse sparse (bounded (c.nsmul m) g) ⟨_, le⟩ ((e.and S.pure).mono fun p ⟨e, good⟩ q n => funext fun k => by
    simp [powers, A, good q, ← e (good q) n, System.trace, Multiset.map_nsmul, Multiset.sum_nsmul]) o
  refine ⟨m, pos, f, a, fun s l => ?_, z⟩
  obtain ⟨_, sum, e⟩ := b s l
  simpa [e, Multiset.map_nsmul, Multiset.prod_nsmul] using (hasProd_iff (P := S.Good) (fun _ => (·.prime)) (m • S.angles ·)).2 (hasProd_powers norm l sum)

end GaussianFoundations.Motives
