import Gln.GaussianModel.TensorProducts.Base.OnePrime
import Gln.GaussianModel.TensorProducts.Base.BandConvexity

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real Finset

variable {I P A ι : Type} {n : I → ℕ} [Factors I n P] {ρ : ℝ}

namespace Stumps
variable {L Q ω N : ℝ} {α : A → ℝ} {S : Finset ℕ} {p : P}

theorem eq_zero (s : Stumps P ρ α L S Q ω) (h : zs S p = 0) : s.total p = 0 ∧ ∀ a, s.own a p = 0 ∧ s.rest a p = 0 :=
  ⟨(s.total_nonneg p).antisymm' (by simpa [h] using s.total_le p), fun a =>
    ⟨(s.localWeight_nonneg a p).antisymm' (by simpa [h] using s.auxiliary_le a p), by simpa [h] using s.rest_le a p⟩⟩

theorem join (pr : ∀ q ∈ S, q.Prime) (s : ∀ q : S, Stumps P ρ α L {q.1} Q ω) (q0 : 0 ≤ Q) (w0 : 0 ≤ ω) (one : 1 ≤ N) (card : #S ≤ N) :
    Nonempty (Stumps P ρ α L S (N * Q) ω) := by
  have le := le_mul_of_one_le_left q0 one
  have zs1 (q) (p : P) : zs {q} p = zp q p := sum_singleton ..
  have zS (p : P) : ∑ q : S, zs {q.1} p = zs S p := by simp only [zs1]; exact sum_coe_sort S (zp · p)
  have single {q : S} {p : P} (h : 0 < zp q p) : ∑ r, (s r).total p = (s q).total p ∧
      ∀ a, ∑ r, (s r).own a p = (s q).own a p ∧ ∑ r, (s r).rest a p = (s q).rest a p :=
    have e (r : S) (ne : r ≠ q) := (s r).eq_zero ((zs1 ..).trans (primeFibre_eq_zero_of_ne (pr _ q.2) h (pr _ r.2) (Subtype.coe_ne_coe.2 ne)))
    ⟨Fintype.sum_eq_single q (e · · |>.1), fun a => ⟨Fintype.sum_eq_single q (e · · |>.2 a |>.1), Fintype.sum_eq_single q (e · · |>.2 a |>.2)⟩⟩
  have cases (p : P) : (∃ q : S, 0 < zp q p) ∨ zs S p = 0 ∧ ∀ a, ∑ r, (s r).own a p = 0 ∧ ∑ r, (s r).rest a p = 0 := by
    obtain ⟨h, z⟩ | ⟨q, m, h, -⟩ := setFibre_eq_zero_or_eq_primeFibre pr p
    · have e (r : S) := ((s r).eq_zero ((zs1 ..).trans (h r r.2))).2
      exact .inr ⟨z, fun a => ⟨sum_eq_zero fun r _ => (e r a).1, sum_eq_zero fun r _ => (e r a).2⟩⟩
    exact .inl ⟨⟨q, m⟩, h⟩
  have spare : IsConvex fun p : P => Q * ((N - #S) * (z p + z' p) + (N - 1) * (ω * zs S p)) :=
    (((convex_z.add convex_z').const_mul (sub_nonneg.2 card)).add (((isConvex_zs S).const_mul w0).const_mul (sub_nonneg.2 one))).const_mul q0
  have total (c) (p : P) : ∑ q : S, (c * (z p + z' p + ω * zs {q.1} p) - (s q).total p) = c * (#S * (z p + z' p) + ω * zs S p) - ∑ q, (s q).total p := by
    rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, ← mul_sum, zS, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  have far {q} {p : P} (h : N * Q * zp q p < zp' q p) : Q * zp q p < zp' q p := h.trans_le' (mul_le_mul_of_nonneg_right le (fibreWeight_nonneg q p))
  refine ⟨{
    total p := ∑ q, (s q).total p, own a p := ∑ q, (s q).own a p, rest a p := ∑ q, (s q).rest a p
    shift a q := if m : q ∈ S then (s ⟨q, m⟩).shift a q else 0
    convex := ((IsConvex.sum (s := univ) fun q _ => (s q).convex).add spare).congr fun p => by rw [total]; ring
    dominates_localWeight a := ((Dominates.sum (s := univ) fun q _ => (s q).dominates_localWeight a).add_convex (spare.add spare)).congr (fun p => by rw [total]; ring) fun _ => rfl
    rest_dom a := ((Dominates.sum (s := univ) fun q _ => (s q).rest_dom a).add_convex (spare.const_mul (c := 4 / ω) (by positivity))).congr
      (fun p => by rw [← mul_sum, total]; ring) fun _ => rfl
    total_nonneg p := sum_nonneg fun q _ => (s q).total_nonneg p
    total_le p := by have := setFibre_nonneg S p; grw [sum_le_sum fun q _ => (s q).total_le p, ← mul_sum, ← mul_sum, zS, ← le]
    localWeight_nonneg a p := sum_nonneg fun q _ => (s q).localWeight_nonneg a p
    auxiliary_le a p := by grw [sum_le_sum fun q _ => (s q).auxiliary_le a p, ← mul_sum, zS]
    rest_le a p := by have := setFibre_nonneg S p; grw [abs_sum_le_sum_abs, sum_le_sum fun q _ => (s q).rest_le a p, ← mul_sum, zS, ← le]
    rest_size a := (SizeLE.sum fun q _ => (s q).rest_size a).mono (by grw [← card]; simp [mul_div])
    shift_le a q := by split_ifs; exacts [by grw [shift_le, ← le], by rw [abs_zero]; positivity]
    associatedObject_eq {a p σ} h := ?_
    total_le_tau {b p σ} h := by
      have := tau_nonneg p σ
      grw [sum_le_sum fun q _ => (s q).total_le_tau h, ← card, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; linarith
    localWeight_le_tau {a b p σ} h := by
      have := tau_nonneg p σ
      grw [sum_le_sum fun q _ => (s q).localWeight_le_tau (a := a) h, ← card, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]; linarith
    rest_le_tau {a b p σ} h := by
      have := tau_nonneg p σ
      grw [abs_sum_le_sum_abs, sum_le_sum fun q _ => (s q).rest_le_tau (a := a) h, ← card, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_assoc]
    ceiling_le {a p σ} h ne := ?_
    deep a q m := ?_
    trunk {a p σ q} h m l := ?_
    flat q m := ?_ }⟩
  · obtain ⟨q, z⟩ | ⟨z, e⟩ := cases p
    · rw [((single z).2 a).1, (s q).associatedObject_eq h, zs1, zs_eq_zp_of_pos pr q.2 z]
    · rw [(e a).1, z, mul_zero, min_eq_right (tau_nonneg ..)]
  · obtain ⟨q, z⟩ | ⟨z, e⟩ := cases p
    · rw [((single z).2 a).1, ((single z).2 a).2] at ne
      have := tau_nonneg p σ
      grw [(s q).ceiling_le h ne, ← le]
    · rw [(e a).1, (e a).2] at ne; simp at ne
  · obtain ⟨x, y, u, v, e⟩ := (s ⟨q, m⟩).deep a q (mem_singleton_self q)
    exact ⟨x, y, by grw [u, ← le], v.trans le, fun h z l => have k := single (q := ⟨q, m⟩) z; (e h z l).imp k.1.trans (k.2 a).2.trans⟩
  · have z := (zp'_pos_iff (pr q m) h.ne).1 ((far l).trans_le' (mul_nonneg q0 (fibreWeight_nonneg q p)))
    rw [((single (q := ⟨q, m⟩) z).2 a).2, (s _).trunk h (mem_singleton_self q) (far l), dite_eq_left m]
  · obtain ⟨H, K, a, b, c, d, e⟩ := (s ⟨q, m⟩).flat q (mem_singleton_self q)
    refine ⟨H, K, a, b, c.mono le, d.mono le, fun {a p σ} h z => ?_⟩
    have k := single (q := ⟨q, m⟩) z
    rw [k.1, (k.2 a).1, (k.2 a).2]
    exact fun o => e h z (o.imp_right far)

end Stumps

variable [Fintype A] {R L T : ι → ℝ} {α : ι → A → ℝ} {S : ι → Finset ℕ}

variable (P) in
theorem Base.exists_stumps_prime {q : ι → ℕ} (r : 0 < ρ) (small : 12 * ρ * (Fintype.card A + 1) ≤ 1) (bL : Bounded R fun i => exp (L i)) (l0 : ∀ i, 0 ≤ L i)
    (hα : ∀ i a, |α i a| ≤ L i) (bq : Bounded R fun i => (q i : ℝ)) (pr : ∀ i, (q i).Prime) :
    ∃ B : ι → ℝ, Bounded R B ∧ ∀ i, ∀ Q ≥ B i, ∀ ω ≥ Q ^ 3, Nonempty (Stumps P ρ (α i) (L i) {q i} (Q ^ 3) ω) := by
  obtain ⟨C, C0, act⟩ := exists_actualBand P r
  obtain ⟨Z, sZ⟩ := ((convex_z (P := P)).add convex_z').exists_size
  have Z0 := sZ.nonneg
  refine ⟨fun i => max (max (4 * exp (L i) + 7) (exp (L i) * exp (L i) * exp 2 * q i)) (C * (exp (L i) * exp 1 * q i) ^ (2 * ⌈C⌉₊) * (Z + 1)), by bounded,
    fun i Q big ω w => ?_⟩
  specialize l0 i; specialize hα i; specialize pr i; beta_reduce at big
  generalize L i = L at l0 hα big; generalize q i = q at pr big; generalize α i = α at hα
  simp only [ge_iff_le, max_le_iff] at big
  obtain ⟨⟨big₁, big₂⟩, big₃⟩ := big
  rw [← exp_log (Nat.cast_pos.2 pr.pos)] at big₂ big₃
  simp only [← exp_add, ← exp_nat_mul] at big₂ big₃
  have half : 1 / 2 ≤ log q := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast pr.two_le))
  have l : 0 < log q := by linarith
  have thin : 12 * ρ ≤ 1 := le_trans (by simp [r]) small
  obtain ⟨s, -, gap⟩ := exists_gap α r (ℓ := log q) (by linarith)
  let f (x) := ⌊(x - s) / log q⌋
  have mono : Monotone f := fun _ _ h => by simp only [f]; gcongr
  have spec (x) : s + f x * log q ≤ x ∧ x < s + f x * log q + log q :=
    ⟨by linarith [Int.sub_floor_div_mul_nonneg (x - s) l], by linarith [Int.sub_floor_div_mul_lt (x - s) l]⟩
  clear_value f
  have int {u v : ℤ} (h : u ≤ v) : u * log q ≤ v * log q := by gcongr
  have int' {u v : ℤ} (h : u < v) : u * log q + log q ≤ v * log q := by simpa [add_mul] using int (Int.add_one_le_of_lt h)
  have inside {a σ} (h : |σ - α a| ≤ 2 * ρ) : s + f (α a) * log q + ρ ≤ σ ∧ σ ≤ s + f (α a) * log q + log q - ρ := by
    have x := gap a (f (α a)); have y := gap a (f (α a) + 1); have := spec (α a); push_cast at y
    rw [abs_of_nonneg (by linarith)] at x; rw [abs_of_nonpos (by linarith)] at y
    constructor <;> linarith [abs_le.1 h]
  let K := Icc (f (-L - 1)) (f (L + 1))
  have range {k} (m : k ∈ K) : -L - 1 - log q ≤ s + k * log q ∧ s + k * log q ≤ L + 1 :=
    ⟨by linarith [int (mem_Icc.1 m).1, spec (-L - 1)], by linarith [int (mem_Icc.1 m).2, spec (L + 1)]⟩
  have each (k) (m : k ∈ K) : ∃ t H H' : P → ℝ, (∀ p, 0 ≤ t p) ∧ (SizeLE t Q ∧ SizeLE H Q ∧ SizeLE H' Q) ∧
      (IsConvex (fun p => Q * (z p + z' p) - t p) ∧ IsConvex H ∧ IsConvex H') ∧
      ∀ p, z p = 0 → z' p = 0 → t p = tauFunctional (plateau (s + k * log q + ρ) (s + k * log q + log q - ρ) ρ) p ∧ H p = t p ∧ H' p = -t p := by
    have act (ε) := act (s + k * log q + ρ) (s + k * log q + log q - ρ) ε (by linarith)
    have le : C * exp (C * (|s + k * log q + ρ| + |s + k * log q + log q - ρ|)) * (Z + 1) ≤ Q := by
      grw [← big₃]; gcongr _ * exp ?_ * _; push_cast
      rw [mul_comm 2, mul_assoc, two_mul]; have := range m
      gcongr ?_ * (?_ + ?_)
      exacts [Nat.le_ceil C, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩]
    generalize C * exp _ = M at act le
    obtain ⟨H, c, sH, e, -⟩ := act 1 (.inl rfl)
    obtain ⟨H', c', sH', e', pos⟩ := act (-1) (.inr rfl)
    have le' : M ≤ Q := by nlinarith [sH.nonneg]
    refine ⟨fun p => M * (z p + z' p) - H' p, H, H', fun p => by linarith [pos p], ⟨((sZ.const_mul sH.nonneg).sub sH').mono (by linarith), sH.mono le', sH'.mono le'⟩,
      ⟨(((convex_z.add convex_z').const_mul (sub_nonneg.2 le')).add c').congr fun p => by ring, c, c'⟩, fun p x y => ?_⟩
    have e := e p (.inl x); have e' := e' p (.inl x)
    simp only [x, y, add_zero, mul_zero, abs_nonpos_iff] at e e' ⊢
    exact ⟨by linarith, by linarith, by linarith⟩
  choose! t H H' nonneg size convex value using each
  refine exists_piece (o := fun a => f (α a)) pr l0 (by linarith [add_one_le_exp L]) ?_ w
    (fun a => mem_Icc.2 ⟨mono (by linarith [abs_le.1 (hα a)]), mono (by linarith [abs_le.1 (hα a)])⟩) nonneg size convex (fun {a p σ} h o k m => ?_)
    (fun {a σ k} h m => ?_) fun {a σ} h k m => ?_
  · have e : (#K : ℝ) = f (L + 1) + 1 - f (-L - 1) := mod_cast Int.card_Icc_of_le _ _ (Int.le_add_one (mono (by linarith)))
    have : (f (L + 1) - f (-L - 1) - 1) * log q ≤ (4 * L + 4) * log q := by nlinarith [spec (L + 1), spec (-L - 1)]
    linarith [le_of_mul_le_mul_right this l, add_one_le_exp L]
  · refine (value k m p (z_of_tau h.ne) (z'_of_tau h.ne)).imp_left (·.trans ?_)
    have := inside h.le
    rw [band_eq_tau_mul_of_unique (σ := σ + (k - f (α a)) * log q), plateau_eq_one r (by linarith) (by linarith), mul_one]
    intro x ne e
    obtain ⟨j, rfl⟩ := (tau_ne_zero_iff pr o h.ne).1 ne
    obtain ⟨x, y⟩ := plateau_ne_zero (by linarith) r e
    obtain c | rfl | c := lt_trichotomy j (k - f (α a))
    on_goal 2 => simp
    all_goals have := int' c; push_cast at this; linarith
  · have := inside h; have := abs_lt.1 m
    exact mem_Icc.2 ⟨not_lt.1 fun c => by linarith [int' c, spec (-L - 1)], not_lt.1 fun c => by linarith [int' c, spec (L + 1)]⟩
  · constructor <;> exact big₂.trans' (exp_le_exp.2 (by linarith [inside h, range m, abs_le.1 h, abs_le.1 (hα a)]))

variable (P) in
theorem exists_stumps (r : 0 < ρ) (small : 12 * ρ * (Fintype.card A + 1) ≤ 1) (bL : Bounded R fun i => exp (L i)) (l0 : ∀ i, 0 ≤ L i)
    (hα : ∀ i a, |α i a| ≤ L i) (bT : Bounded R T) (hS : ∀ i, ∀ q ∈ S i, q.Prime ∧ q ≤ T i) :
    ∃ Q : ι → ℝ, Bounded R Q ∧ ∀ i, exp (L i + 1) ≤ Q i ∧ ∀ ω ≥ Q i, Nonempty (Stumps P ρ (α i) (L i) (S i) (Q i) ω) := by
  obtain ⟨B, b, h⟩ := Base.exists_stumps_prime P (q := fun x : Σ i, S i => x.2) r small (bL.comp Sigma.fst) (l0 ·.1) (hα ·.1)
    ((bT.comp Sigma.fst).of_nonneg (fun _ => Nat.cast_nonneg _) fun x => (hS _ _ x.2.2).2) fun x => (hS _ _ x.2.2).1
  obtain ⟨M, bM, one, le⟩ := b.exists_uniform (R := R) Sigma.fst
  have card := Base.bounded_card bT fun i q m => (hS i q m).2
  refine ⟨fun i => (#(S i) + exp (L i + 1)) * M i ^ 3, by simp only [exp_add]; bounded, fun i => ?_⟩
  have cube := one_le_pow₀ (n := 3) (one i)
  have big : 1 ≤ #(S i) + exp (L i + 1) := le_add_of_nonneg_of_le (by positivity) (one_le_exp (by linarith [l0 i]))
  refine ⟨by dsimp only; grw [← cube]; simp, fun ω w => ?_⟩
  have w := (le_mul_of_one_le_left (by positivity) big).trans w
  exact Stumps.join (hS i · · |>.1) (fun q => (h ⟨i, q⟩ _ ((le_abs_self _).trans (le ⟨i, q⟩)) ω w).some) (by positivity) (by linarith) big (by simp [exp_nonneg])

end GaussianTensorProducts
