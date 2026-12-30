import Gln.GaussianModel.SteinbergForms.Sheets.CircleGenericPoint
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.AnalyticProblems
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace SteinbergForms.Canonical.Types
open SteinbergRankThree Filter Topology Finset Polynomial SteinbergForms.Filling.Chow SteinbergForms.Sheets.Circles
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {ι S : Type} [Fintype ι] {f : Cl[X]} {x o : Cl} {R A B ε : ℝ}

theorem ultra (x y z : Cl) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by simpa only [dist_eq_norm] using IsUltrametricDist.dist_triangle_max x y z

theorem exists_generic (s : Multiset Cl) (w π : Cl) : ∃ x, ‖x - w‖ ≤ ‖π‖ ∧ ∀ α ∈ s, max ‖π‖ ‖w - α‖ ≤ ‖x - α‖ := by
  obtain ⟨ω, l, d⟩ := exists_residues
  have near (n) : ‖w + π * ω n - w‖ ≤ ‖π‖ := by simpa using mul_le_of_le_one_right (norm_nonneg π) (l n)
  have far (α) : ∀ᶠ n in cofinite, ‖π‖ ≤ ‖w + π * ω n - α‖ := Set.Subsingleton.finite fun a i b j => by_contra fun n => by
    have := ultra (w + π * ω a) α (w + π * ω b)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at i j
    rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul, norm_sub_rev α] at this
    nlinarith [d n, norm_nonneg π, max_lt i j]
  obtain ⟨n, h⟩ := (s.finite_toSet.eventually_all.2 fun α _ => far α).exists
  refine ⟨w + π * ω n, near n, fun α i => max_le (h α i) ?_⟩
  grw [ultra w (w + π * ω n) α, norm_sub_rev w, near, h α i, max_self]

theorem pow_le_prod {w π : ι → Cl} {s : ι → ℝ} (e : ι → ℕ) (h : ∀ i z, ‖z - w i‖ ≤ ‖π i‖ → ‖f.eval z‖ ≤ s i)
    (k : ∀ α, ‖x - α‖ ^ ∑ i, e i ≤ ∏ i, max ‖π i‖ ‖w i - α‖ ^ e i) : ‖f.eval x‖ ^ ∑ i, e i ≤ ∏ i, s i ^ e i := by
  choose y near far using fun i => exists_generic f.roots (w i) (π i)
  refine le_trans ?_ (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i _ (near i)) _)
  simp only [(IsAlgClosed.splits f).eval_eq_prod_roots, norm_mul, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  gcongr _ * ?_
  generalize f.roots = t at far
  induction t using Multiset.induction with
  | empty => simp
  | cons α t l =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, mul_pow, prod_mul_distrib]
    grw [k, l fun i _ m => far i _ (Multiset.mem_cons_of_mem m)]
    gcongr with i; exact far i α (by simp)

set_option maxHeartbeats 800000 in
theorem le_of_spread {n l : ℕ} {w : Fin (n + 1) → Cl} {r π : Cl} (near : ∀ a, ‖w a - o‖ ≤ R) (far : Pairwise fun a b => R ≤ ‖w a - w b‖)
    (small : R ^ (l + 1) ≤ ‖r‖ * ‖π‖ ^ l) (h : ∀ a z, ‖z - w a‖ ≤ ‖r‖ → ‖f.eval z‖ ≤ A) (k : ∀ z, ‖z - o‖ ≤ ‖π‖ → ‖f.eval z‖ ≤ B) (m : ‖x - o‖ ≤ R) :
    ‖f.eval x‖ ^ (l + (n + 1)) ≤ B ^ l * A ^ (n + 1) := by
  have := pow_le_prod (f := f) (x := x) (w := (Option.elim · o w)) (π := (·.elim π fun _ => r)) (s := (·.elim B fun _ => A)) (·.elim l fun _ => 1)
    (Option.forall.2 ⟨k, h⟩)
  simp only [Fintype.sum_option, Fintype.prod_option, Option.elim, sum_const, prod_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, pow_one] at this
  refine this fun α => ?_
  obtain ⟨a, min⟩ := Finite.exists_min fun b => ‖w b - α‖
  have tri (b) : ‖o - α‖ ≤ max R ‖w b - α‖ := by grw [ultra o (w b) α, norm_sub_rev o, near]
  have big (b) : max R ‖o - α‖ ≤ max ‖r‖ ‖w (a.succAbove b) - α‖ := by
    have : R ≤ ‖w (a.succAbove b) - α‖ := (far (a.succAbove_ne b)).trans <| by grw [ultra _ α (w a), norm_sub_rev α, min (a.succAbove b), max_self]
    exact le_max_of_le_right (max_le this ((tri _).trans (max_le this le_rfl)))
  have one : max R ‖o - α‖ ^ (l + 1) ≤ max ‖r‖ ‖w a - α‖ * max ‖π‖ ‖o - α‖ ^ l := by
    obtain c | c := le_or_gt ‖o - α‖ R
    · grw [max_eq_left c, small, ← le_max_left, ← le_max_left]
    · grw [max_eq_right c.le, pow_succ', ← le_max_right, ← le_max_right]
      gcongr ?_ * _; exact (le_max_iff.1 (tri a)).resolve_left c.not_ge
  grw [ultra x o α, m, Fin.prod_univ_succAbove _ a, ← mul_assoc, mul_comm (_ ^ l), ← one, ← prod_le_prod₀ (fun _ _ => by positivity) fun b _ => big b]
  simp [← pow_add, add_assoc, add_comm 1]

theorem exists_trace {q : ℕ} {ζ : Cl} (h : IsPrimitiveRoot ζ q) (f : Cl[X]) : ∃ F : Cl[X], ∀ z, F.eval (z ^ q) = ∑ i ∈ range q, f.eval (ζ ^ i * z) := by
  induction f using Polynomial.induction_on' with
  | add f g a b => exact ⟨a.choose + b.choose, by simp [a.choose_spec, b.choose_spec, sum_add_distrib]⟩
  | monomial n c =>
    simp only [eval_monomial, mul_pow, ← mul_sum, ← sum_mul, pow_right_comm ζ _ n]
    by_cases d : q ∣ n
    · obtain ⟨j, rfl⟩ := d
      exact ⟨C (c * q) * X ^ j, by simp [pow_mul, h.pow_eq_one, mul_assoc]⟩
    · rw [geom_sum_eq (mt (h.dvd_of_pow_eq_one n) d), pow_right_comm, h.pow_eq_one]
      exact ⟨0, by simp⟩

theorem le_on_tree {q a b : ℕ} {π ϖ : Cl} (p : 0 < q) (one : ‖o‖ ≤ 1 ∧ ‖π‖ ≤ 1 ∧ ‖ϖ‖ ≤ 1) (pA : 0 < A) (pB : 0 < B)
    (h : ∀ z, ‖z ^ q - o‖ ≤ ‖π‖ → ‖f.eval z‖ ≤ A) (k : ∀ z, ‖z ^ q - o‖ ≤ ‖ϖ‖ → ‖f.eval z‖ ≤ B) (u : ‖x‖ = 1)
    (m : ‖x ^ q - o‖ ^ (a + b) ≤ ‖π‖ ^ a * ‖ϖ‖ ^ b) : ‖f.eval x‖ ^ (a + b) ≤ A ^ a * B ^ b := by
  have := NeZero.of_pos p
  obtain ⟨ζ, r⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Cl q
  have nζ : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) p.ne').1 (by rw [← norm_pow, r.pow_eq_one, norm_one])
  obtain ⟨L, int, pos, zero⟩ : ∃ L : Cl[X], (∀ z, ‖z‖ ≤ 1 → ‖L.eval z‖ ≤ 1) ∧ L.eval x ≠ 0 ∧ ∀ i ∈ range q, i ≠ 0 → L.eval (ζ ^ i * x) = 0 := by
    refine ⟨∏ i ∈ (range q).erase 0, (X - C (ζ ^ i * x)), ?_⟩
    simp only [eval_prod, eval_sub, eval_X, eval_C, norm_prod]
    refine ⟨fun z l => prod_le_one₀ (by simp) fun i _ => by simpa [l, nζ, u] using ultra z 0 (ζ ^ i * x), prod_ne_zero_iff.2 fun i m e => ?_,
      fun i m n => prod_eq_zero (mem_erase.2 ⟨n, m⟩) (sub_self _)⟩
    rw [mem_erase, mem_range] at m
    exact r.pow_ne_one_of_pos_of_lt m.1 m.2 ((mul_eq_right₀ (by rintro rfl; simp at u)).1 (sub_eq_zero.1 e).symm)
  have key (j : ℕ) : (‖L.eval x‖ * ‖f.eval x‖ ^ j) ^ (a + b) ≤ (A ^ j) ^ a * (B ^ j) ^ b := by
    obtain ⟨F, e⟩ := exists_trace r (L * f ^ j)
    have bound {π : Cl} {A} (l : ‖π‖ ≤ 1) (pA : 0 < A) (h : ∀ z, ‖z ^ q - o‖ ≤ ‖π‖ → ‖f.eval z‖ ≤ A) (t) (i : ‖t - o‖ ≤ ‖π‖) : ‖F.eval t‖ ≤ A ^ j := by
      obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t p
      have : ‖z‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) p.ne').1 (by simpa using (ultra _ o 0).trans (max_le (i.trans l) (by simpa using one.1)))
      refine e z ▸ IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun n _ => ?_
      grw [eval_mul, eval_pow, norm_mul, norm_pow, int _ (by simpa [nζ]), h _ (by rwa [mul_pow, pow_right_comm, r.pow_eq_one, one_pow, one_mul]), one_mul]
    have := pow_le_prod (f := F) (x := x ^ q) (w := fun _ => o) (π := ![π, ϖ]) (s := ![A ^ j, B ^ j]) ![a, b]
      (Fin.forall_fin_two.2 ⟨bound one.2.1 pA h, bound one.2.2 pB k⟩) fun α => by
        simp only [Fin.sum_univ_two, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
        obtain c | c := le_max_iff.1 (ultra (x ^ q) o α)
        · grw [c, m, ← le_max_left, ← le_max_left]
        · grw [c, ← le_max_right, ← le_max_right, pow_add]
    rw [e, sum_eq_single_of_mem 0 (mem_range.2 p) fun i m n => by simp [zero i m n]] at this
    simpa using this
  by_contra! c
  have pos := pow_pos (norm_pos_iff.2 pos) (a + b)
  obtain ⟨j, l⟩ := pow_unbounded_of_one_lt (‖L.eval x‖ ^ (a + b))⁻¹ ((one_lt_div (by positivity)).2 c)
  rw [div_pow, lt_div_iff₀ (by positivity), inv_mul_lt_iff₀ pos] at l
  exact l.not_ge (by convert key j using 1 <;> ring)

variable {z : S → Cl} {φ : S → ℝ} {π : Cl}

variable (z φ) in
def Often (o : Cl) (R s : ℝ) : Prop := ∀ n, ∃ y : Fin n → S, (∀ a, ‖z (y a) - o‖ ≤ R ∧ φ (y a) ≤ s) ∧ Pairwise fun a b => R ≤ ‖z (y a) - z (y b)‖

theorem often_of_filter {X : Type} {l : Filter X} [l.NeBot] (y : X → S) (h : ∀ᶠ a in l, ‖z (y a) - o‖ ≤ R ∧ φ (y a) ≤ A)
    (k : ∀ b, ∀ᶠ a in l, R ≤ ‖z (y a) - z (y b)‖) : Often z φ o R A := fun n => by
  obtain ⟨f, a, b⟩ := exists_seq_of_forall_finset_exists (fun a => ‖z (y a) - o‖ ≤ R ∧ φ (y a) ≤ A) (fun b a => R ≤ ‖z (y a) - z (y b)‖)
    fun s _ => (h.and (s.eventually_all.2 fun b _ => k b)).exists
  refine ⟨fun i => y (f i), fun _ => a _, fun i j e => ?_⟩
  obtain c | c := e.lt_or_gt
  exacts [(b i j c).trans (norm_sub_rev ..).le, b j i c]

theorem exists_weak (b : ∀ y, ‖z y‖ ≤ 1) {U} (h : U ∈ weak (Algebra.adjoin Cl {z})) : ∃ r > 0, ∀ y o, ‖z y - z o‖ ≤ r → (y, o) ∈ U := by
  suffices comap (fun p : S × S => z p.1 - z p.2) (𝓝 0) ≤ weak (Algebra.adjoin Cl {z}) by
    obtain ⟨r, p, l⟩ := (Metric.nhds_basis_closedBall.comap _).mem_iff.1 (this h)
    exact ⟨r, p, fun y o m => l (by simpa)⟩
  refine le_iInf₂ fun f m => Tendsto.le_comap (And.right (a := ∃ C, ∀ y, ‖f y‖ ≤ C) ?_)
  induction m using Algebra.adjoin_induction with
  | mem f m => cases m; exact ⟨⟨1, b⟩, tendsto_comap⟩
  | algebraMap c => exact ⟨⟨‖c‖, by simp⟩, by simpa using tendsto_const_nhds⟩
  | add f g _ _ a b => exact ⟨⟨_, fun y => norm_add_le_of_le (a.1.choose_spec y) (b.1.choose_spec y)⟩, by simpa [add_sub_add_comm] using a.2.add b.2⟩
  | mul f g _ _ a b =>
    obtain ⟨⟨C, c⟩, a⟩ := a
    obtain ⟨⟨D, d⟩, b⟩ := b
    refine ⟨⟨_, fun y => norm_mul_le_of_le (c y) (d y)⟩, ?_⟩
    refine squeeze_zero_norm (fun p => ?_) (by simpa using (a.norm.mul_const D).add (b.norm.const_mul C))
    grw [← c p.2, ← d p.1, ← norm_mul, ← norm_mul, ← norm_add_le]
    simp [sub_mul, mul_sub]

theorem exists_poly (h : HasFlatMinorants (Algebra.adjoin Cl {z}) (weak (Algebra.adjoin Cl {z})) φ) (b : ∀ y, ‖z y‖ ≤ 1) (onto : ∀ x, ‖x - 1‖ ≤ ‖π‖ → ∃ y, z y = x)
    {o : ι → Cl} {R s : ι → ℝ} (mem : ∀ i, ‖o i - 1‖ ≤ ‖π‖) (rad : ∀ i, R i ∈ Set.Ioo 0 ‖π‖) (often : ∀ i, Often z φ (o i) (R i) (s i)) (y) (e : 0 < ε) :
    ∃ f : Cl[X], ∃ k > (0 : ℝ), (∀ i x, ‖x - o i‖ ≤ R i → ‖f.eval x‖ ≤ (ℓ : ℝ) ^ ((s i + ε) * k)) ∧ (ℓ : ℝ) ^ ((φ y - ε) * k) ≤ ‖f.eval (z y)‖ := by
  have one := Leaf.ell_gt
  obtain ⟨C, h⟩ := h
  obtain ⟨U, u, h⟩ := h _ (half_pos e)
  obtain ⟨ρ, p, u⟩ := exists_weak b u
  obtain ⟨δ, δ0, l, lR⟩ := ((eventually_le_nhds p).and (eventually_all.2 fun i => eventually_le_nhds (rad i).1)).exists_gt
  obtain ⟨r, r0, lr⟩ := NormedField.exists_norm_lt Cl δ0
  have pos (i) := (rad i).1.trans (rad i).2
  obtain ⟨l', small⟩ := (eventually_all.2 fun i => (((tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos (rad i).1 (pos i)).le
    ((div_lt_one (pos i)).2 (rad i).2)).mul_const (R i)).eventually_le_const ((zero_mul _).trans_lt r0))).exists
  obtain ⟨n, big⟩ := (eventually_all.2 fun i => (tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos e)).eventually_ge_atTop (l' * (C - s i - ε))).exists
  choose w near far using fun i => often i (n + 1)
  classical
  obtain ⟨g, m, k, k0, all, le, ge⟩ := h y (univ.image (Function.uncurry w))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨f, rfl⟩ := m
  have ev (y) : (aeval z).toRingHom f y = f.eval (z y) := aeval_fn_apply ..
  simp only [ev] at all le ge
  refine ⟨f, k, k0, fun i x m => ?_, le_trans (by gcongr <;> linarith) ge⟩
  have get (x) (m : ‖x - o i‖ ≤ ‖π‖) := onto x ((ultra ..).trans (max_le m (mem i)))
  refine le_of_pow_le_pow_left₀ (n := l' + (n + 1)) (by simp) (by positivity) ((le_of_spread (r := r) (π := π) (A := (ℓ : ℝ) ^ ((s i + ε / 2) * k))
    (B := (ℓ : ℝ) ^ (C * k)) (fun a => (near i a).1) (far i) ?_ (fun a x m => ?_) (fun x m => let ⟨y, e⟩ := get x m; e ▸ all y) m).trans ?_)
  · simpa only [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos (pos i) _), ← pow_succ] using small i
  · obtain ⟨y, rfl⟩ := get x ((ultra _ (z (w i a)) _).trans (max_le (by linarith [lR i, (rad i).2]) ((near i a).1.trans (rad i).2.le)))
    grw [le _ (mem_image_of_mem _ (mem_univ (i, a))) y (u _ _ (by simp; linarith))]
    gcongr; exacts [one.le, (near i a).2]
  · simp only [← Real.rpow_mul_natCast Leaf.ell_gt_zero.le, ← Real.rpow_add Leaf.ell_gt_zero, Real.rpow_le_rpow_left_iff one]
    push_cast; nlinarith [big i, mul_pos e k0]

end SteinbergForms.Canonical.Types
