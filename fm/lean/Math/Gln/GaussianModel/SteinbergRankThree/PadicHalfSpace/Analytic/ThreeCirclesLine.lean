import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.GridBounds
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.Harnack

noncomputable section
namespace SteinbergRankThree.Half.Harnack
open scoped Topology
open Real Filter Polynomial

variable [Datum] {p q : Cl[X]} {s : ℝ} {t : Cl}

def mass (p : Cl[X]) : (Cl → ℝ) →ₗ[ℝ] ℝ where
  toFun φ := (p.roots.map φ).sum
  map_add' _ _ := Multiset.sum_map_add
  map_smul' _ _ := Multiset.sum_map_mul_left

theorem counts_mass : Counts (mass p - mass q) {b | q.eval b = 0} := fun _ _ h =>
  sub_le_sub (Multiset.sum_map_le_sum_map _ _ fun b _ => (h b).1) (Multiset.sum_map_le_sum_map _ _ fun b m => ((h b).2 (isRoot_of_mem_roots m)).ge)

def gauss (p : Cl[X]) (s : ℝ) (t : Cl) : ℝ := ‖p.leadingCoeff‖ * (p.roots.map fun b => max (exp s) (dist t b)).prod

theorem gauss_eq (h : p ≠ 0) : gauss p s t = exp (log ‖p.leadingCoeff‖ + mass p (lg s t)) := by
  simp [gauss, mass, exp_add, exp_multiset_sum, Function.comp_def, lg, exp_log, h, exp_pos]

theorem norm_eval (p : Cl[X]) (t : Cl) : ‖p.eval t‖ = ‖p.leadingCoeff‖ * (p.roots.map fun b => dist t b).prod := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul]
  exact congrArg _ ((map_multiset_prod (normHom (α := Cl)) _).trans (by simp [dist_eq_norm]))

theorem norm_le_gauss : ‖p.eval t‖ ≤ gauss p s t := by
  rw [norm_eval, gauss]; gcongr _ * ?_
  exact Multiset.prod_map_le_prod_map₀ _ _ (by simp) (by simp)

theorem norm_eq_gauss (h : ∀ b, dist t b ≤ exp s → p.eval b ≠ 0) : ‖p.eval t‖ = gauss p s t := by
  rw [norm_eval, gauss, Multiset.map_congr rfl fun b m => max_eq_right (le_of_not_ge (h b · (isRoot_of_mem_roots m)))]

def outerBoundaryFilter (s : ℝ) (t : Cl) : Filter Cl := comap (dist · t) (𝓝[>] exp s)

instance : (outerBoundaryFilter s t).NeBot := ((nhdsGT_basis _).comap _).neBot_iff.2 fun {b} h => by
  obtain ⟨x, k⟩ := exists_nnnorm_between (a := ⟨_, exp_nonneg s⟩) (b := ⟨b, (exp_nonneg s).trans h.le⟩) h
  exact ⟨t + x, by rw [Set.mem_preimage, dist_self_add_left]; exact k⟩

theorem tendsto_dist_rim : Tendsto (dist · t) (outerBoundaryFilter s t) (𝓝[>] exp s) := tendsto_comap

theorem eventually_rim_max_dist_eq (b : Cl) : ∀ᶠ x in outerBoundaryFilter s t, max (dist x t) (dist t b) = dist x b :=
  (tendsto_dist_rim.eventually ((nhdsGT_le_nhdsNE _).trans (nhdsNE_le_cofinite _) (eventually_cofinite_ne (dist t b)))).mono
    fun _ h => (IsUltrametricDist.dist_eq_max_of_dist_ne_dist _ _ _ h).symm

theorem tendsto_gauss : Tendsto (fun x => ‖p.eval x‖) (outerBoundaryFilter s t) (𝓝 (gauss p s t)) := by
  simp only [norm_eval]
  exact (tendsto_multiset_prod _ fun b _ => ((tendsto_dist_rim.mono_right nhdsWithin_le_nhds).max tendsto_const_nhds).congr' (eventually_rim_max_dist_eq b)).const_mul _

theorem line_circles (N : ℕ) {ρ : ℝ} (pos : 0 < ρ) : ∃ C : ℕ, 0 < C ∧ ∀ (T : Finset Cl) (p q : Cl[X]), ∀ ε > 0, T.card ≤ N →
    (∀ c, c = 0 ∨ c = 1 → ∀ x, dist x c ≤ 2 → (∀ t ∈ T, dist x c ≤ 2 * dist x t) → q.eval x ≠ 0 ∧ ‖p.eval x‖ ≤ ‖q.eval x‖) →
    (∀ x, dist 1 x ≤ ρ → q.eval x ≠ 0) → (∀ x, ‖x‖ ≤ ρ → ‖p.eval x‖ ≤ ε ^ C * ‖q.eval x‖) → ‖p.eval 1‖ ≤ ε * ‖q.eval 1‖ := by
  obtain ⟨s, neg, lt⟩ := ((eventually_le_atBot 0).and (tendsto_exp_atBot.eventually_lt_const pos)).exists
  obtain ⟨Δ, d, two⟩ : ∃ Δ > 0, exp (2 * Δ) = 2 := ⟨log 2 / 2, by positivity, by rw [mul_div_cancel₀ _ two_ne_zero, exp_log two_pos]⟩
  have dbl (s) : exp (s + Δ) = 2 * exp (s - Δ) := by rw [← two, ← exp_add]; ring_nf
  obtain ⟨C, c, H⟩ := harnack Cl N d |s|
  refine ⟨C * C, by positivity, fun T p q ε e card good free small => ?_⟩
  obtain rfl | np := eq_or_ne p 0
  · rw [eval_zero, norm_zero]; positivity
  have nq : q ≠ 0 := by rintro rfl; simpa [pos.le] using free 1
  let κ := log ‖p.leadingCoeff‖ - log ‖q.leadingCoeff‖
  have E {ε} (e : 0 < ε) {s t} : gauss p s t ≤ ε * gauss q s t ↔ κ + (mass p - mass q) (lg s t) ≤ log ε := by
    rw [gauss_eq np, gauss_eq nq, ← div_le_iff₀ (exp_pos _), ← exp_sub, ← le_log_iff_exp_le e, add_sub_add_comm]; rfl
  have L {ε} (e : 0 < ε) {s t} (h : ∀ᶠ x in outerBoundaryFilter s t, ‖p.eval x‖ ≤ ε * ‖q.eval x‖) :=
    (E e).1 (le_of_tendsto_of_tendsto tendsto_gauss (tendsto_gauss.const_mul ε) h)
  have K (c) (o : c = 0 ∨ c = 1) := H (κ := κ) (c := c) (counts_mass (p := p) (q := q)) card fun s l => by
    have lt {u} (h : u ≤ s + Δ) : exp u < 2 := two ▸ exp_lt_exp.2 (by linarith)
    refine ⟨fun b z k => ?_, fun t k u a b => (L one_pos ?_).trans_eq log_one⟩
    · by_contra! n
      exact (good c o b ((sym k).trans (lt le_rfl).le) fun t m => by linarith [sym k, dbl s, n t m, dist_comm t b]).1 z
    filter_upwards [tendsto_dist_rim.eventually (Ioo_mem_nhdsGT (lt b)), T.eventually_all.2 fun b _ => eventually_rim_max_dist_eq b] with x m j
    rw [one_mul]
    refine (good c o x (tri m.2.le ((sym k).trans (lt le_rfl).le)) fun v i => ?_).2
    have j := le_sup_left.trans_eq (j v i)
    exact tri (b := t) (by linarith [dist_nonneg (x := x) (y := t)]) (by linarith [sym k, dbl s, exp_le_exp.2 a, m.1])
  have A := L (pow_pos e (C * C)) ((tendsto_dist_rim (t := 0)).eventually (Ioo_mem_nhdsGT lt) |>.mono fun x m => small x (by simpa using m.2.le))
  have B := K 0 (.inl rfl) s neg 0 le_rfl (by simp)
  have D := K 1 (.inr rfl) 0 le_rfl s neg (by simp)
  rw [logFunction_congr (s := 0) (c := 1) (t := 0) (by simp)] at D
  rw [norm_eq_gauss fun b h => free b (h.trans lt.le)]
  refine norm_le_gauss.trans ((E e).2 (le_of_mul_le_mul_left (a := (C : ℝ) * C) ?_ (by positivity)))
  rw [log_pow, Nat.cast_mul] at A
  linarith [mul_le_mul_of_nonneg_left D C.cast_nonneg]

end SteinbergRankThree.Half.Harnack
