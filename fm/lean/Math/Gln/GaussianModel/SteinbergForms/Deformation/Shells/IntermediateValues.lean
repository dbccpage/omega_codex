import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Evaluation
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.PeriodicValuations

noncomputable section

namespace SteinbergForms.Deform.Shell

open SteinbergRankThree.Half Filter IsUltrametricDist Polynomial
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal

variable [SteinbergRankThree.Datum] {ι κ : Type} [Fintype ι] [Finite κ] {c : Cl}

theorem eventually_dense {ε : ℝ} (p : 0 < ε) : ∀ᶠ 𝕜 : Coef in atTop, ∀ u, ∃ c ∈ 𝕜, ∃ v ∈ Set.Ioo u (u + ε), ‖c‖₊ = lev v := by
  obtain ⟨N, h⟩ := exists_nat_one_div_lt p
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (ℓ : Cl) N.succ_pos
  have o : (0 : ℝ) < 1 / (N + 1) := by positivity
  replace e : ‖c‖₊ = lev (1 / (N + 1)) := by
    rw [← pow_left_inj₀ zero_le zero_le N.succ_ne_zero, ← nnnorm_pow, e, lev_pow, Nat.cast_succ, mul_one_div_cancel (by positivity), lev_one, nnnorm_ell]
  filter_upwards [Coef.eventually_mem c] with 𝕜 m u
  obtain ⟨k, x, y⟩ := (existsUnique_add_zsmul_mem_Ioc o 0 u).exists
  rw [zero_add, zsmul_eq_mul] at x y
  exact ⟨c ^ k, zpow_mem m k, _, ⟨x, by linarith⟩, by rw [nnnorm_zpow, e, ← lev_rpow, NNReal.rpow_intCast]⟩

theorem exists_between {u v : ℝ} (h : u < v) : ∃ c : Cl, ∃ t ∈ Set.Ioo u v, ‖c‖₊ = lev t := by
  obtain ⟨_, k⟩ := (eventually_dense (sub_pos.2 h)).exists
  obtain ⟨c, -, k⟩ := k u; exact ⟨c, by rwa [add_sub_cancel] at k⟩

theorem eval_le_of_roots {p : Cl[X]} {t : Cl} (h : ∀ r ∈ p.roots, ‖t‖₊ ≤ ‖r‖₊) : ‖p.eval t‖₊ ≤ ‖p.eval 0‖₊ := by
  classical
  simp only [(IsAlgClosed.splits p).eval_eq_prod_roots, Finset.prod_multiset_map_count, nnnorm_mul, nnnorm_prod, nnnorm_pow, zero_sub, nnnorm_neg]
  gcongr with r m; exact sub_le (h r (Multiset.mem_toFinset.1 m)) le_rfl

theorem exists_eval_eq {p : κ → Cl[X]} (z : ∀ b, ‖(p b).eval 0‖₊ ≤ ‖c‖₊) {a} (l : ‖c‖₊ < ‖(p a).eval 1‖₊) :
    ∃ t, ‖t‖₊ ≤ 1 ∧ (∀ b, ‖(p b).eval t‖₊ ≤ ‖c‖₊) ∧ ∃ b, (p b).eval t = c := by
  have k {b} {t : Cl} (h : ∀ r ∈ (p b - C c).roots, ‖t‖₊ ≤ ‖r‖₊) : ‖(p b).eval t‖₊ ≤ ‖c‖₊ :=
    (le_congr (le_trans (by simpa using eval_le_of_roots h) (sub_le (z b) le_rfl))).2 le_rfl
  obtain ⟨r, m, o⟩ : ∃ r ∈ (p a - C c).roots, ‖r‖₊ < 1 := by contrapose! l; exact k (by simpa only [nnnorm_one])
  obtain ⟨t, h, e⟩ := Set.exists_min_image (⋃ b, {r | r ∈ (p b - C c).roots}) (‖·‖₊) (Set.finite_iUnion fun _ => Multiset.finite_toSet _) ⟨r, Set.mem_iUnion.2 ⟨a, m⟩⟩
  exact ⟨t, (e r (Set.mem_iUnion.2 ⟨a, m⟩)).trans o.le, fun b => k fun r m => e r (Set.mem_iUnion.2 ⟨b, m⟩),
    (Set.mem_iUnion.1 h).imp fun b m => by simpa [sub_eq_zero] using isRoot_of_mem_roots m⟩

theorem exists_ev_eq {f : κ → MvPowerSeries ι Cl} (A : ∀ b, f b ∈ analytic ι) (z : ∀ b, ev (f b) 0 = 0) {x : ι → Cl} (o : ‖x‖₊ < 1) (n : c ≠ 0) {a}
    (l : ‖c‖₊ < ‖ev (f a) x‖₊) : ∃ y : ι → Cl, (∀ i, ‖y i‖₊ ≤ ‖x i‖₊) ∧ (∀ b, ‖ev (f b) y‖₊ ≤ ‖c‖₊) ∧ ∃ b, ‖ev (f b) y‖₊ = ‖c‖₊ := by
  obtain ⟨B, u, v⟩ := _root_.exists_between (nnnorm_pos.2 n)
  have (b : κ) : ∃ p : Cl[X], ∀ t : Cl, ‖t‖₊ ≤ 1 → ‖ev (f b) (t • x) - p.eval t‖₊ < ‖c‖₊ := by
    obtain ⟨p, h⟩ := exists_polynomial (A b) o u
    refine ⟨p.aeval fun i => X * C (x i), fun t m => lt_of_le_of_lt ?_ v⟩
    have s : ‖t • x‖₊ ≤ ‖x‖₊ := (nnnorm_smul ..).trans_le (mul_le_of_le_one_left' m)
    convert h.ev_le s using 2
    rw [ev_sub (A b) (coe_mem_analytic p) (s.trans_lt o), ev_coe, ← coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]; simp [Pi.smul_def, mul_comm t, -X_mul_C]
  choose p h using this
  obtain ⟨t, m, k, b, e⟩ := exists_eval_eq (p := p) (fun b => (le_congr (h b 0 (by simp)).le).1 (by simp [z])) (a := a)
    (not_le.1 (mt (le_congr (h a 1 (by simp)).le).2 (by simpa)))
  exact ⟨t • x, fun i => (nnnorm_mul ..).trans_le (mul_le_of_le_one_left' m), fun b => (le_congr (h b t m).le).2 (k b), b, eq_of_sub_lt (h b t m) (by rw [e])⟩

end SteinbergForms.Deform.Shell
