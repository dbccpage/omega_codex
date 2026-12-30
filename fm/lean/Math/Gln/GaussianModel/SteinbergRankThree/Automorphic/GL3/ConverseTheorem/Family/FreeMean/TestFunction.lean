import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.Vanishing

noncomputable section
namespace AutomorphicGLn.Family.Free
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse MvPolynomial NumberField Real
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {n p₀ : ℕ} {ψ : AddChar (Adele k) Circle} {f : G k n → ℂ} {v : Place k}
  {B : Poly k} {a a' : Power k →₀ ℕ}

theorem val_prime (hp : p₀.Prime) (hv : below v ≠ p₀) (j : ℕ) : Valued.v (((p₀ ^ j : ℕ) : Adele k).2 v) = 1 :=
  val_natCast_eq_one_iff.2 fun h => hv ((Nat.prime_dvd_prime_iff_eq (prime_below v) hp).1 ((prime_below v).dvd_of_dvd_pow h))

theorem whittakerAt_of (hψ : IsChar p₀ ψ) (hv : below v ≠ p₀) (hf : IsWhittaker ψ f) (un : Fixed (congruence n {v} 0) f) :
    IsWhittakerAt v ψ f := by
  refine ⟨fun x h1 h2 => ?_, fun u hu => hf u hu.1, un⟩
  have e (y : Adele k) : x * y = singleAt v (x.2 v * y.2 v) := adele_ext (by simp [h1]) fun w => by
    by_cases c : w = v
    · subst c; simp
    · simp [c, h2]
  have h := hψ.local (x.2 v)
  rw [← pow_one p₀, val_prime hψ.prime hv] at h
  simp only [Divides, Nat.cast_zero, neg_zero, WithZero.exp_zero, e, h]
  exact ⟨fun H y => H _, fun H b => by simpa using H (singleAt v b)⟩

theorem fixed_of_test (hp : p₀.Prime) (hf : IsTest p₀ ψ 0 f) (hv : below v ≠ p₀) : Fixed (congruence n {v} 0) f := fun g hg => by
  refine hf.level g ⟨by simpa using agree_none_iff.1 (hg.1 none (by simp)), fun w => (hg.2 w).1, fun i j w => ?_⟩
  by_cases c : w = v
  · subst c; rw [val_prime hp hv]; simpa only [Divides, Pi.zero_apply, Nat.cast_zero, neg_zero, WithZero.exp_zero] using (hg.2 w).2 i j
  · simp [hg.1 (some w) (by simpa) i j]

def detOrd (g : G k n) : Place k →₀ ℤ := ideleOrd (Matrix.GeneralLinearGroup.det g)

theorem val_det (g : G k n) (v) : Valued.v (g.1.det.2 v) = WithZero.exp (-detOrd g v) :=
  val_eq_ideleOrd (Matrix.GeneralLinearGroup.det g) v

theorem detOrd_eq_iff {g : G k n} {l : ℤ} : detOrd g v = l ↔ Valued.v (g.1.det.2 v) = WithZero.exp (-l) := by
  rw [val_det, WithZero.exp_inj, neg_inj]

theorem detOrd_nonneg {g : G k n} (h : IsInt g.1.det) (v) : 0 ≤ detOrd g v := by
  have := h v
  rw [val_det, ← WithZero.exp_zero, WithZero.exp_le_exp] at this; omega

theorem norm_det_le {g : G k n} (h : IsInt g.1.det) (S : Finset (Place k)) : ‖g.1.det.2‖ ≤ exp (-∑ v ∈ S, detOrd g v * log (ResidueFieldSize v)) := by
  have e : ‖g.1.det.2‖ = exp (-∑ v ∈ (detOrd g).support, detOrd g v * log (ResidueFieldSize v)) := by
    rw [← Finset.sum_neg_distrib, exp_sum]
    refine (finNorm_eq_prod (Matrix.GeneralLinearGroup.det g)).trans (Finset.prod_congr rfl fun v _ => ?_)
    simp [← rpow_intCast, rpow_def_of_pos (placeNorm_pos₈ v), detOrd, mul_comm, exp_neg]
  rw [e, exp_le_exp, neg_le_neg_iff, ← Finset.sum_filter_of_ne (s := S) (p := (detOrd g · ≠ 0)) fun v _ z => by simpa using left_ne_zero_of_mul z]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv => by simpa using (Finset.mem_filter.1 hv).2) fun v _ _ => ?_
  have := detOrd_nonneg h v; positivity

theorem of_mem_supp {g : G k n} (h : g ∈ supp k n 0) : (∀ i j : Fin n, i.1 + 1 = n → IsInt (g i j)) ∧ ∀ v, detOrd g v ≤ 0 := by
  obtain ⟨u, hu, t, κ, hκ, rfl, ht, le⟩ := h
  refine ⟨fun i j e => ?_, fun v => ?_⟩
  · rw [mul_assoc, Units.val_mul, Matrix.mul_apply]
    refine .sum fun m _ => .mul ?_ ?_
    · rw [hu i m (by omega), Units.val_one, Matrix.one_apply]; split_ifs <;> simp
    · rw [torus_mul_apply]; exact (ht m).1.mul (isInt_of_mem_maximalCompact hκ _ _)
  have int : IsInt (u * torus t * κ).1.det := by
    simp only [Units.val_mul, Matrix.det_mul, det_of_mem_Uni hu, one_mul, det_torus]
    exact (IsInt.prod fun i _ => (ht i).1).mul fun v => by simp [(hκ.2 v).2]
  have := norm_det_le int {v}
  rw [norm_det_snd_mul, norm_det_snd_mul, det_of_mem_Uni hu, norm_det_torus, (norm_det_of_mem_maximalCompact hκ).2, Prod.snd_one, finNorm_one,
    one_mul, mul_one, Finset.sum_singleton] at this
  exact_mod_cast nonpos_of_mul_nonpos_left (neg_le_neg_iff.1 (exp_le_exp.1 (le.trans this))) (log_pos (mod_cast two_le_placeNorm₃ v))

theorem flickerIntegral₂_act_sum (c : Continuous f) (cpt : CompactMod (Uni k n) f) {ι : Type*} (s : Finset ι) (z : ι → ℂ) (B : ι → Poly k) :
    flickerIntegral₂ (act (∑ i ∈ s, z i • B i) f) = ∑ i ∈ s, z i * flickerIntegral₂ (act (B i) f) := by
  simp only [act_sum, act_smul]
  exact flickerIntegral₂_sum _ (fun _ => continuous_act c _) fun _ => cpt.act _

theorem log_below_pos (v : Place k) : 0 < log (below v) := log_pos (mod_cast (prime_below v).one_lt)

theorem log_below_le (v : Place k) : log (below v) ≤ log (ResidueFieldSize v) :=
  log_le_log (mod_cast (prime_below v).pos) (mod_cast Nat.minFac_le (by have := two_le_placeNorm₃ v; omega))

theorem le_of_log {l : ℕ} (h : l * log (ResidueFieldSize v) ≤ n * log (below v)) : l ≤ n := by
  have := log_below_le v
  exact_mod_cast le_of_mul_le_mul_right (a := log (below v)) (b := l) (c := n) (le_trans (by gcongr ?_ * ?_) h) (log_below_pos v)

variable [IsImaginaryQuadratic k]

theorem exists_places (s : Finset (Power k)) : ∃ S : Finset (Place k), (∀ v, v ∈ S ↔ ∃ x ∈ s, below v = below x.1) ∧
    ∀ l : Place k → ℝ, ∑ v ∈ S, l (bar v) * log (ResidueFieldSize v) = ∑ v ∈ S, l v * log (ResidueFieldSize v) := by
  have h (v) : v ∈ s.biUnion (fun x => {x.1, bar x.1}) ↔ ∃ x ∈ s, below v = below x.1 := by simp [below_eq_iff]
  exact ⟨_, h, fun l => Finset.sum_bijective bar (Function.Involutive.bijective bar_bar) (fun v => by rw [h, h, below_bar]) (by simp)⟩

variable (hψ : IsChar p₀ ψ) (hf : IsTest p₀ ψ 0 f)
include hψ hf

theorem test_eq_zero (ex : ∀ x, x ∈ a.support ∨ x ∈ a'.support → below x.1 ≠ p₀ ∧ ¬(below x.1 : ℤ) ∣ discr k)
    (le : expo (bar v) a' + expo (bar v) a ≤ n) (lt : expo (bar v) a' < expo v a) :
    flickerIntegral₂ (act (normal (monomial a 1) * monomial a' 1) f) = 0 := by
  obtain ⟨x, hx, rfl⟩ := exponent_pos_iff.1 (Nat.zero_lt_of_lt lt)
  have h := ex x (.inl hx)
  refine flickerIntegral₂_normal_mul_eq_zero (l := 0) ⟨hf.smooth.continuous [], hf.compactMod, hf.real⟩ h.2
    (fun w e => whittakerAt_of hψ (e ▸ h.1) hf.whittaker (fixed_of_test hψ.prime hf (e ▸ h.1)))
    (fun g z => (of_mem_supp (hf.support z)).1) (fun g z => ?_) (fun y hy => fixed_of_test hψ.prime hf (ex y hy).1) (by omega) (by omega)
  rw [val_det, WithZero.exp_le_exp, neg_le_neg_iff]
  exact (of_mem_supp (hf.support z)).2 _

theorem test_mean (ex : ∀ x ∈ B.vars, below x.1 ≠ p₀ ∧ ¬(below x.1 : ℤ) ∣ discr k) (le : ∀ a ∈ B.support, ∀ v, expo v a ≤ n) :
    flickerIntegral₂ (act B f) = gauss B * flickerIntegral₂ f := by
  have sum (s : Finset (Power k →₀ ℕ)) (z : _ → ℂ) (B : _ → Poly k) (h : ∀ i ∈ s, flickerIntegral₂ (act (B i) f) = gauss (B i) * flickerIntegral₂ f) :
      flickerIntegral₂ (act (∑ i ∈ s, z i • B i) f) = gauss (∑ i ∈ s, z i • B i) * flickerIntegral₂ f := by
    rw [flickerIntegral₂_act_sum (f := f) (hf.smooth.continuous []) hf.compactMod, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by simp [h i hi, mul_assoc]
  rw [eq_sum_smul B]
  refine sum _ _ _ fun a ha => ?_
  obtain ⟨b, e, hb⟩ := exists_normal_eq a
  rw [← e, normal_eq_sum]
  refine sum _ _ _ fun c hc => ?_
  by_cases z : c = 0
  · simp [z]
  obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.2 z
  have lt : expo (bar x.1) 0 < expo x.1 c := by rw [map_zero]; exact exponent_pos_iff.2 ⟨x, hx, rfl⟩
  have h1 := test_eq_zero hψ hf (fun y hy => ex y (support_subset_vars_of_mem_support ha
    (Finsupp.support_mono (hb c hc) (hy.resolve_right (by simp))))) (by simpa using (exponent_mono₂ (hb c hc)).trans (le a ha _)) lt
  have h2 := gauss_normal_mul_eq_zero lt
  rw [show monomial 0 (1 : ℂ) = (1 : Poly k) by simp, mul_one] at h1 h2
  rw [h1, h2, zero_mul]

theorem test_monomials {y : ℝ} (ex : ∀ x, x ∈ a.support ∨ x ∈ a'.support → below x.1 ≠ p₀ ∧ ¬(below x.1 : ℤ) ∣ discr k)
    (large : ∀ x ∈ a.support, 2 * y + 1 ≤ n * log (below x.1)) (near : |monomialDegree a - y| ≤ 1 / 4) (le : monomialDegree a' ≤ y + 1 / 3) :
    flickerIntegral₂ (act (normal (monomial a 1) * monomial a' 1) f) = gauss (normal (monomial a 1) * monomial a' 1) * flickerIntegral₂ f := by
  have near := abs_le.1 near
  have small (x) (hx : x ∈ a.support) (v : Place k) (e : below v = below x.1) : expo v a' + expo v a ≤ n :=
    le_of_log (v := v) (by rw [e]; push_cast; linarith [large x hx, exponent_mul_log_le_monomialDegree v a, exponent_mul_log_le_monomialDegree v a'])
  by_cases! H : ∃ v, expo (bar v) a' < expo v a
  · obtain ⟨v, lt⟩ := H
    obtain ⟨x, hx, rfl⟩ := exponent_pos_iff.1 (Nat.zero_lt_of_lt lt)
    rw [test_eq_zero hψ hf ex (small x hx _ (below_bar _)) lt, gauss_normal_mul_eq_zero lt, zero_mul]
  refine test_mean hψ hf (fun x hx => ex x (mem_vars_normal_mul hx)) fun m hm v => ?_
  obtain ⟨c, hc, c', hc', rfl⟩ := Finset.mem_add.1 (support_mul _ _ hm)
  rw [Finset.mem_singleton.1 (support_monomial_subset hc'), map_add]
  have := exponent_mono₂ (v := v) ((normal_monomial_le a).1 c hc)
  by_cases o : ∃ x ∈ a.support, below v = below x.1
  · obtain ⟨x, hx, e⟩ := o
    have := small x hx v e; omega
  have z (w : Place k) (e : below v = below w) : expo w a = 0 :=
    Nat.eq_zero_of_not_pos fun h => by obtain ⟨x, hx, rfl⟩ := exponent_pos_iff.1 h; exact o ⟨x, hx, e⟩
  suffices expo v a' = 0 by have := z v rfl; omega
  refine Nat.eq_zero_of_not_pos fun pos => ?_
  obtain ⟨x, hx, rfl⟩ := exponent_pos_iff.1 pos
  obtain ⟨S, hS, swap⟩ := exists_places (a.support ∪ a'.support)
  have h := Finset.single_le_sum (f := fun v => (expo (bar v) a' - expo v a) * log (ResidueFieldSize v))
    (fun v _ => mul_nonneg (sub_nonneg.2 (mod_cast H v)) (by positivity)) ((hS (bar x.1)).2 ⟨x, Finset.mem_union_right _ hx, below_bar _⟩)
  simp only [sub_mul, Finset.sum_sub_distrib, bar_bar, z _ (below_bar _).symm, placeNorm_conj, Nat.cast_zero] at h
  rw [swap (expo · a'), ← monomialDegree_eq_sum fun x hx => (hS _).2 ⟨x, Finset.mem_union_right _ hx, rfl⟩,
    ← monomialDegree_eq_sum fun x hx => (hS _).2 ⟨x, Finset.mem_union_left _ hx, rfl⟩] at h
  have h1 : (1 : ℝ) ≤ expo x.1 a' := mod_cast pos
  have h2 : log 2 ≤ log (ResidueFieldSize x.1) := log_le_log two_pos (mod_cast two_le_placeNorm₃ _)
  nlinarith [log_two_gt_d9]

end AutomorphicGLn.Family.Free
