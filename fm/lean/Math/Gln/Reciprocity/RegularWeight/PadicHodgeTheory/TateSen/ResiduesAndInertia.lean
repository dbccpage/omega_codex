import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.RamifiedTowerTraces
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.BreuilKisinModules.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TateTheorem
section

open PadicHodge Polynomial IntermediateField
namespace PhiModuleTheory.T.TameResidues
variable {p : ℕ} [hp : Fact p.Prime]
theorem norm_add_lt_of_lt₂ {x y : Qp p} {c : ℝ} (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x + y‖ < c :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)
theorem norm_add_le_of_le_of_le₅ {x y : Qp p} {c : ℝ} (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) : ‖x + y‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
theorem norm_sub_lt_of_lt₂ {x y : Qp p} {c : ℝ} (a : ‖x‖ < c) (b : ‖y‖ < c) : ‖x - y‖ < c := by
  rw [sub_eq_add_neg]; exact norm_add_lt_of_lt₂ a (by rwa [norm_neg])
theorem norm_pow_sub_one_le_norm_sub_one₈ {x : Qp p} (a : ‖x‖ ≤ 1) (i : ℕ) : ‖x ^ i - 1‖ ≤ ‖x - 1‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show x ^ (i + 1) - 1 = x * (x ^ i - 1) + (x - 1) by ring]
    refine norm_add_le_of_le_of_le₅ ?_ le_rfl
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) a).trans ih
theorem norm_natCast_eq_one_of_coprime₃ {n : ℕ} (h : n.Coprime p) : ‖(n : Qp p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p))]
  exact (PadicAlgCl.norm_extends p _).trans (Padic.norm_natCast_eq_one_iff.2 h.symm)
theorem n0 {n : ℕ} (h : n.Coprime p) : n ≠ 0 := by rintro rfl; exact hp.out.ne_one (by simpa using h)
theorem norm_eq_one_of_pow_eq_one_padic {x : Qp p} {n : ℕ} (h0 : n ≠ 0) (h : x ^ n = 1) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 (by rw [← norm_pow, h, norm_one])
theorem eq_one_of_pow_eq_one_of_norm_sub_lt_one {x : Qp p} {n : ℕ} (hn : n.Coprime p) (h : x ^ n = 1) (c : ‖x - 1‖ < 1) : x = 1 := by
  by_contra e
  have s : ∑ i ∈ Finset.range n, x ^ i = 0 := by
    have := mul_geom_sum x n
    rw [h, sub_self] at this; exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 e)
  have t : ∑ i ∈ Finset.range n, (x ^ i - 1) = -(n : Qp p) := by simp [Finset.sum_sub_distrib, s]
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Finset.range n) (f := fun i => x ^ i - 1)
    (norm_nonneg (x - 1)) fun i _ => norm_pow_sub_one_le_norm_sub_one₈ (norm_eq_one_of_pow_eq_one_padic (n0 hn) h).le i
  rw [t, norm_neg, norm_natCast_eq_one_of_coprime₃ hn] at this; linarith
def Tm (x : Qp p) : Prop := ∃ n : ℕ, n.Coprime p ∧ x ^ n = 1
theorem Tm.n {x : Qp p} (h : Tm x) : ‖x‖ = 1 := let ⟨_, a, b⟩ := h; norm_eq_one_of_pow_eq_one_padic (n0 a) b
theorem Tm.g {x : Qp p} (h : Tm x) (g : Γ p) : Tm (g x) := let ⟨n, a, b⟩ := h; ⟨n, a, by rw [← map_pow, b, map_one]⟩
theorem sep {x y : Qp p} (hx : Tm x) (hy : Tm y) (c : ‖x - y‖ < 1) : x = y := by
  have y0 : y ≠ 0 := by rintro rfl; simpa using hy.n
  have yn := hy.n
  obtain ⟨n, a, b⟩ := hx
  obtain ⟨m, a', b'⟩ := hy
  refine (div_eq_one_iff_eq y0).1 (eq_one_of_pow_eq_one_of_norm_sub_lt_one (n := n * m) (Nat.Coprime.mul_left a a') ?_ ?_)
  · rw [div_pow, pow_mul, b, mul_comm, pow_mul, b']; simp
  · rwa [div_sub_one y0, norm_div, yn, div_one]
theorem nsub' {x y : Qp p} {c : ℝ} (a : ‖x‖ ≤ c) (b : ‖y‖ ≤ c) : ‖x - y‖ ≤ c := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le_of_le₅ a (by rwa [norm_neg])
theorem prime_inv_lt_one₂ : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
theorem norm_add_pow_sub_le {a d : Qp p} (ha : ‖a‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    ‖(a + d) ^ p - a ^ p - d ^ p‖ ≤ (p : ℝ)⁻¹ * ‖d‖ := by
  rw [add_pow_prime_eq hp.out, show ∀ x y z : Qp p, x + y + z - x - y = z from fun x y z => by ring,
    norm_mul, norm_mul, norm_mul, PeriodModulesAndTowers.SenRamifiedTowerTraces.norm_p]
  have : ‖∑ k ∈ Finset.Ioo 0 p, a ^ (k - 1) * d ^ (p - k - 1) * ((p.choose k / p : ℕ) : Qp p)‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun k _ => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (by positivity)
      (pow_le_one₀ (norm_nonneg _) hd)) (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)
  refine (mul_le_of_le_one_right (by positivity) this).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ha) (norm_nonneg _)
theorem norm_sub_lt_one_of_pow_sub_pow {a b : Qp p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (i : ℕ) (h : ‖a ^ p ^ i - b ^ p ^ i‖ < 1) :
    ‖a - b‖ < 1 := by
  induction i generalizing a b with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', pow_mul, pow_mul] at h
    have h1 := ih (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb) h
    have h2 := norm_add_pow_sub_le hb (nsub' ha hb)
    rw [add_sub_cancel] at h2
    have h3 := norm_sub_lt_of_lt₂ h1 (h2.trans_lt ((mul_le_of_le_one_right (by positivity) (nsub' ha hb)).trans_lt prime_inv_lt_one₂))
    rw [sub_sub_cancel, norm_pow] at h3
    exact lt_of_pow_lt_pow_left₀ p zero_le_one (by rwa [one_pow])
theorem frob {x : Qp p} (h : ‖x‖ ≤ 1) : ∃ k : ℕ, ‖x ^ p ^ (k + 1) - x‖ < 1 := by
  have hi : IsIntegral ℚ_[p] x := Algebra.IsIntegral.isIntegral x
  have := adjoin.finiteDimensional hi
  have := FiniteDimensional.proper ℚ_[p] ℚ_[p]⟮x⟯
  let u : ℕ → ℚ_[p]⟮x⟯ := fun i => ⟨x ^ p ^ i, pow_mem (mem_adjoin_simple_self _ _) _⟩
  obtain ⟨a, -, φ, h1, h2⟩ := (isCompact_closedBall (0 : ℚ_[p]⟮x⟯) 1).tendsto_subseq (x := u) fun i => by
    rw [mem_closedBall_zero_iff]
    change ‖x ^ p ^ i‖ ≤ 1
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 h2.cauchySeq 1 one_pos
  have h3 := hN (N + 1) N.le_succ
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (h1 N.lt_succ_self)
  rw [dist_eq_norm] at h3
  change ‖x ^ p ^ φ (N + 1) - x ^ p ^ φ N‖ < 1 at h3
  rw [hk, add_assoc, add_comm, pow_add, pow_mul] at h3
  exact ⟨k, norm_sub_lt_one_of_pow_sub_pow (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h) h _ h3⟩
theorem near {x : Qp p} (h : ‖x‖ = 1) : ∃ n : ℕ, n.Coprime p ∧ ‖x ^ n - 1‖ < 1 := by
  obtain ⟨k, hk⟩ := frob h.le
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero (pow_pos hp.out.pos (k + 1)).ne'
  refine ⟨n, ?_, ?_⟩
  · have : n.Coprime (p ^ (k + 1)) := by rw [hn]; simp
    exact (Nat.coprime_pow_right_iff k.succ_pos _ _).1 this
  · rwa [hn, pow_succ, ← sub_one_mul, norm_mul, h, mul_one] at hk
theorem prim {n : ℕ} (h : n ≠ 0) : ∃ ζ : Qp p, IsPrimitiveRoot ζ n := by
  have : NeZero n := ⟨h⟩
  have : NeZero (n : Qp p) := ⟨by exact_mod_cast h⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _
theorem close {x : Qp p} {n : ℕ} {r : ℝ} (h0 : n ≠ 0) (hr : 0 ≤ r) (h : ‖x ^ n - 1‖ < r ^ n) :
    ∃ w : Qp p, w ^ n = 1 ∧ ‖x - w‖ < r := by
  obtain ⟨ζ, hζ⟩ := prim (p := p) h0
  by_contra hc
  push Not at hc
  have e := hζ.pow_sub_pow_eq_prod_sub_mul x 1 (Nat.pos_of_ne_zero h0)
  rw [one_pow] at e
  rw [e, norm_prod, show r ^ n = ∏ _w ∈ nthRootsFinset n (1 : Qp p), r by
    rw [Finset.prod_const, hζ.card_nthRootsFinset]] at h
  refine h.not_ge (Finset.prod_le_prod₀ (fun _ _ => hr) fun w hw => ?_)
  rw [mul_one]; exact hc w ((mem_nthRootsFinset (Nat.pos_of_ne_zero h0) 1).1 hw)
theorem teich {x : Qp p} (h : ‖x‖ = 1) : ∃ w, Tm w ∧ ‖x - w‖ < 1 := by
  obtain ⟨n, a, b⟩ := near h
  obtain ⟨w, c, d⟩ := close (r := 1) (n0 a) zero_le_one (b.trans_eq (one_pow n).symm)
  exact ⟨w, ⟨n, a, c⟩, d⟩
theorem deg_of' {g : Γ p} (h : ∀ w, Tm w → g w = w) : Deg g 0 0 := fun x hx => by
  simp only [pow_zero, pow_one]
  rcases hx.lt_or_eq with a | a
  · exact norm_sub_lt_of_lt₂ (by rwa [norm_gal]) a
  · obtain ⟨w, b, c⟩ := teich a
    rw [show g x - x = g (x - w) - (x - w) by rw [map_sub, h w b]; ring]
    exact norm_sub_lt_of_lt₂ (by rwa [norm_gal]) c
theorem lag (s : Finset (Qp p)) (hs : ∀ r ∈ s, Tm r) (f : (Qp p)[X]) (hd : f.degree < s.card)
    (h : ∀ r ∈ s, ‖f.eval r‖ < 1) (i : ℕ) : ‖f.coeff i‖ < 1 := by
  classical
  induction s using Finset.induction_on generalizing f i with
  | empty => 
    have : f = 0 := by simpa using hd
    simp [this]
  | insert r s hr ih =>
    have e : (X - C r) * (f /ₘ (X - C r)) + C (f.eval r) = f := by
      rw [← modByMonic_X_sub_C_eq_C_eval, add_comm]; exact modByMonic_add_div _ _
    have r1 := hs r (Finset.mem_insert_self _ _)
    have fr := h r (Finset.mem_insert_self _ _)
    have k := ih (fun a b => hs a (Finset.mem_insert_of_mem b)) (f /ₘ (X - C r)) (by
      by_cases z : f /ₘ (X - C r) = 0
      · rw [z]; exact WithBot.bot_lt_coe _
      have f0 : f ≠ 0 := by rintro rfl; simp at z
      have := natDegree_divByMonic f (monic_X_sub_C r)
      have d1 : 1 ≤ f.natDegree := by
        by_contra hc
        exact z ((divByMonic_eq_zero_iff (monic_X_sub_C r)).2 (by
          rw [degree_X_sub_C, degree_eq_natDegree f0]; exact_mod_cast not_le.1 hc))
      rw [degree_eq_natDegree f0, Finset.card_insert_of_notMem hr] at hd
      rw [degree_eq_natDegree z, this, natDegree_X_sub_C]
      norm_cast at hd ⊢; omega) fun a b => by
        have a1 := hs a (Finset.mem_insert_of_mem b)
        have c : 1 ≤ ‖a - r‖ := not_lt.1 fun c => hr (sep a1 r1 c ▸ b)
        have := congrArg (eval a) e
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C] at this
        have t := norm_sub_lt_of_lt₂ (h a (Finset.mem_insert_of_mem b)) fr
        rw [← this, add_sub_cancel_right, norm_mul] at t
        exact (le_mul_of_one_le_left (norm_nonneg _) c).trans_lt t
    rw [← e, sub_mul, coeff_add, coeff_sub, coeff_C_mul]
    refine norm_add_lt_of_lt₂ (norm_sub_lt_of_lt₂ ?_ (by rw [norm_mul, r1.n, one_mul]; exact k i)) ?_
    · cases i with
      | zero => simp
      | succ i => rw [coeff_X_mul]; exact k i
    · rw [coeff_C]; split_ifs <;> simp [fr]
theorem disc1 {w x : Qp p} (hw : Tm w) (hx : x ∈ ℚ_[p]⟮w⟯) (h : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : Qp p)‖ := by
  classical
  have hi : IsIntegral ℚ_[p] w := Algebra.IsIntegral.isIntegral w
  obtain ⟨f, rfl⟩ : ∃ f : ℚ_[p][X], aeval w f = x := by
    have : x ∈ ℚ_[p]⟮w⟯.toSubalgebra := hx
    rwa [adjoin_simple_toSubalgebra_of_isAlgebraic hi.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at this
  rw [← aeval_modByMonic_eq_self_of_root (minpoly.aeval ℚ_[p] w)] at h ⊢
  have hd := degree_modByMonic_lt f (minpoly.monic hi)
  generalize f %ₘ minpoly ℚ_[p] w = f at h hd
  have cj : ∀ r ∈ ((minpoly ℚ_[p] w).aroots (Qp p)).toFinset, ∃ g : Γ p, g w = r := fun r hr =>
    minpoly.exists_algEquiv_of_root' hi.isAlgebraic (mem_aroots.1 (Multiset.mem_toFinset.1 hr)).2
  have k := lag _ (fun r hr => let ⟨g, e⟩ := cj r hr; e ▸ hw.g g) (f.map (algebraMap _ (Qp p))) (by
    rw [degree_map, Multiset.toFinset_card_of_nodup (nodup_roots ((minpoly.irreducible hi).separable.map)),
      IsAlgClosed.card_aroots_eq_natDegree, ← degree_eq_natDegree (minpoly.ne_zero hi)]; exact hd) fun r hr => by
      obtain ⟨g, rfl⟩ := cj r hr
      rwa [eval_map_algebraMap, aeval_algHom_apply, norm_gal]
  rw [aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have := k i
  rw [coeff_map] at this
  rw [Algebra.smul_def, norm_mul, norm_pow, hw.n, one_pow, mul_one, ← map_natCast (algebraMap ℚ_[p] (Qp p))]
  replace this := (PadicAlgCl.norm_extends p _).symm.trans_lt this
  refine ((PadicAlgCl.norm_extends p _).trans_le ?_).trans (PadicAlgCl.norm_extends p _).ge
  rw [Padic.norm_p, ← zpow_neg_one, Padic.norm_le_pow_iff_norm_lt_pow_add_one]; simpa using this
theorem disc {x : Qp p} (hx : ∀ g : Γ p, Deg g 0 0 → g x = x) (h : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : Qp p)‖ := by
  choose w hw using fun n : {n : ℕ // n.Coprime p} => prim (p := p) (n0 n.2)
  have m : ∀ n (y : Qp p), y ^ n.1 = 1 → y ∈ ℚ_[p]⟮w n⟯ := fun n y hy => by
    have : NeZero n.1 := ⟨n0 n.2⟩
    obtain ⟨i, -, rfl⟩ := (hw n).eq_pow_of_pow_eq_one hy
    exact pow_mem (mem_adjoin_simple_self _ _) _
  have : Nonempty {n : ℕ // n.Coprime p} := ⟨⟨1, by simp⟩⟩
  have d : Directed (· ≤ ·) fun n => ℚ_[p]⟮w n⟯ := fun a b => ⟨⟨a * b, Nat.Coprime.mul_left a.2 b.2⟩,
    adjoin_simple_le_iff.2 (m _ _ (by rw [pow_mul, (hw a).pow_eq_one, one_pow])),
    adjoin_simple_le_iff.2 (m _ _ (by rw [pow_mul', (hw b).pow_eq_one, one_pow]))⟩
  have e : x ∈ ⨆ n, ℚ_[p]⟮w n⟯ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ n, ℚ_[p]⟮w n⟯)]
    exact fun g => hx g (deg_of' fun y ⟨n, a, b⟩ => g.2 ⟨y, le_iSup (fun n => ℚ_[p]⟮w n⟯) ⟨n, a⟩ (m ⟨n, a⟩ y b)⟩)
  rw [← SetLike.mem_coe, coe_iSup_of_directed d] at e
  obtain ⟨n, e⟩ := Set.mem_iUnion.1 e
  exact disc1 ⟨n, n.2, (hw n).pow_eq_one⟩ e h
end PhiModuleTheory.T.TameResidues
end
section

open PadicHodge Finset PeriodModulesAndTowers.SenRamifiedTowerTraces PhiModuleTheory.T.TameResidues
namespace PhiModuleTheory.T.PthPowerApproximationInTower
variable {p : ℕ} [hp : Fact p.Prime]

theorem move {σ : Γ p} {L : ℕ → IntermediateField ℚ_[p] (Qp p)} (T : Tow σ L) :
    ∃ θ : ℝ, (p : ℝ)⁻¹ ≤ θ ∧ θ < 1 ∧ ∀ n, ∀ z ∈ L (n + 1), ∀ i, ‖((σ ^ p ^ n) ^ i) z - z‖ ≤ θ * ‖z‖ := by
  have hp : p.Prime := Fact.out
  have := T.fin
  obtain ⟨θ, h1, h2, h3⟩ := gap (L 1)
  have h0 : 0 ≤ θ := le_trans (by positivity) h1
  have h4 : ∀ n, ∀ z ∈ L (n + 1), ‖z‖ < 1 → ‖z‖ ^ p ^ n ≤ θ := fun n => by
    induction n with
    | zero => simpa using h3
    | succ n ih =>
      intro z hz h
      have := ih _ (T.prod_mem _ z hz)
      simp only [norm_prod, norm_gal, prod_const, card_range] at this
      rw [pow_succ', pow_mul]
      exact this (pow_lt_one₀ (norm_nonneg _) h hp.ne_zero)
  have h5 : ∀ n, ∀ z ∈ L (n + 1), ‖(σ ^ p ^ n) z - z‖ ≤ θ * ‖z‖ := fun n z hz => by
    obtain ⟨t, t0, ht⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ^ p ^ n = θ :=
      ⟨_, Real.rpow_nonneg h0 _, Real.rpow_inv_natCast_pow h0 (pow_pos hp.pos n).ne'⟩
    let δ : Module.End ℚ_[p] (Qp p) := σ.toLinearMap - 1
    have hδ : ∀ w, δ w = σ w - w := fun w => rfl
    have e : ∀ k w, ((δ + 1) ^ k) w = (σ ^ k) w := fun k w => by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, ih]; simp [δ]
    have a := binom δ (fun w => (sub_le _ _).trans (by simp [norm_gal])) n z
    have b := (pow_le (δ := δ) t0 (· ∈ L (n + 1)) (fun w hw => ⟨sub_mem (T.stab _ _ hw) hw, by
      rcases eq_or_ne w 0 with rfl | w0
      · simp
      have := h4 n _ (sub_mem (div_mem (T.stab _ _ hw) hw) (one_mem _)) (wild T.deg w0 (T.per _ _ hw))
      rw [← ht] at this
      have := le_of_pow_le_pow_left₀ (pow_pos hp.pos n).ne' t0 this
      rwa [div_sub_one w0, norm_div, div_le_iff₀ (norm_pos_iff.2 w0)] at this⟩) (p ^ n) z hz).2
    rw [e] at a
    rw [ht] at b
    rw [← sub_add_cancel ((σ ^ p ^ n) z - z) ((δ ^ p ^ n) z)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (a.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))) b)
  have h6 : ∀ n, ∀ z ∈ L (n + 1), ∀ i, ‖((σ ^ p ^ n) ^ i) z - z‖ ≤ θ * ‖z‖ := fun n z hz i => by
    induction i with
    | zero => simp; positivity
    | succ i ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ← sub_add_sub_cancel _ ((σ ^ p ^ n) z), ← map_sub]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rwa [norm_gal]) (h5 n z hz))
  exact ⟨θ, h1, h2, h6⟩

theorem prod_near {θ : ℝ} (h0 : 0 ≤ θ) (z : Qp p) (a : ℕ → Qp p) (h1 : ∀ i, ‖a i‖ = ‖z‖)
    (h2 : ∀ i, ‖a i - z‖ ≤ θ * ‖z‖) (k : ℕ) : ‖∏ i ∈ range k, a i - z ^ k‖ ≤ θ * ‖z‖ ^ k := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    rw [prod_range_succ, show (∏ i ∈ range k, a i) * a k - z ^ (k + 1) =
      (∏ i ∈ range k, a i - z ^ k) * a k + z ^ k * (a k - z) by ring]
    refine norm_add_le_of_le_of_le₅ ?_ ?_ <;> rw [norm_mul]
    · rw [h1, pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ih (norm_nonneg _)
    · rw [norm_pow, pow_succ, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h2 k) (by positivity)

theorem exists_max_norm_lt_one_of_finiteDimensional {E : Type} [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [IsUltrametricDist E]
    (M : Submodule ℚ_[p] E) (hM : FiniteDimensional ℚ_[p] M) :
    ∃ a ∈ M, ‖a‖ < 1 ∧ ∀ z ∈ M, ‖z‖ < 1 → ‖z‖ ≤ ‖a‖ := by
  have := FiniteDimensional.proper ℚ_[p] M
  have hc : IsCompact (Metric.ball (0 : M) 1) :=
    Metric.isCompact_of_isClosed_isBounded (IsUltrametricDist.isClosed_ball _ _) Metric.isBounded_ball
  obtain ⟨a, ha, hm⟩ := hc.exists_isMaxOn ⟨0, by simp⟩ continuous_norm.continuousOn
  exact ⟨a, a.2, by simpa using ha, fun z hz h =>
    hm (show (⟨z, hz⟩ : M) ∈ Metric.ball (0 : M) 1 by simpa using h)⟩

theorem unif (M : IntermediateField ℚ_[p] (Qp p)) [hM : FiniteDimensional ℚ_[p] M] :
    ∃ π ∈ M, 0 < ‖π‖ ∧ ‖π‖ < 1 ∧ (∀ z ∈ M, ‖z‖ < 1 → ‖z‖ ≤ ‖π‖) ∧
      ∀ z ∈ M, z ≠ 0 → ∃ k : ℤ, ‖z‖ = ‖π‖ ^ k := by
  obtain ⟨a, aM, h1, h2⟩ : ∃ a ∈ M, ‖a‖ < 1 ∧ ∀ z ∈ M, ‖z‖ < 1 → ‖z‖ ≤ ‖a‖ :=
    exists_max_norm_lt_one_of_finiteDimensional (p := p) (Subalgebra.toSubmodule M.toSubalgebra) hM
  have h3 : 0 < ‖a‖ := lt_of_lt_of_le (by rw [norm_p]; have := hp.out.pos; positivity)
    (h2 p (natCast_mem _ _) (by rw [norm_p]; exact prime_inv_lt_one₂))
  refine ⟨a, aM, h3, h1, h2, fun z hz h0 => ?_⟩
  obtain ⟨n, h4, h5⟩ := exists_mem_Ioc_zpow (norm_pos_iff.2 h0) ((one_lt_inv₀ h3).2 h1)
  rw [inv_zpow'] at h4 h5
  refine ⟨_, h5.antisymm (not_lt.1 fun h6 => ?_)⟩
  have h7 := h2 (z / a ^ (-(n + 1))) (div_mem hz (zpow_mem aM _)) (by
    rwa [norm_div, norm_zpow, div_lt_one (by positivity)])
  rw [norm_div, norm_zpow, div_le_iff₀ (by positivity), ← zpow_one_add₀ h3.ne'] at h7
  rw [show -n = 1 + -(n + 1) by ring] at h4
  exact h4.not_ge h7

theorem neq {a b : Qp p} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  rw [show a = b + (a - b) by ring, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem resid (M : IntermediateField ℚ_[p] (Qp p)) {u : Qp p} (hu : u ∈ M) (h : ‖u‖ = 1) :
    ∃ w ∈ M, ‖w‖ = 1 ∧ ‖u - w ^ p‖ < 1 := by
  obtain ⟨k, hk⟩ := frob h.le
  exact ⟨u ^ p ^ k, pow_mem hu _, by rw [norm_pow, h, one_pow], by rwa [← pow_mul, ← pow_succ, norm_sub_rev]⟩

theorem step {K M : IntermediateField ℚ_[p] (Qp p)} [FiniteDimensional ℚ_[p] M] (hKM : K ≤ M) {θ : ℝ}
    (t0 : (p : ℝ)⁻¹ ≤ θ) (t1 : θ < 1) (τ : Γ p) (hτ : ∀ z ∈ K, τ z = z) (hmv : ∃ z ∈ M, τ z ≠ z)
    (N : Qp p → Qp p) (hN : ∀ z ∈ M, N z ∈ K ∧ ‖N z - z ^ p‖ ≤ θ * ‖z‖ ^ p) :
    ∀ y ∈ K, ‖y‖ ≤ 1 → ∃ x ∈ M, ‖x‖ ≤ 1 ∧ ‖y - x ^ p‖ ≤ θ := by
  obtain ⟨π, πM, r0, r1, hr, hv⟩ := unif M
  have tp : 0 ≤ θ := le_trans (by positivity) t0
  have rel : ∀ a ∈ M, ∀ b ∈ M, ‖a‖ < ‖b‖ → ‖a‖ ≤ ‖π‖ * ‖b‖ := fun a ha b hb h => by
    have b0 : 0 < ‖b‖ := (norm_nonneg _).trans_lt h
    have := hr (a / b) (div_mem ha hb) (by rwa [norm_div, div_lt_one b0])
    rwa [norm_div, div_le_iff₀ b0] at this
  have lim : ∀ (a c : ℝ), (∀ m : ℕ, a ≤ ‖π‖ ^ m * c) → a ≤ 0 := fun a c h =>
    ge_of_tendsto' (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0.le r1).mul_const c) h
  have val : ∀ y ∈ K, y ≠ 0 → ∃ x ∈ M, ‖y‖ = ‖x‖ ^ p := fun y hy y0 => by
    obtain ⟨k, hk⟩ := hv y (hKM hy) y0
    by_cases hd : (p : ℤ) ∣ k
    · obtain ⟨j, rfl⟩ := hd
      exact ⟨π ^ j, zpow_mem πM _, by rw [hk, norm_zpow, mul_comm, zpow_mul, zpow_natCast]⟩
    exfalso
    obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.1 hp.out).irreducible.coprime_iff_not_dvd).2 hd
    have n1 : ‖N π‖ = ‖π‖ ^ p := by
      rw [← norm_pow]
      exact neq ((hN π πM).2.trans_lt (by rw [norm_pow]; exact mul_lt_of_lt_one_left (by positivity) t1))
    obtain ⟨c, cK, hc⟩ : ∃ c ∈ K, ‖c‖ = ‖π‖ := ⟨N π ^ a * y ^ b, mul_mem (zpow_mem (hN π πM).1 _) (zpow_mem hy _), by
      rw [norm_mul, norm_zpow, norm_zpow, n1, hk, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ r0.ne',
        mul_comm _ a, mul_comm _ b, hab, zpow_one]⟩
    have c0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ r0)
    have ap : ∀ z ∈ M, ∃ d ∈ K, ‖z - d‖ ≤ ‖π‖ * ‖z‖ := fun z hz => by
      rcases eq_or_ne z 0 with rfl | z0
      · exact ⟨0, zero_mem _, by simp⟩
      obtain ⟨j, hj⟩ := hv z hz z0
      have cj : c ^ j ≠ 0 := zpow_ne_zero _ c0
      obtain ⟨w, wM, w1, hw⟩ := resid M (div_mem hz (zpow_mem (hKM cK) j)) (by
        rw [norm_div, norm_zpow, hc, hj, div_self (by positivity)])
      have e := (hN w wM).2
      rw [w1, one_pow, mul_one] at e
      have dK := mul_mem (zpow_mem cK j) (hN w wM).1
      refine ⟨_, dK, rel _ (sub_mem hz (hKM dK)) _ hz ?_⟩
      rw [show z - c ^ j * N w = c ^ j * ((z / c ^ j - w ^ p) - (N w - w ^ p)) by field_simp; ring,
        norm_mul, norm_zpow, hc, ← hj]
      exact mul_lt_of_lt_one_right (norm_pos_iff.2 z0) (norm_sub_lt_of_lt₂ hw (e.trans_lt t1))
    have it : ∀ m : ℕ, ∀ z ∈ M, ‖τ z - z‖ ≤ ‖π‖ ^ m * ‖z‖ := fun m => by
      induction m with
      | zero => intro z _; rw [pow_zero, one_mul]; exact nsub' (norm_gal _ _).le le_rfl
      | succ m ih =>
        intro z hz
        obtain ⟨d, dK, hd⟩ := ap z hz
        rw [show τ z - z = τ (z - d) - (z - d) by rw [map_sub, hτ d dK]; ring, pow_succ, mul_assoc]
        exact (ih _ (sub_mem hz (hKM dK))).trans (mul_le_mul_of_nonneg_left hd (by positivity))
    obtain ⟨z, hz, h⟩ := hmv
    exact h (sub_eq_zero.1 (norm_le_zero_iff.1 (lim _ _ fun m => it m z hz)))
  have ap : ∀ y ∈ K, ∃ x ∈ M, ‖x‖ ^ p ≤ ‖y‖ ∧ ‖y - N x‖ ≤ ‖π‖ * ‖y‖ := fun y hy => by
    rcases eq_or_ne y 0 with rfl | y0
    · refine ⟨0, zero_mem _, by simp [hp.out.ne_zero], ?_⟩
      simpa [hp.out.ne_zero] using (hN 0 (zero_mem _)).2
    obtain ⟨x, xM, hx⟩ := val y hy y0
    have yp := norm_pos_iff.2 y0
    have x0 : x ^ p ≠ 0 := norm_pos_iff.1 (by rwa [norm_pow, ← hx])
    obtain ⟨w, wM, w1, hw⟩ := resid M (div_mem (hKM hy) (pow_mem xM p)) (by
      rw [norm_div, norm_pow, ← hx, div_self yp.ne'])
    have e := hN _ (mul_mem xM wM)
    have n1 : ‖x * w‖ ^ p = ‖y‖ := by rw [norm_mul, w1, mul_one, hx]
    refine ⟨_, mul_mem xM wM, n1.le, rel _ (hKM (sub_mem hy e.1)) _ (hKM hy) ?_⟩
    rw [show y - N (x * w) = x ^ p * (y / x ^ p - w ^ p) - (N (x * w) - (x * w) ^ p) by field_simp; ring]
    refine norm_sub_lt_of_lt₂ ?_ (e.2.trans_lt ?_)
    · rw [norm_mul, norm_pow, ← hx]; exact mul_lt_of_lt_one_right yp hw
    · rw [n1]; exact mul_lt_of_lt_one_left yp t1
  have it : ∀ m : ℕ, ∀ y ∈ K, ‖y‖ ≤ 1 → ∃ x ∈ M, ‖x‖ ≤ 1 ∧ ‖y - x ^ p‖ ≤ max θ (‖π‖ ^ m * ‖y‖) := fun m => by
    induction m with
    | zero => intro y _ _; exact ⟨0, zero_mem _, by simp, by simp [hp.out.ne_zero]⟩
    | succ m ih =>
      intro y hy y1
      obtain ⟨a, aM, a1, a2⟩ := ap y hy
      have a3 : ‖a‖ ≤ 1 := le_of_pow_le_pow_left₀ hp.out.ne_zero zero_le_one (by rw [one_pow]; exact a1.trans y1)
      obtain ⟨b, bM, b1, b2⟩ := ih _ (sub_mem hy (hN a aM).1) (a2.trans (mul_le_one₀ r1.le (norm_nonneg _) y1))
      refine ⟨a + b, add_mem aM bM, norm_add_le_of_le_of_le₅ a3 b1, ?_⟩
      rw [show y - (a + b) ^ p = (y - N a - b ^ p) + ((N a - a ^ p) - ((a + b) ^ p - a ^ p - b ^ p)) by ring]
      refine norm_add_le_of_le_of_le₅ (b2.trans (max_le_max le_rfl ?_)) (le_max_of_le_left (nsub' ?_ ?_))
      · rw [pow_succ, mul_assoc]; exact mul_le_mul_of_nonneg_left a2 (by positivity)
      · exact (hN a aM).2.trans (mul_le_of_le_one_right tp (a1.trans y1))
      · exact (norm_add_pow_sub_le a3 b1).trans ((mul_le_of_le_one_right (by positivity) b1).trans t0)
  intro y hy y1
  have tp' : 0 < θ := lt_of_lt_of_le (by have := hp.out.pos; positivity) t0
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one tp' r1
  obtain ⟨x, xM, x1, x2⟩ := it m y hy y1
  exact ⟨x, xM, x1, x2.trans (max_le le_rfl ((mul_le_of_le_one_right (by positivity) y1).trans hm.le))⟩

theorem onto {σ : Γ p} {L : ℕ → IntermediateField ℚ_[p] (Qp p)} (T : Tow σ L) (mono : ∀ n, L n ≤ L (n + 1))
    (fin : ∀ n, FiniteDimensional ℚ_[p] (L n)) (mv : ∀ n, ∃ z ∈ L (n + 1), (σ ^ p ^ n) z ≠ z) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ n, ∀ y ∈ L n, ‖y‖ ≤ 1 → ∃ x ∈ L (n + 1), ‖x‖ ≤ 1 ∧ ‖y - x ^ p‖ ≤ θ := by
  obtain ⟨θ, t0, t1, h⟩ := move T
  refine ⟨θ, t1, fun n => ?_⟩
  have := fin (n + 1)
  exact step (mono n) t0 t1 _ (T.per n) (mv n) (fun z => ∏ i ∈ range p, ((σ ^ p ^ n) ^ i) z) fun z hz =>
    ⟨T.prod_mem n z hz, prod_near (le_trans (by positivity) t0) z _ (fun _ => norm_gal _ _) (h n z hz) p⟩
end PhiModuleTheory.T.PthPowerApproximationInTower
end
section

open PadicHodge Finset PeriodModulesAndTowers.SenRamifiedTowerTraces PhiModuleTheory.T.TameResidues PhiModuleTheory.T.PthPowerApproximationInTower
namespace PhiModuleTheory.T.CyclotomicFixedFieldTower
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_transversal_sum_invariant {G : Type} [Group G] (A U : Subgroup G) [U.FiniteIndex] :
    ∃ S : Finset G, (∀ s ∈ S, s ∈ A) ∧ (∀ h ∈ A, ∃! s, s ∈ S ∧ s⁻¹ * h ∈ U) ∧
      ∀ (β : Type) [AddCommMonoid β] (f : G → β), (∀ s ∈ A, ∀ u ∈ A, u ∈ U → f (s * u) = f s) →
        ∀ h ∈ A, ∑ s ∈ S, f (h * s) = ∑ s ∈ S, f s := by
  have := Fintype.ofFinite (A ⧸ U.subgroupOf A)
  let e : (A ⧸ U.subgroupOf A) ↪ G := ⟨fun q => (q.out : A), fun a b h =>
    Quotient.out_injective (Subtype.ext h)⟩
  have k : ∀ (q : A ⧸ U.subgroupOf A) (h : A), (e q)⁻¹ * h ∈ U ↔ q = h := fun q h => by
    conv_rhs => rw [← q.out_eq', QuotientGroup.eq]
    rfl
  refine ⟨univ.map e, fun s hs => ?_, fun h hh => ⟨e (⟨h, hh⟩ : A), ⟨mem_map_of_mem _ (mem_univ _),
    (k _ ⟨h, hh⟩).2 rfl⟩, ?_⟩, fun β _ f hf h hh => ?_⟩
  · obtain ⟨q, -, rfl⟩ := mem_map.1 hs
    exact q.out.2
  · rintro s ⟨hs, h2⟩
    obtain ⟨q, -, rfl⟩ := mem_map.1 hs
    rw [(k q ⟨h, hh⟩).1 h2]
  · rw [sum_map, sum_map, ← Equiv.sum_comp (MulAction.toPerm (⟨h, hh⟩ : A)) fun q => f (e q)]
    refine sum_congr rfl fun q _ => ?_
    have m : ∀ q, e q ∈ A := fun q => q.out.2
    have := hf _ (m ((⟨h, hh⟩ : A) • q)) _ (mul_mem (inv_mem (m _)) (mul_mem hh (m q)))
      ((k _ (⟨h, hh⟩ * q.out)).2 (MulAction.Quotient.mk_smul_out _ (⟨h, hh⟩ : A) q).symm)
    rwa [mul_inv_cancel_left] at this
theorem fidx (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) : U.FiniteIndex := by
  have : Finite (Γ p ⧸ U) := U.quotient_finite_of_isOpen hU
  exact Subgroup.finiteIndex_of_finite_quotient

def inert (p : ℕ) [Fact p.Prime] : Subgroup (Γ p) where
  carrier := {g | ∀ x : Qp p, ‖x‖ ≤ 1 → ‖g x - x‖ < 1}
  one_mem' x _ := by simp
  mul_mem' {g h} a b x hx := by
    rw [show (g * h) x - x = g (h x - x) + (g x - x) by simp]
    exact norm_add_lt_of_lt₂ (by rw [norm_gal]; exact b x hx) (a x hx)
  inv_mem' {g} a x hx := by
    rw [← norm_gal g, map_sub, norm_sub_rev]
    simpa using a x hx
theorem inert_iff {g : Γ p} : g ∈ inert p ↔ Deg g 0 0 := by simp only [Deg, pow_zero, pow_one]; rfl

theorem root_near {θ : ℝ} (t1 : θ < 1) : ∃ (k : ℕ) (ζ : Qp p), IsPrimitiveRoot ζ (p ^ k) ∧
    θ ≤ ‖1 - ζ‖ ∧ ‖1 - ζ‖ < 1 ∧ 0 < ‖1 - ζ‖ := by
  have h0 : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.out.pos; positivity
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h0 (max_lt t1 one_pos : max θ 0 < 1)
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) (m + 1)
  have e := norm_pi hζ
  have hm2 : m ≤ (p ^ (m + 1)).totient := by
    rw [Nat.totient_prime_pow_succ hp.out]
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans (Nat.le_mul_of_pos_right _ (by have := hp.out.one_lt; omega))
  have h1 : ‖1 - ζ‖ < 1 := lt_of_pow_lt_pow_left₀ _ zero_le_one (by rw [e, one_pow]; exact prime_inv_lt_one₂)
  have h2 : max θ 0 < ‖1 - ζ‖ := lt_of_pow_lt_pow_left₀ m (norm_nonneg _)
    (hm.trans_le (e ▸ pow_le_pow_of_le_one (norm_nonneg _) h1.le hm2))
  exact ⟨_, ζ, hζ, (le_max_left _ _).trans h2.le, h1, (le_max_right _ _).trans_lt h2⟩

theorem ex_sigma (V : Subgroup (Γ p)) (hV : IsOpen (V : Set (Γ p))) : ∃ σ ∈ V, Deg σ 0 0 ∧ chi σ ≠ 1 := by
  by_contra! hc
  have := fidx V hV
  obtain ⟨S, h1, h2, h3⟩ := exists_transversal_sum_invariant (inert p) V
  obtain ⟨s, ⟨hs, -⟩, -⟩ := h2 1 (one_mem _)
  have hd : S.card ≠ 0 := card_ne_zero_of_mem hs
  have h0 : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.out.pos; positivity
  obtain ⟨c, c1, c2⟩ := exists_between (prime_inv_lt_one₂ (p := p))
  have c0 := h0.trans c1
  obtain ⟨k, ζ, hζ, z1, z2, z3⟩ := root_near (p := p) (θ := c ^ (S.card : ℝ)⁻¹)
    (Real.rpow_lt_one c0.le c2 (by positivity))
  have n : ‖∏ s ∈ S, s (1 - ζ)‖ = ‖1 - ζ‖ ^ S.card := by simp only [norm_prod, norm_gal, prod_const]
  have := disc (x := ∏ s ∈ S, s (1 - ζ)) (fun g hg => by
    rw [map_prod]
    exact h3 (Additive (Qp p)) (fun s => Additive.ofMul (s (1 - ζ))) (fun s _ u hu hv => by
      have : u ζ = ζ := (fix_iff hζ u).2 (by rw [hc u hv (inert_iff.1 hu), sub_self, norm_zero]; positivity)
      simp only [AlgEquiv.mul_apply, map_sub, map_one, this]) g (inert_iff.2 hg))
    (by rw [n]; exact pow_lt_one₀ (norm_nonneg _) z2 hd)
  rw [n, norm_p] at this
  have h4 := pow_le_pow_left₀ (by positivity) z1 S.card
  rw [Real.rpow_inv_natCast_pow c0.le hd] at h4
  linarith

theorem moves (V : Subgroup (Γ p)) (hV : IsOpen (V : Set (Γ p))) {g : Γ p} (hg : g ∉ V) :
    ∃ z ∈ IntermediateField.fixedField V, g z ≠ z := by
  by_contra! hc
  refine hg ?_
  have := InfiniteGalois.fixingSubgroup_fixedField (⟨V, V.isClosed_of_isOpen hV⟩ : ClosedSubgroup (Γ p))
  exact this.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 hc)

theorem tower {H : Subgroup (Γ p)} (χ : H →* ℤ_[p]ˣ) (hH : IsOpen (H : Set (Γ p)))
    (hc : Continuous fun g => (χ g : ℤ_[p])) (σ : H) (hσ : Deg σ.1 0 0)
    (h1 : ‖(χ σ : ℤ_[p]) - 1‖ < ‖(p : ℤ_[p])‖) (hne : χ σ ≠ 1) :
    ∃ (L : ℕ → IntermediateField ℚ_[p] (Qp p)) (θ : ℝ), Monotone L ∧ θ < 1 ∧
      (∀ n, ∀ y ∈ L n, ‖y‖ ≤ 1 → ∃ x ∈ L (n + 1), ‖x‖ ≤ 1 ∧ ‖y - x ^ p‖ ≤ θ) ∧
      (∀ n, ∀ y ∈ L n, ∀ g : H, χ g = 1 → g.1 y = y) ∧ (∀ g ∉ H, ∃ z ∈ L 0, g z ≠ z) ∧
      ∀ ε : ℝ, 0 < ε → ∀ z, (∀ g : H, ‖(χ g : ℤ_[p]) - 1‖ ≤ ε → g.1 z = z) → ∃ n, z ∈ L n := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  set u : ℤ_[p] := (χ σ : ℤ_[p]) with hu
  have hu1 : u ≠ 1 := fun h => hne (Units.ext h)
  have hq : ‖(p : ℤ_[p])‖ < 1 := by rw [PadicInt.norm_p]; exact inv_lt_one_of_one_lt₀ hp1
  have hq0 : 0 < ‖(p : ℤ_[p])‖ := (norm_nonneg _).trans_lt h1
  have hu0 : 0 < ‖u - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hu1)
  let r : ℕ → ℝ := fun n => ‖(p : ℤ_[p])‖ ^ n * ‖u - 1‖
  have hr : ∀ n, 0 < r n := fun n => by positivity
  let W : ℕ → Subgroup (Γ p) := fun n => CharacterBallSubgroup χ (r n) (hr n).le
  let L : ℕ → IntermediateField ℚ_[p] (Qp p) := fun n => IntermediateField.fixedField (W n)
  have hL : ∀ n z, z ∈ L n ↔ ∀ g ∈ W n, g z = z := fun n z => IntermediateField.mem_fixedField_iff _ _
  have hn : ∀ n, ‖(χ (σ ^ p ^ n) : ℤ_[p]) - 1‖ = r n := fun n => by
    rw [map_pow, Units.val_pow_eq_pow_val]; exact norm_pow_p_pow h1 n
  have T : Tow σ.1 L := by
    refine ⟨fun n z hz => (hL _ _).2 ?_, fun n z hz => ?_, fun n z hz h => (hL _ _).2 ?_,
      fin_fixed _ (open_Hs χ hH hc (hr 1)), hσ⟩
    · rintro g ⟨hg, h⟩
      have := (hL _ _).1 hz _ ((mem_Hs χ (σ⁻¹ * ⟨g, hg⟩ * σ)).2 (by
        rwa [map_mul, map_mul, map_inv, inv_mul_cancel_comm]))
      simpa using congrArg σ.1 this
    · exact (hL _ _).1 hz _ ((mem_Hs χ (σ ^ p ^ n)).2 (hn n).le)
    · rintro g ⟨hg, h2⟩
      obtain ⟨i, hi⟩ := gen (v := (χ (σ ^ p ^ n) : ℤ_[p])) (b := (χ ⟨g, hg⟩ : ℤ_[p]))
        (sub_ne_zero.1 (norm_pos_iff.1 ((hr n).trans_eq (hn n).symm)))
        (by rw [hn]; exact (mul_le_of_le_one_left hu0.le (pow_le_one₀ hq0.le hq.le)).trans h1.le)
        (by rw [hn]; exact h2)
      have h3 := (hL _ _).1 hz _ ((mem_Hs χ (((σ ^ p ^ n) ^ i)⁻¹ * ⟨g, hg⟩)).2 (by
        rw [map_mul, map_inv, show ∀ x y : ℤ_[p]ˣ, (x⁻¹ * y : ℤ_[p]ˣ) - (1 : ℤ_[p]) =
          (x⁻¹ : ℤ_[p]ˣ) * (y - x) from fun x y => by push_cast; linear_combination x.inv_mul, norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans ?_
        rw [map_pow, Units.val_pow_eq_pow_val]
        refine hi.trans ?_
        rw [hn]; simp only [r, pow_succ', mul_assoc, le_refl]))
      have h4 : ((σ.1 ^ p ^ n) ^ i) z = z := by
        clear h3 hi
        induction i with
        | zero => rfl
        | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h]
      have h5 := congrArg ((σ.1 ^ p ^ n) ^ i) h3
      rw [h4, ← AlgEquiv.mul_apply] at h5
      simpa only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow, mul_inv_cancel_left] using h5
  have lt : ∀ n, r (n + 1) < r n := fun n =>
    mul_lt_mul_of_pos_right (pow_lt_pow_right_of_lt_one₀ hq0 hq n.lt_succ_self) hu0
  have mono : ∀ n, L n ≤ L (n + 1) := fun n z hz => (hL _ _).2 fun g ⟨hg, h⟩ =>
    (hL _ _).1 hz g ⟨hg, h.trans (lt n).le⟩
  have op : ∀ n, IsOpen (W n : Set (Γ p)) := fun n => open_Hs χ hH hc (hr n)
  obtain ⟨θ, t1, ht⟩ := onto T mono (fun n => fin_fixed _ (op n)) fun n => moves _ (op (n + 1)) fun h =>
    (lt n).not_ge ((hn n).ge.trans ((mem_Hs χ (σ ^ p ^ n)).1 h))
  refine ⟨L, θ, monotone_nat_of_le_succ mono, t1, ht, fun n y hy g hg => (hL _ _).1 hy _ ((mem_Hs χ g).2 ?_),
    fun g hg => moves _ (op 0) fun h => hg h.1, fun ε e0 z hz => ?_⟩
  · rw [hg]; simpa using (hr n).le
  · obtain ⟨n, h⟩ := exists_pow_lt_of_lt_one e0 hq
    exact ⟨n, (hL _ _).2 fun g ⟨hg, h2⟩ => hz ⟨g, hg⟩ (h2.trans
      ((mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)).trans h.le))⟩
end PhiModuleTheory.T.CyclotomicFixedFieldTower
end
section

open scoped Matrix Polynomial Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def DBs (ρ : LRep p n) (δ : Γ p) (w : Fin n → ℤ) : Prop :=
  ∃ (U : Subgroup (Γ p)) (M : GL (Fin n) (BdRPlus p)), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U,
    (ρ g).val.map (fun x => G.fD p (δ⁻¹ x)) * M.val.map (σDp g) *
      diagonal (fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) = M.val
def IsTauDeRham (H : Subgroup (Γ p)) (ρ : LRep p n) (δ : Γ p) (a b : ℤ) : Prop :=
  IsRepL H ρ ∧ ∃ w : Fin n → ℤ, (∀ l, a ≤ w l ∧ w l ≤ b) ∧ DBs ρ δ w
def SenOp (ρ : LRep p n) (δ : Γ p) (Θ : Matrix (Fin n) (Fin n) (Qp p)) : Prop :=
  ∃ (U : Subgroup (Γ p)) (M : GL (Fin n) ℂ_[p]) (V : Γ p → Matrix (Fin n) (Fin n) (Qp p)),
    IsOpen (U : Set (Γ p)) ∧
    (∀ g ∈ U, (ρ g).val.map (W.cI δ) * M.val.map (σC g) = M.val * (V g).map (fun x => (x : ℂ_[p]))) ∧
    (∀ g ∈ U, ∀ h ∈ U, (V g).map h = V g) ∧
    ∀ ε : ℝ, 0 < ε → ∃ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) ∧ ∀ g ∈ U', ∀ i j,
      ‖(V g - 1 - ((epsL g : Qp p) - 1) • Θ) i j‖ ≤ ε * ‖(epsL g : Qp p) - 1‖
def IsSen (ρ : LRep p n) (δ : Γ p) (P : (Qp p)[X]) : Prop :=
  ∃ Θ, SenOp ρ δ Θ ∧ P = (-Θ).charpoly.map (δ : Qp p →+* Qp p)
def wPol (w : Fin n → ℤ) : (Qp p)[X] := ∏ l, (Polynomial.X - Polynomial.C (w l : Qp p))
def Blk {n₁ n₂ : ℕ} (H : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) (ρ₁ : LRep p n₁) (ρ₂ : LRep p n₂) : Prop :=
  ∀ g ∈ H, ∃ Y, (ρ g).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (ρ₁ g).val Y 0 (ρ₂ g).val)
def spc {A : Type} [CommRing A] [Algebra ℤ_[p] A] {E : PadicCoeffField p} (x : A →ₐ[ℤ_[p]] OE E)
    (ρ : Γ p → GL (Fin n) A) : LRep p n := toL fun g => GeneralLinearGroup.map x.toRingHom (ρ g)

variable (p)
structure DeRhamBasisLaws : Prop where
  dR : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n), DeR H ρ ↔ IsRepL H ρ ∧ ∀ δ, ∃ w, DBs ρ δ w
  hb : ∀ n (ρ : LRep p n) δ w, DBs ρ δ w → W.HasWeightEigenbasis₂ ρ δ w
  res : ∀ n (U : Subgroup (Γ p)) (ρ ρ' : LRep p n) (X : GL (Fin n) (Qp p)) (s δ : Γ p) w,
    IsOpen (U : Set (Γ p)) → (∀ g ∈ U, ρ' g = X * ρ (s⁻¹ * g * s) * X⁻¹) → (∃ H, IsRepL H ρ) →
    DBs ρ (δ * s) w → DBs ρ' δ w
  dep : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) δ w, IsRepL H ρ → ∀ s ∈ H, DBs ρ (δ * s) w ↔ DBs ρ δ w
  twist : ∀ n (U : Subgroup (Γ p)) (ρ τ : LRep p n) (c : ℤ) δ w, IsOpen (U : Set (Γ p)) →
    (∀ g ∈ U, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) → DBs ρ δ w →
    DBs τ δ fun l => w l - c
  dual : ∀ n (U : Subgroup (Γ p)) (ρ τ : LRep p n) δ w, IsOpen (U : Set (Γ p)) →
    (∀ g ∈ U, (τ g).val = (ρ g)⁻¹.valᵀ) → DBs ρ δ w → DBs τ δ fun l => -w l
  blk : ∀ n₁ n₂ (H : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) ρ₁ ρ₂ δ w, IsRepL H ρ → Blk H ρ ρ₁ ρ₂ →
    DBs ρ δ w → ∃ w₁ w₂, DBs ρ₁ δ w₁ ∧ DBs ρ₂ δ w₂ ∧
      Finset.univ.val.map w = Finset.univ.val.map w₁ + Finset.univ.val.map w₂
  sum : ∀ n₁ n₂ (U : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) (ρ₁ : LRep p n₁) (ρ₂ : LRep p n₂) δ w₁ w₂,
    IsOpen (U : Set (Γ p)) →
    (∀ g ∈ U, (ρ g).val = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (ρ₁ g).val 0 0 (ρ₂ g).val)) →
    DBs ρ₁ δ w₁ → DBs ρ₂ δ w₂ → DBs ρ δ (Fin.append w₁ w₂)
structure SenPolynomialLaws : Prop where
  ex : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) δ, IsRepL H ρ → ∃ P, IsSen ρ δ P
  uq : ∀ n (ρ : LRep p n) δ P P', IsSen ρ δ P → IsSen ρ δ P' → P = P'
  res : ∀ n (U : Subgroup (Γ p)) (ρ ρ' : LRep p n) (X : GL (Fin n) (Qp p)) (s δ : Γ p) P,
    IsOpen (U : Set (Γ p)) → (∀ g ∈ U, ρ' g = X * ρ (s⁻¹ * g * s) * X⁻¹) → (∃ H, IsRepL H ρ) →
    IsSen ρ (δ * s) P → IsSen ρ' δ P
  dep : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) δ P, IsRepL H ρ → ∀ s ∈ H, IsSen ρ (δ * s) P ↔ IsSen ρ δ P
  isSen_of_hodgeBasis : ∀ n (ρ : LRep p n) δ w, W.HasWeightEigenbasis₂ ρ δ w → IsSen ρ δ (wPol w)
  hodgeBasis_of_isSen : ∀ n (H : Subgroup (Γ p)) (ρ : LRep p n) δ w, IsRepL H ρ → Function.Injective w →
    IsSen ρ δ (wPol w) → W.HasWeightEigenbasis₂ ρ δ w
  blk : ∀ n₁ n₂ (H : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) ρ₁ ρ₂ δ P P₁ P₂, IsRepL H ρ → Blk H ρ ρ₁ ρ₂ →
    IsSen ρ δ P → IsSen ρ₁ δ P₁ → IsSen ρ₂ δ P₂ → P = P₁ * P₂
  twist : ∀ n (U : Subgroup (Γ p)) (ρ τ : LRep p n) (c : ℤ) δ P, IsOpen (U : Set (Γ p)) →
    (∀ g ∈ U, (τ g).val = ((epsL g ^ c : (Qp p)ˣ) : Qp p) • (ρ g).val) → IsSen ρ δ P →
    IsSen τ δ (P.comp (Polynomial.X + Polynomial.C (c : Qp p)))
  dual : ∀ n (U : Subgroup (Γ p)) (ρ τ : LRep p n) δ P, IsOpen (U : Set (Γ p)) →
    (∀ g ∈ U, (τ g).val = (ρ g)⁻¹.valᵀ) → IsSen ρ δ P →
    IsSen τ δ ((-1) ^ n * P.comp (-Polynomial.X))

def ClA : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (E : PadicCoeffField p) (δ : Γ p) (A : Type) [CommRing A]
  [Algebra ℤ_[p] A] (o : OE E →ₐ[ℤ_[p]] A) (ρ : Γ p → GL (Fin n) A),
  IsOpen (H : Set (Γ p)) → FiniteDimensional ℚ_[p] E → (∀ a : Qp p, (∀ g ∈ H, g a = a) → δ a ∈ E) →
  Coef p A → BreuilKisin.Hom H ρ → BreuilKisin.IsPadicContinuousAtOne H ρ →
  (∀ a b : ℤ, ∃ S : Finset A, ∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E'),
    FiniteDimensional ℚ_[p] E' → x.comp o = inc h → (IsTauDeRham H (spc x ρ) δ a b ↔ ∀ s ∈ S, x s = 0)) ∧
  ∃ (k : ℕ) (s : ℕ → A), ∀ (E' : PadicCoeffField p) (h : E ≤ E') (x : A →ₐ[ℤ_[p]] OE E'),
    FiniteDimensional ℚ_[p] E' → x.comp o = inc h → ∀ P, IsSen (spc x ρ) δ P →
      ∀ i, (p : Qp p) ^ k * P.coeff i = x (s i)
def LimitsOfPointsProperty : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (r : ℕ → LRep p n) (ε : ℕ → ℝ) (δ : Γ p),
  IsRepL H ρ → (∀ j, IsRepL H (r j)) → Tendsto ε atTop (𝓝 0) →
  (∀ j, ∀ g ∈ H, ∀ i k, ‖((r j g).val - (ρ g).val) i k‖ ≤ ε j) →
  (∀ a b, (∀ j, IsTauDeRham H (r j) δ a b) → IsTauDeRham H ρ δ a b) ∧
  ∀ P (Q : ℕ → (Qp p)[X]), IsSen ρ δ P → (∀ j, IsSen (r j) δ (Q j)) →
    ∀ i, Tendsto (fun j => (Q j).coeff i) atTop (𝓝 (P.coeff i))
def ConjugatesConvergeOfTraces : Prop := ∀ (G : Type) [Group G] (S : Subgroup G) (n : ℕ) (r : G → GL (Fin n) (Qp p))
  (s : ℕ → G → GL (Fin n) (Qp p)) (ε : ℕ → ℝ),
  (∀ a ∈ S, ∀ b ∈ S, r (a * b) = r a * r b) → (∀ j, ∀ a ∈ S, ∀ b ∈ S, s j (a * b) = s j a * s j b) →
  (∀ g ∈ S, ∀ i k, ‖(r g).val i k‖ ≤ 1) → (∀ j, ∀ g ∈ S, ∀ i k, ‖(s j g).val i k‖ ≤ 1) →
  (∀ V : Submodule (Qp p) (Fin n → Qp p), (∀ g ∈ S, ∀ v ∈ V, (r g).val *ᵥ v ∈ V) →
    ∃ V' : Submodule (Qp p) (Fin n → Qp p), (∀ g ∈ S, ∀ v ∈ V', (r g).val *ᵥ v ∈ V') ∧ IsCompl V V') →
  Tendsto ε atTop (𝓝 0) → (∀ j, ∀ g ∈ S, ‖(s j g).val.trace - (r g).val.trace‖ ≤ ε j) →
  ∃ (X : ℕ → GL (Fin n) (Qp p)) (ε' : ℕ → ℝ), Tendsto ε' atTop (𝓝 0) ∧
    ∀ j, ∀ g ∈ S, ∀ i k, ‖((X j * s j g * (X j)⁻¹).val - (r g).val) i k‖ ≤ ε' j

end
end PhiModuleTheory.T
end
section

open scoped Matrix Topology
open PadicHodge Matrix Filter

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def Hmm (H : Subgroup (Γ p)) (m : ℕ) : Subgroup (Γ p) := H ⊓ CyclotomicLevelSubgroup₂ p m
def CyclotomicKernelSubgroup₃ (H : Subgroup (Γ p)) : Subgroup (Γ p) := ⨅ m, Hmm H m
abbrev chC (g : Γ p) : ℂ_[p] := G.eC g

section
variable {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ]
def EntriesNormLe₃ {a b : Type} (r : ℝ) (X : Matrix a b Λ) : Prop := ∀ i j, ‖X i j‖ ≤ r
def Fxd (σ : Γ p → Λ →+* Λ) (U : Subgroup (Γ p)) (x : Λ) : Prop := ∀ g ∈ U, σ g x = x
structure IsIsometricSemilinearAction (σ : Γ p → Λ →+* Λ) : Prop where
  mul : ∀ g h x, σ (g * h) x = σ g (σ h x)
  one : ∀ x, σ 1 x = x
  nrm : ‖(1 : Λ)‖ ≤ 1
  iso : ∀ g x, ‖σ g x‖ = ‖x‖
  cont : ∀ x, Continuous fun g => σ g x
  alg : ∀ g (c : ℂ_[p]), σ g (algebraMap _ _ c) = algebraMap _ _ (σC g c)
structure IsFixedOrthonormalBasis (σ : Γ p → Λ →+* Λ) (I : Type) (c : Λ →ₗ[ℂ_[p]] I → ℂ_[p]) : Prop where
  le : ∀ x (r : ℝ), 0 ≤ r → (‖x‖ ≤ r ↔ ∀ i, ‖c x i‖ ≤ r)
  null : ∀ x (ε : ℝ), 0 < ε → {i | ε ≤ ‖c x i‖}.Finite
  surj : ∀ b : I → ℂ_[p], (∀ ε : ℝ, 0 < ε → {i | ε ≤ ‖b i‖}.Finite) → ∃ x, c x = b
  eqv : ∀ g x i, c (σ g x) i = σC g (c x i)
structure IsTateSenNormalisedTrace (σ : Γ p → Λ →+* Λ) (H : Subgroup (Γ p)) (m : ℕ) (γ : Γ p) (C : ℝ) (R : Λ → Λ) : Prop where
  op : IsOpen (H : Set (Γ p))
  two : 2 ≤ m
  mem : γ ∈ Hmm H m
  gen : ‖chi γ - 1‖ = (p : ℝ) ^ (-m : ℤ)
  add : ∀ x y, Fxd σ (CyclotomicKernelSubgroup₃ H) x → Fxd σ (CyclotomicKernelSubgroup₃ H) y → R (x + y) = R x + R y
  fix : ∀ x, Fxd σ (CyclotomicKernelSubgroup₃ H) x → Fxd σ (Hmm H m) (R x)
  id : ∀ x, Fxd σ (Hmm H m) x → R x = x
  lin : ∀ a x, Fxd σ (Hmm H m) a → Fxd σ (CyclotomicKernelSubgroup₃ H) x → R (a * x) = a * R x
  bd : ∀ x, Fxd σ (CyclotomicKernelSubgroup₃ H) x → ‖R x‖ ≤ C * ‖x‖
  inj : ∀ x, Fxd σ (CyclotomicKernelSubgroup₃ H) x → ‖x - R x‖ ≤ C * ‖σ γ x - x‖
  surj : ∀ x, Fxd σ (CyclotomicKernelSubgroup₃ H) x → R x = 0 → ∃ y, Fxd σ (CyclotomicKernelSubgroup₃ H) y ∧ R y = 0 ∧ σ γ y - y = x
  eqv : ∀ g ∈ H, ∀ x, Fxd σ (CyclotomicKernelSubgroup₃ H) x → R (σ g x) = σ g (R x)
  avg : ∀ (r : ℕ) x, Fxd σ (Hmm H (m + r)) x →
    (p : Λ) ^ r * R x = ∑ i ∈ Finset.range (p ^ r), σ (γ ^ i) x
  dens : ∀ x, Fxd σ (CyclotomicKernelSubgroup₃ H) x → ∀ ε : ℝ, 0 < ε → ∃ (r : ℕ) (y : Λ), Fxd σ (Hmm H (m + r)) y ∧ ‖x - y‖ ≤ ε
structure IsContinuousMatrixOneCocycle {B : Type} [CommRing B] [TopologicalSpace B] {n : ℕ} (τ : Γ p → B →+* B)
    (H : Subgroup (Γ p)) (U : Γ p → Matrix (Fin n) (Fin n) B) : Prop where
  one : U 1 = 1
  mul : ∀ g ∈ H, ∀ h ∈ H, U (g * h) = U g * (U h).map (τ g)
  cont : ContinuousOn U H
end

variable (p)
def AlmostEtaleDescent : Prop := ∀ H U : Subgroup (Γ p), IsOpen (H : Set (Γ p)) → IsOpen (U : Set (Γ p)) → U.Normal →
  ∃ (S : Finset (Γ p)) (α : Qp p), (∀ s ∈ S, s ∈ CyclotomicKernelSubgroup₃ H) ∧ (∀ h ∈ CyclotomicKernelSubgroup₃ H, ∃! s, s ∈ S ∧ s⁻¹ * h ∈ U) ∧
    ‖α‖ ≤ p ∧ (∀ h ∈ CyclotomicKernelSubgroup₃ H, h ∈ U → h α = α) ∧ ∑ s ∈ S, s α = 1
def NormalisedTracesExist : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ H : Subgroup (Γ p), IsOpen (H : Set (Γ p)) →
  ∃ m₀, ∀ m ≥ m₀, ∃ γ R, IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R
def TateSenCoordinatewise : Prop := ∀ (Λ : Type) [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] (σ : Γ p → Λ →+* Λ)
  (I : Type) (c : Λ →ₗ[ℂ_[p]] I → ℂ_[p]), IsIsometricSemilinearAction σ → IsFixedOrthonormalBasis σ I c →
  (∀ H m γ C R, 0 ≤ C → IsTateSenNormalisedTrace (Λ := ℂ_[p]) σC H m γ C R → ∃ R', IsTateSenNormalisedTrace σ H m γ C R') ∧
  ∀ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) → ∃ (d : ℕ) (k : Fin d → Qp p) (π : Fin d → Λ → Λ),
    (∀ l, ∀ g ∈ U, g (k l) = k l) ∧ (∀ l, ContinuousOn (π l) {x | Fxd σ U x}) ∧
    ∀ x, Fxd σ U x → (∀ l, Fxd σ ⊤ (π l x)) ∧ x = ∑ l, ((k l : Qp p) : ℂ_[p]) • π l x
def TwistPerturbation : Prop := ∀ (Λ : Type) [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [CompleteSpace Λ]
  [IsUltrametricDist Λ] (σ : Γ p → Λ →+* Λ) H m γ (C c : ℝ) R (a b : ℕ) (A : Matrix (Fin a) (Fin a) Λ)
  (A' : Matrix (Fin b) (Fin b) Λ), IsIsometricSemilinearAction σ → IsTateSenNormalisedTrace σ H m γ C R → 1 ≤ C → 0 ≤ c → c * C < 1 →
  (∀ i j, Fxd σ (Hmm H m) (A i j)) → (∀ i j, Fxd σ (Hmm H m) (A' i j)) → EntriesNormLe₃ c (A - 1) → EntriesNormLe₃ c (A' - 1) →
  (∀ Y : Matrix (Fin a) (Fin b) Λ, (∀ i j, Fxd σ (CyclotomicKernelSubgroup₃ H) (Y i j)) →
    (∀ i j, Fxd σ (Hmm H m) ((A * Y.map (σ γ) * A' - Y) i j)) → ∀ i j, Fxd σ (Hmm H m) (Y i j)) ∧
  ∀ (X : Matrix (Fin a) (Fin b) Λ) (r : ℝ), (∀ i j, Fxd σ (CyclotomicKernelSubgroup₃ H) (X i j) ∧ R (X i j) = 0) → EntriesNormLe₃ r X →
    ∃ Y : Matrix (Fin a) (Fin b) Λ, (∀ i j, Fxd σ (CyclotomicKernelSubgroup₃ H) (Y i j) ∧ R (Y i j) = 0) ∧
      A * Y.map (σ γ) * A' - Y = X ∧ EntriesNormLe₃ (C * r) Y
def AdditiveH1Vanishing : Prop := ∀ (Λ : Type) [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [CompleteSpace Λ]
  [IsUltrametricDist Λ] (σ : Γ p → Λ →+* Λ) (H : Subgroup (Γ p)) (w : Γ p → Λ), IsIsometricSemilinearAction σ →
  IsOpen (H : Set (Γ p)) → ContinuousOn w (CyclotomicKernelSubgroup₃ H) →
  (∀ g ∈ CyclotomicKernelSubgroup₃ H, ∀ h ∈ CyclotomicKernelSubgroup₃ H, w (g * h) = w g + σ g (w h)) → ∃ b, ∀ h ∈ CyclotomicKernelSubgroup₃ H, w h = σ h b - b
def GeneralLinearH1NearOne : Prop := ∀ (Λ : Type) [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [CompleteSpace Λ]
  [IsUltrametricDist Λ] (σ : Γ p → Λ →+* Λ) (H : Subgroup (Γ p)) (n : ℕ)
  (U : Γ p → Matrix (Fin n) (Fin n) Λ) (r : ℝ), IsIsometricSemilinearAction σ → IsOpen (H : Set (Γ p)) → IsContinuousMatrixOneCocycle σ (CyclotomicKernelSubgroup₃ H) U →
  0 ≤ r → r * p ^ 2 < 1 → (∀ g ∈ CyclotomicKernelSubgroup₃ H, EntriesNormLe₃ r (U g - 1)) →
  ∃ M : GL (Fin n) Λ, EntriesNormLe₃ (p * r) (M.val - 1) ∧ EntriesNormLe₃ (p * r) (M⁻¹.val - 1) ∧
    ∀ h ∈ CyclotomicKernelSubgroup₃ H, U h * M.val.map (σ h) = M.val
def DecompletionOverLambda : Prop := ∀ C : ℝ, 1 ≤ C → ∃ c : ℝ, 0 < c ∧ c * C < 1 ∧
  ∀ (Λ : Type) [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [CompleteSpace Λ]
  [IsUltrametricDist Λ] (σ : Γ p → Λ →+* Λ) H m γ R (n : ℕ) (U : Γ p → Matrix (Fin n) (Fin n) Λ) (r : ℝ),
  IsIsometricSemilinearAction σ → IsTateSenNormalisedTrace σ H m γ C R → IsContinuousMatrixOneCocycle σ H U → 0 < r → r ≤ c → (∀ g ∈ H, EntriesNormLe₃ (r * c) (U g - 1)) →
  ∃ (M : GL (Fin n) Λ) (V : Γ p → Matrix (Fin n) (Fin n) Λ), (∀ g ∈ H, U g * M.val.map (σ g) = M.val * V g) ∧
    (∀ h ∈ CyclotomicKernelSubgroup₃ H, V h = 1) ∧ (∀ g ∈ Hmm H m, ∀ i j, Fxd σ (Hmm H m) (V g i j)) ∧
    ∀ g ∈ H, EntriesNormLe₃ r (V g - 1)
def SenDerivativeAtOne : Prop := ∀ (Λ : Type) [NormedCommRing Λ] [NormedAlgebra ℂ_[p] Λ] [CompleteSpace Λ]
  [IsUltrametricDist Λ] (U : Subgroup (Γ p)) (n : ℕ) (V : Γ p → Matrix (Fin n) (Fin n) Λ), ‖(1 : Λ)‖ ≤ 1 →
  IsOpen (U : Set (Γ p)) → (∀ g ∈ U, ∀ h ∈ U, V (g * h) = V g * V h) → ContinuousOn V U →
  (∀ h ∈ CyclotomicKernelSubgroup₃ U, V h = 1) → ∃ Θ : Matrix (Fin n) (Fin n) Λ,
    (∀ ε : ℝ, 0 < ε → ∃ U' : Subgroup (Γ p), IsOpen (U' : Set (Γ p)) ∧ U' ≤ U ∧ ∀ g ∈ U',
      EntriesNormLe₃ (ε * ‖chC g - 1‖) (V g - 1 - (chC g - 1) • Θ)) ∧
    ∀ F : Subring Λ, IsClosed (F : Set Λ) → (∀ a : ℚ_[p], algebraMap ℂ_[p] Λ (algebraMap _ _ a) ∈ F) →
      (∀ g ∈ U, ∀ i j, V g i j ∈ F) → ∀ i j, Θ i j ∈ F

end
end PhiModuleTheory.T
end
section

open PadicHodge Finset PeriodModulesAndTowers.SenRamifiedTowerTraces PhiModuleTheory.T.TameResidues PhiModuleTheory.T.PthPowerApproximationInTower PhiModuleTheory.T.CyclotomicFixedFieldTower
namespace PhiModuleTheory.T.AlmostSurjectiveTrace
variable {p : ℕ} [hp : Fact p.Prime]

theorem shrink (P : Qp p → Prop) (s : Γ p) {θ η : ℝ} {c : Qp p} (c0 : 0 < ‖c‖) (c1 : ‖c‖ < 1) (ct : θ ≤ ‖c‖)
    (sc : s c = c) (e0 : 0 ≤ η) (e1 : η < 1)
    (hF : ∀ y, P y → ‖y‖ ≤ 1 → ∃ x, P x ∧ P ((y - x ^ p) / c) ∧ ‖x‖ ≤ 1 ∧ ‖y - x ^ p‖ ≤ θ)
    (h : ∀ y, P y → ‖y‖ ≤ 1 → ‖s y - y‖ ≤ η) : ∀ y, P y → ‖y‖ ≤ 1 → s y = y := by
  set κ := max η (max ‖c‖ (p : ℝ)⁻¹) with hκ
  have k1 : κ < 1 := max_lt e1 (max_lt c1 prime_inv_lt_one₂)
  have k0 : 0 ≤ κ := e0.trans (le_max_left _ _)
  have it : ∀ m : ℕ, ∀ y, P y → ‖y‖ ≤ 1 → ‖s y - y‖ ≤ κ ^ m := fun m => by
    induction m with
    | zero => intro y a b; rw [pow_zero]; exact (h y a b).trans e1.le
    | succ m ih =>
      intro y a b
      obtain ⟨x, x1, x2, x3, x4⟩ := hF y a b
      have c2 : c ≠ 0 := norm_pos_iff.1 c0
      obtain ⟨w, hw⟩ : ∃ w, w = (y - x ^ p) / c := ⟨_, rfl⟩
      rw [← hw] at x2
      have w1 : ‖w‖ ≤ 1 := by rw [hw, norm_div, div_le_one c0]; exact x4.trans ct
      have e : y = x ^ p + c * w := by rw [hw]; field_simp; ring
      have d1 := ih x x1 x3
      have d2 := h x x1 x3
      have d3 := norm_add_pow_sub_le x3 (d2.trans e1.le)
      rw [add_sub_cancel] at d3
      rw [show s y - y = (s x ^ p - x ^ p - (s x - x) ^ p) + ((s x - x) ^ p + c * (s w - w)) by
        rw [e, map_add, map_mul, map_pow, sc]; ring, pow_succ']
      refine norm_add_le_of_le_of_le₅ (d3.trans ?_) (norm_add_le_of_le_of_le₅ ?_ ?_)
      · exact mul_le_mul (le_max_of_le_right (le_max_right _ _)) d1 (norm_nonneg _) k0
      · rw [norm_pow]
        refine (pow_le_pow_of_le_one (norm_nonneg _) (d2.trans e1.le) hp.out.two_le).trans ?_
        rw [pow_two]
        exact mul_le_mul (d2.trans (le_max_left _ _)) d1 (norm_nonneg _) k0
      · rw [norm_mul]
        exact mul_le_mul (le_max_of_le_right (le_max_left _ _)) (ih w x2 w1) (norm_nonneg _) k0
  intro y a b
  exact sub_eq_zero.1 (norm_le_zero_iff.1
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one k0 k1) fun m => it m y a b))

theorem big (U : Subgroup (Γ p)) (hU : IsOpen (U : Set (Γ p))) {s : Γ p} (hs : chi s = 1) (sU : s ∉ U)
    {η : ℝ} (e0 : 0 ≤ η) (e1 : η < 1) :
    ∃ y : Qp p, (‖y‖ ≤ 1 ∧ ∀ g ∈ U, chi g = 1 → g y = y) ∧ η ≤ ‖s y - y‖ := by
  let χ : U →* ℤ_[p]ˣ := MonoidHom.mk' (fun g => cyclotomicCharacter (Qp p) p g.1.toRingEquiv) fun a b =>
    Units.ext (chi_mul a.1 b.1)
  have hχ : ∀ g : U, (χ g : ℤ_[p]) = chi g.1 := fun _ => rfl
  have hc : Continuous fun g : U => (χ g : ℤ_[p]) :=
    (Units.continuous_val.comp (cyclotomicCharacter.continuous p ℚ_[p] (Qp p))).comp continuous_subtype_val
  have hq0 : 0 < ‖(p : ℤ_[p])‖ := by rw [PadicInt.norm_p]; have := hp.out.pos; positivity
  obtain ⟨σ, ⟨σU, σ1⟩, σ2, σ3⟩ := ex_sigma _ (open_Hs χ hU hc (half_pos hq0))
  obtain ⟨L, θ, mono, t1, h1, h2, h3, h4⟩ := tower χ hU hc ⟨σ, σU⟩ σ2 (σ1.trans_lt (half_lt_self hq0))
    fun h => σ3 (congrArg Units.val h)
  obtain ⟨k, ζ, hζ, z1, z2, z3⟩ := root_near (p := p) t1
  obtain ⟨m, hm⟩ := h4 ((p : ℝ) ^ (-k : ℤ)) (by have := hp.out.pos; positivity) (1 - ζ) fun g hg => by
    rw [map_sub, map_one, (fix_iff hζ g.1).2 hg]
  by_contra! hc
  have key := shrink (fun y => ∃ n, y ∈ L n) s z3 z2 z1 (by
      rw [map_sub, map_one, (fix_iff hζ s).2 (by rw [hs, sub_self, norm_zero]; positivity)]) e0 e1
    (by
      rintro y ⟨n, hy⟩ y1
      obtain ⟨x, x1, x2, x3⟩ := h1 n y hy y1
      exact ⟨x, ⟨_, x1⟩, ⟨max (n + 1) m, div_mem (mono (le_max_left _ _)
        (sub_mem (mono n.le_succ hy) (pow_mem x1 p))) (mono (le_max_right _ _) hm)⟩, x2, x3⟩)
    (by
      rintro y ⟨n, hy⟩ y1
      exact (hc y ⟨y1, fun g hg h => h2 n y hy ⟨g, hg⟩ (Units.ext h)⟩).le)
  obtain ⟨z, hz, h5⟩ := h3 s sU
  by_cases z1 : ‖z‖ ≤ 1
  · exact h5 (key z ⟨0, hz⟩ z1)
  · have := key z⁻¹ ⟨0, inv_mem hz⟩ (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_le.1 z1).le)
    rw [map_inv₀, inv_inj] at this
    exact h5 this

theorem dedekind_independence_norm (P : Qp p → Prop) (P1 : P 1) (Pm : ∀ a b, P a → P b → P (a * b)) (Pn : ∀ a, P a → ‖a‖ ≤ 1)
    (S : Finset (Γ p)) {t : Γ p} (ht : t ∈ S) {η : ℝ} (e0 : 0 ≤ η) (T : Finset (Γ p))
    (hT : ∀ r ∈ T, ∃ y, P y ∧ η ≤ ‖t y - r y‖) : ∀ a : Γ p → Qp p, (∀ s ∈ S, s ≠ t → s ∉ T → a s = 0) →
      ∃ z, P z ∧ η ^ T.card * ‖a t‖ ≤ ‖∑ s ∈ S, a s * s z‖ := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro a ha
    refine ⟨1, P1, ?_⟩
    rw [sum_eq_single_of_mem t ht fun s hs h => by rw [ha s hs h (notMem_empty _), zero_mul]]
    simp
  | insert r T hr ih =>
    intro a ha
    obtain ⟨y, y1, y2⟩ := hT r (mem_insert_self _ _)
    obtain ⟨z, z1, z2⟩ := ih (fun q hq => hT q (mem_insert_of_mem hq)) (fun s => a s * (s y - r y))
      fun s hs h1 h2 => by
        by_cases h : s = r
        · rw [h, sub_self, mul_zero]
        · rw [ha s hs h1 (by simp [h, h2]), zero_mul]
    have e : ∑ s ∈ S, a s * (s y - r y) * s z =
        ∑ s ∈ S, a s * s (y * z) - r y * ∑ s ∈ S, a s * s z := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by rw [map_mul]; ring
    have h1 : η ^ (insert r T).card * ‖a t‖ ≤ η ^ T.card * ‖a t * (t y - r y)‖ := by
      rw [card_insert_of_notMem hr, pow_succ, norm_mul, mul_assoc, mul_comm η]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left y2 (norm_nonneg _)) (by positivity)
    rw [e] at z2
    rcases le_max_iff.1 ((h1.trans z2).trans (sub_le _ _)) with h | h
    · exact ⟨_, Pm _ _ y1 z1, h⟩
    · refine ⟨z, z1, h.trans ?_⟩
      rw [norm_mul, norm_gal]
      exact mul_le_of_le_one_left (norm_nonneg _) (Pn y y1)

theorem chi_inf {H : Subgroup (Γ p)} {g : Γ p} (h : g ∈ CyclotomicKernelSubgroup₃ H) : chi g = 1 := by
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  refine sub_eq_zero.1 (norm_le_zero_iff.1
    (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 prime_inv_lt_one₂) fun m => ?_))
  have : ‖chi g - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := (Subgroup.mem_iInf.1 h m).2
  rwa [zpow_neg, zpow_natCast, ← inv_pow] at this
end PhiModuleTheory.T.AlmostSurjectiveTrace

namespace PhiModuleTheory.T
open AlmostSurjectiveTrace
theorem ts1 (p : ℕ) [Fact p.Prime] : AlmostEtaleDescent p := fun H U _ hU _ => by
  classical
  have hp : p.Prime := Fact.out
  have := fidx U hU
  obtain ⟨S, h1, h2, h3⟩ := exists_transversal_sum_invariant (CyclotomicKernelSubgroup₃ H) U
  obtain ⟨t, ⟨ht, -⟩, -⟩ := h2 1 (one_mem _)
  have h0 : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.pos; positivity
  obtain ⟨η, e0, e1, e2⟩ : ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ η ^ ((S.erase t).card + 1) = (p : ℝ)⁻¹ :=
    ⟨_, Real.rpow_nonneg h0.le _, Real.rpow_lt_one h0.le prime_inv_lt_one₂ (by positivity),
      Real.rpow_inv_natCast_pow h0.le (Nat.succ_ne_zero _)⟩
  obtain ⟨z, ⟨z1, z2⟩, z3⟩ := dedekind_independence_norm (fun y : Qp p => ‖y‖ ≤ 1 ∧ ∀ g ∈ U, chi g = 1 → g y = y) (by simp)
    (fun a b ha hb => ⟨by rw [norm_mul]; exact mul_le_one₀ ha.1 (norm_nonneg _) hb.1,
      fun g hg h => by rw [map_mul, ha.2 g hg h, hb.2 g hg h]⟩) (fun a ha => ha.1) S ht e0 (S.erase t)
    (fun r hr => by
      obtain ⟨r1, r2⟩ := mem_erase.1 hr
      obtain ⟨y, y1, y2⟩ := big U hU (s := r⁻¹ * t) (chi_inf (mul_mem (inv_mem (h1 r r2)) (h1 t ht)))
        (fun h => r1 ((h2 t (h1 t ht)).unique ⟨r2, h⟩ ⟨ht, by simp⟩)) e0 e1
      refine ⟨y, y1, y2.trans_eq ?_⟩
      rw [← norm_gal r, map_sub, ← AlgEquiv.mul_apply, mul_inv_cancel_left])
    (fun _ => 1) fun s hs a b => (b (mem_erase.2 ⟨a, hs⟩)).elim
  simp only [one_mul, norm_one, mul_one] at z3
  have t1 : (p : ℝ)⁻¹ ≤ ‖∑ s ∈ S, s z‖ :=
    (e2.ge.trans (pow_le_pow_of_le_one e0 e1.le (Nat.le_succ _))).trans z3
  have t0 := h0.trans_le t1
  have fx : ∀ h ∈ CyclotomicKernelSubgroup₃ H, h (∑ s ∈ S, s z) = ∑ s ∈ S, s z := fun h hh => by
    rw [map_sum]
    exact h3 (Qp p) (fun s => s z) (fun s _ u hu hv => by
      rw [AlgEquiv.mul_apply, z2 u hv (chi_inf hu)]) h hh
  refine ⟨S, z / ∑ s ∈ S, s z, h1, h2, ?_, fun h hh hu => ?_, ?_⟩
  · rw [norm_div, div_le_iff₀ t0]
    rw [inv_le_iff_one_le_mul₀' (by exact_mod_cast hp.pos)] at t1
    exact z1.trans t1
  · rw [map_div₀, fx h hh, z2 h hu (chi_inf hh)]
  · rw [sum_congr rfl fun s hs => by rw [map_div₀, fx s (h1 s hs)], ← sum_div, div_self (norm_pos_iff.1 t0)]
end PhiModuleTheory.T
end
section

open scoped Topology
open PadicHodge

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GaloisActionContinuity

theorem stab_open (a : Qp p) : IsOpen {g : Γ p | g a = a} :=
  stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (L := Qp p) a

theorem cont_σC (x : ℂ_[p]) : Continuous fun g : Γ p => σC g x := by
  refine continuous_iff_continuousAt.2 fun h => ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨a, ha⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe (α := Qp p)) x ε hε
  rw [dist_eq_norm] at ha
  have ho : IsOpen {g : Γ p | (h⁻¹ * g) a = a} :=
    (stab_open a).preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp)] with g hg
  have e : g a = h a := by
    have := congrArg h hg
    simpa using this
  rw [dist_eq_norm]
  have e2 : σC g x - σC h x = σC g (x - a) + -σC h (x - a) := by
    rw [map_sub, map_sub, σC_coe, σC_coe, e]; ring
  rw [e2]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rwa [norm_σC]
  · rwa [norm_neg, norm_σC]

end GaloisActionContinuity

variable (p) in
theorem isSemilinearAction_padicComplex : IsIsometricSemilinearAction (Λ := ℂ_[p]) σC where
  mul := σC_mul
  one := σC_one
  nrm := by simp
  iso := norm_σC
  cont := GaloisActionContinuity.cont_σC
  alg _ _ := rfl

end
end PhiModuleTheory.T
end
section

open scoped Topology
open PadicHodge

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace CyclotomicGenerator

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem mem_cyclotomicLevelSubgroup {g : Γ p} {m : ℕ} : g ∈ CyclotomicLevelSubgroup₂ p m ↔ ‖chi g - 1‖ ≤ (p : ℝ) ^ (-m : ℤ) := Iff.rfl

theorem cyclotomicLevelSubgroup_anti {a b : ℕ} (h : a ≤ b) : CyclotomicLevelSubgroup₂ p b ≤ CyclotomicLevelSubgroup₂ p a := fun g hg =>
  le_trans (b := (p : ℝ) ^ (-b : ℤ)) hg
    (zpow_le_zpow_right₀ one_lt_p.le (by omega))

theorem Hmm_anti (H : Subgroup (Γ p)) {a b : ℕ} (h : a ≤ b) : Hmm H b ≤ Hmm H a :=
  inf_le_inf_left _ (cyclotomicLevelSubgroup_anti h)

theorem Hmm_mono {H U : Subgroup (Γ p)} (h : U ≤ H) (m : ℕ) : Hmm U m ≤ Hmm H m :=
  inf_le_inf_right _ h

theorem cyclotomicKernelSubgroup_le_level (H : Subgroup (Γ p)) (m : ℕ) : CyclotomicKernelSubgroup₃ H ≤ Hmm H m := iInf_le _ m

theorem Hmm_le (H : Subgroup (Γ p)) (m : ℕ) : Hmm H m ≤ H := inf_le_left

theorem mem_cyclotomicKernelSubgroup {H : Subgroup (Γ p)} {g : Γ p} (h : g ∈ H) (h1 : chi g = 1) : g ∈ CyclotomicKernelSubgroup₃ H := by
  refine Subgroup.mem_iInf.2 fun m => ⟨h, ?_⟩
  change ‖chi g - 1‖ ≤ _
  rw [h1, sub_self, norm_zero]
  have := one_lt_p (p := p)
  positivity

theorem Hinf_le_Hinf_of_le {H U : Subgroup (Γ p)} (h : U ≤ H) : CyclotomicKernelSubgroup₃ U ≤ CyclotomicKernelSubgroup₃ H :=
  iInf_mono fun m => Hmm_mono h m

theorem chi_inv_mul (g : Γ p) : chi g⁻¹ * chi g = 1 := by
  rw [← chi_mul, inv_mul_cancel, chi_one]

theorem chi_comm {a b : Γ p} : chi (a⁻¹ * b⁻¹ * a * b) = 1 := by
  simp only [chi_mul]
  linear_combination chi_inv_mul a * chi b⁻¹ * chi b + chi_inv_mul b

theorem isOpen_cyclotomicLevelSubgroup₂ (m : ℕ) : IsOpen (CyclotomicLevelSubgroup₂ p m : Set (Γ p)) := by
  obtain ⟨ζ, hζ⟩ := exists_prim (p := p) m
  have : (CyclotomicLevelSubgroup₂ p m : Set (Γ p)) = {g | g ζ = ζ} := by
    ext g
    exact (fix_iff hζ g).symm
  rw [this]
  exact GaloisActionContinuity.stab_open ζ

theorem Hmm_open {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (m : ℕ) :
    IsOpen (Hmm H m : Set (Γ p)) := hH.inter (isOpen_cyclotomicLevelSubgroup₂ m)

theorem tower {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (x : Qp p)
    (hx : ∀ g ∈ CyclotomicKernelSubgroup₃ H, g x = x) : ∃ m, ∀ g ∈ Hmm H m, g x = x := by
  let V : ℕ → Set (Γ p) := fun m => (Hmm H m : Set (Γ p))ᶜ ∪ {g | g x = x}
  have hV : ∀ m, IsOpen (V m) := fun m =>
    (((Hmm H m).isClosed_of_isOpen (Hmm_open hH m)).isOpen_compl).union (GaloisActionContinuity.stab_open x)
  have hc : (Set.univ : Set (Γ p)) ⊆ ⋃ m, V m := fun g _ => by
    by_cases h : g ∈ CyclotomicKernelSubgroup₃ H
    · exact Set.mem_iUnion.2 ⟨0, Or.inr (hx g h)⟩
    · obtain ⟨m, hm⟩ : ∃ m, g ∉ Hmm H m := by
        by_contra! hh
        exact h (Subgroup.mem_iInf.2 hh)
      exact Set.mem_iUnion.2 ⟨m, Or.inl hm⟩
  have hm' : ∀ a b, a ≤ b → V a ⊆ V b := fun a b hab g hg => by
    rcases hg with h1 | h2
    · exact Or.inl fun h3 => h1 (Hmm_anti H hab h3)
    · exact Or.inr h2
  have hd : Directed (· ⊆ ·) V := fun a b =>
    ⟨max a b, hm' _ _ (le_max_left _ _), hm' _ _ (le_max_right _ _)⟩
  obtain ⟨m, hm⟩ := isCompact_univ.elim_directed_cover V hV hc hd
  refine ⟨m, fun g hg => ?_⟩
  rcases hm (Set.mem_univ g) with h | h
  · exact absurd hg h
  · exact h

structure IsTowerGenerator (H : Subgroup (Γ p)) (m : ℕ) (γ : Γ p) : Prop where
  mem : γ ∈ H
  two : 2 ≤ m
  nrm : ‖chi γ - 1‖ = (p : ℝ) ^ (-m : ℤ)

theorem norm_p_eq : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := PadicInt.norm_p

theorem IsTowerGenerator.lt {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} (h : IsTowerGenerator H m γ) : ‖chi γ - 1‖ < ‖(p : ℤ_[p])‖ := by
  rw [h.nrm, norm_p_eq, ← zpow_neg_one, zpow_lt_zpow_iff_right₀ one_lt_p]
  have := h.two
  omega

theorem IsTowerGenerator.mem_Hmm {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} (h : IsTowerGenerator H m γ) : γ ∈ Hmm H m :=
  ⟨h.mem, le_of_eq h.nrm⟩

theorem IsTowerGenerator.mono {H U : Subgroup (Γ p)} (hU : U ≤ H) {m : ℕ} {γ : Γ p} (h : IsTowerGenerator U m γ) : IsTowerGenerator H m γ :=
  ⟨hU h.mem, h.two, h.nrm⟩

theorem IsTowerGenerator.pow {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} (h : IsTowerGenerator H m γ) (r : ℕ) :
    IsTowerGenerator H (m + r) (γ ^ p ^ r) := by
  refine ⟨H.pow_mem h.mem _, by have := h.two; omega, ?_⟩
  rw [chi_pow, norm_pow_p_pow h.lt, h.nrm, norm_p_eq, inv_pow, ← zpow_natCast, ← zpow_neg,
    ← zpow_add₀ (by have := one_lt_p (p := p); positivity)]
  congr 1
  push_cast
  ring

theorem IsTowerGenerator.pow_mem {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} (h : IsTowerGenerator H m γ) (r : ℕ) :
    γ ^ p ^ r ∈ Hmm H (m + r) := (h.pow r).mem_Hmm

theorem step {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} (h : IsTowerGenerator H m γ) {g : Γ p} (hg : g ∈ CyclotomicLevelSubgroup₂ p m) :
    ∃ i : ℕ, (γ ^ i)⁻¹ * g ∈ CyclotomicLevelSubgroup₂ p (m + 1) := by
  have h0 : chi γ ≠ 1 := fun e => by
    have := h.nrm
    rw [e, sub_self, norm_zero] at this
    have hp := one_lt_p (p := p)
    exact (zpow_pos (by positivity) _).ne this
  obtain ⟨i, hi⟩ := PeriodModulesAndTowers.SenRamifiedTowerTraces.gen (b := chi g) h0 h.lt.le (h.nrm ▸ hg)
  refine ⟨i, ?_⟩
  rw [mem_cyclotomicLevelSubgroup]
  have e : chi ((γ ^ i)⁻¹ * g) - 1 = chi (γ ^ i)⁻¹ * (chi g - chi γ ^ i) := by
    rw [chi_mul, ← chi_pow]
    linear_combination chi_inv_mul (γ ^ i)
  rw [e, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans (hi.trans (le_of_eq ?_))
  rw [h.nrm, norm_p_eq, ← zpow_neg_one, ← zpow_add₀ (by have := one_lt_p (p := p); positivity)]
  congr 1
  push_cast
  ring

theorem digits {H : Subgroup (Γ p)} {m : ℕ} {γ : Γ p} (h : IsTowerGenerator H m γ) {g : Γ p} (hg : g ∈ CyclotomicLevelSubgroup₂ p m)
    (r : ℕ) : ∃ j : ℕ, (γ ^ j)⁻¹ * g ∈ CyclotomicLevelSubgroup₂ p (m + r) := by
  induction r with
  | zero => exact ⟨0, by simpa using hg⟩
  | succ r ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨i, hi⟩ := step (h.pow r) hj
    refine ⟨p ^ r * i + j, ?_⟩
    have e : (γ ^ (p ^ r * i + j))⁻¹ * g = ((γ ^ p ^ r) ^ i)⁻¹ * ((γ ^ j)⁻¹ * g) := by
      rw [pow_add, pow_mul, mul_inv_rev]
      have : ((γ ^ p ^ r) ^ i)⁻¹ * (γ ^ j)⁻¹ = (γ ^ j)⁻¹ * ((γ ^ p ^ r) ^ i)⁻¹ := by
        rw [← mul_inv_rev, ← mul_inv_rev, ← pow_mul, ← pow_add, ← pow_add, add_comm]
      rw [← this]
      group
    rw [e]
    exact hi

theorem exists_gen {U : Subgroup (Γ p)} (hU : IsOpen (U : Set (Γ p))) : ∃ m γ, IsTowerGenerator U m γ := by
  have hp := one_lt_p (p := p)
  obtain ⟨g, h1, h2⟩ := exists_chi_ne (p := p) 1
  have := U.quotient_finite_of_isOpen hU
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨k, hk0, -, hk⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U)) g
  have hlt : ‖chi g - 1‖ < ‖(p : ℤ_[p])‖ := h2.trans_lt (by
    rw [norm_p_eq, ← zpow_neg_one, zpow_lt_zpow_iff_right₀ hp]; push_cast)
  have h3 : chi (g ^ k) - 1 ≠ 0 := by
    rw [chi_pow]
    exact sub_ne_zero.2 (pow_ne_one' hlt h1 hk0.ne')
  have h4 : ‖chi (g ^ k) - 1‖ ≤ (p : ℝ) ^ (-(1 + 1 : ℕ) : ℤ) := by
    refine le_trans ?_ h2
    rw [chi_pow]
    obtain ⟨w, hw⟩ := sub_one_dvd_pow_sub_one (chi g) k
    rw [hw, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _)
  have h5 := PadicInt.norm_eq_zpow_neg_valuation h3
  refine ⟨(chi (g ^ k) - 1).valuation, g ^ k, hk, ?_, by rw [h5]⟩
  rw [h5, zpow_le_zpow_iff_right₀ hp] at h4
  push_cast at h4
  omega

end CyclotomicGenerator
end
end PhiModuleTheory.T
end
section

open scoped Topology
open PadicHodge

namespace PhiModuleTheory.T
noncomputable section
variable {p : ℕ} [Fact p.Prime]

namespace GaloisAveraging
open CyclotomicGenerator

def av (γ : Γ p) (r : ℕ) : Qp p →ₗ[ℚ_[p]] Qp p :=
  ((p ^ r : ℕ) : ℚ_[p])⁻¹ • ∑ i ∈ Finset.range (p ^ r), (γ ^ i).toLinearMap

theorem pn (r : ℕ) : (p : Qp p) ^ r ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

theorem pow_mul_average_eq_sum (γ : Γ p) (r : ℕ) (y : Qp p) :
    (p : Qp p) ^ r * av γ r y = ∑ i ∈ Finset.range (p ^ r), (γ ^ i) y := by
  have h := pn (p := p) r
  rw [av, LinearMap.smul_apply, LinearMap.sum_apply, Algebra.smul_def, map_inv₀, map_natCast]
  push_cast
  rw [mul_inv_cancel_left₀ h]
  rfl

theorem average_eq_of_pow_mul_eq_sum {γ : Γ p} {r : ℕ} {y z : Qp p}
    (h : (p : Qp p) ^ r * z = ∑ i ∈ Finset.range (p ^ r), (γ ^ i) y) : av γ r y = z :=
  mul_left_cancel₀ (pn r) ((pow_mul_average_eq_sum γ r y).trans h.symm)

theorem pow_fix {γ : Γ p} {y : Qp p} (h : γ y = y) (j : ℕ) : (γ ^ j) y = y := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ', AlgEquiv.mul_apply, ih, h]

theorem average_eq_self_of_fixed {γ : Γ p} {y : Qp p} (h : γ y = y) (r : ℕ) : av γ r y = y :=
  average_eq_of_pow_mul_eq_sum (by simp [pow_fix h])

theorem sum_period {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) (hf : ∀ i, f (i + N) = f i)
    (k : ℕ) : ∑ i ∈ Finset.range (N * k), f i = k • ∑ i ∈ Finset.range N, f i := by
  have h : ∀ k i, f (N * k + i) = f i := fun k i => by
    induction k with
    | zero => simp
    | succ k ih => rw [mul_add, mul_one, add_right_comm, hf, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih, succ_nsmul]
    simp only [h]

theorem sum_split {M : Type} [AddCommMonoid M] (f : ℕ → M) (q N : ℕ) :
    ∑ i ∈ Finset.range (q * N), f i =
      ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range N, f (a + q * b) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [add_comm]

theorem period {γ : Γ p} {y : Qp p} {N : ℕ} (h : (γ ^ N) y = y) (i : ℕ) :
    (γ ^ (i + N)) y = (γ ^ i) y := by
  rw [pow_add, AlgEquiv.mul_apply, h]

theorem average_succ_of_pow_fixed {γ : Γ p} {r : ℕ} {y : Qp p} (h : (γ ^ p ^ r) y = y) : av γ (r + 1) y = av γ r y := by
  refine average_eq_of_pow_mul_eq_sum ?_
  rw [show p ^ (r + 1) = p ^ r * p from pow_succ _ _, sum_period (fun i => (γ ^ i) y) _ (period h),
    nsmul_eq_mul, ← pow_mul_average_eq_sum]
  ring

theorem average_eq_average_of_le {γ : Γ p} {r r' : ℕ} {y : Qp p} (h : (γ ^ p ^ r) y = y) (hr : r ≤ r') :
    av γ r' y = av γ r y := by
  induction r', hr using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [average_succ_of_pow_fixed, ih]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_mul]
    exact pow_fix h _

theorem average_mul_of_fixed {γ : Γ p} {a : Qp p} (h : γ a = a) (r : ℕ) (y : Qp p) :
    av γ r (a * y) = a * av γ r y := by
  refine average_eq_of_pow_mul_eq_sum ?_
  rw [mul_left_comm, pow_mul_average_eq_sum, Finset.mul_sum]
  simp only [map_mul, pow_fix h]

theorem comm_fix {H : Subgroup (Γ p)} {γ g : Γ p} (hγ : γ ∈ H)
    (hg : ∀ k ∈ H, g⁻¹ * k * g ∈ H) {y : Qp p} (hy : ∀ h ∈ CyclotomicKernelSubgroup₃ H, h y = y) (i : ℕ) :
    g ((γ ^ i) y) = (γ ^ i) (g y) := by
  have hi := H.pow_mem hγ i
  have he : g⁻¹ * (γ ^ i)⁻¹ * g * γ ^ i ∈ CyclotomicKernelSubgroup₃ H :=
    mem_cyclotomicKernelSubgroup (H.mul_mem (hg _ (H.inv_mem hi)) hi) chi_comm
  have := hy _ he
  have e : g * γ ^ i = γ ^ i * g * (g⁻¹ * (γ ^ i)⁻¹ * g * γ ^ i) := by group
  rw [← AlgEquiv.mul_apply, e, AlgEquiv.mul_apply, this, AlgEquiv.mul_apply]

theorem map_p (g : Γ p) (r : ℕ) : g ((p : Qp p) ^ r) = (p : Qp p) ^ r := by
  rw [map_pow, map_natCast]

theorem galois_average_comm {H : Subgroup (Γ p)} {γ g : Γ p} (hγ : γ ∈ H)
    (hg : ∀ k ∈ H, g⁻¹ * k * g ∈ H) {y : Qp p} (hy : ∀ h ∈ CyclotomicKernelSubgroup₃ H, h y = y) (r : ℕ) :
    g (av γ r y) = av γ r (g y) := by
  symm
  refine average_eq_of_pow_mul_eq_sum ?_
  rw [← map_p g r, ← map_mul, pow_mul_average_eq_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => comm_fix hγ hg hy i

theorem average_comm_apply (γ : Γ p) (r : ℕ) (y : Qp p) : γ (av γ r y) = av γ r (γ y) := by
  symm
  refine average_eq_of_pow_mul_eq_sum ?_
  rw [← map_p γ r, ← map_mul, pow_mul_average_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← pow_succ, ← pow_succ']

theorem average_apply_generator {γ : Γ p} {r : ℕ} {y : Qp p} (h : (γ ^ p ^ r) y = y) : av γ r (γ y) = av γ r y := by
  refine average_eq_of_pow_mul_eq_sum ?_
  rw [pow_mul_average_eq_sum]
  have := (Finset.sum_range_succ' (fun j => (γ ^ j) y) (p ^ r)).symm.trans
    (Finset.sum_range_succ (fun j => (γ ^ j) y) (p ^ r))
  simp only [h, pow_zero, AlgEquiv.one_apply, add_left_inj, pow_succ, AlgEquiv.mul_apply] at this
  exact this.symm

theorem average_pow_apply_of_fixed {γ : Γ p} {r : ℕ} {y : Qp p} (h : (γ ^ p ^ r) y = y) (j : ℕ) :
    av γ r ((γ ^ j) y) = av γ r y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', AlgEquiv.mul_apply, average_apply_generator, ih]
    rw [← AlgEquiv.mul_apply, ← pow_add, add_comm, pow_add, AlgEquiv.mul_apply, h]

theorem fix_low {H : Subgroup (Γ p)} {m : ℕ} {y : Qp p} (hy : ∀ g ∈ Hmm H m, g y = y) :
    ∀ h ∈ CyclotomicKernelSubgroup₃ H, h y = y := fun h hh => hy h (cyclotomicKernelSubgroup_le_level H m hh)

theorem galois_average_eq_of_mem_level {H : Subgroup (Γ p)} {m r : ℕ} {γ : Γ p} (hγ : IsTowerGenerator H m γ) {y : Qp p}
    (hy : ∀ g ∈ Hmm H (m + r), g y = y) {g : Γ p} (hg : g ∈ Hmm H m)
    (hgH : ∀ k ∈ H, g⁻¹ * k * g ∈ H) : g (av γ r y) = av γ r y := by
  rw [galois_average_comm hγ.mem hgH (fix_low hy)]
  obtain ⟨j, hj⟩ := digits hγ hg.2 r
  have hm : (γ ^ j)⁻¹ * g ∈ Hmm H (m + r) :=
    ⟨H.mul_mem (H.inv_mem (H.pow_mem hγ.mem _)) hg.1, hj⟩
  have e : g y = (γ ^ j) y := by
    have := hy _ hm
    rw [AlgEquiv.mul_apply] at this
    have h2 := congrArg (γ ^ j) this
    rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at h2
    exact h2
  rw [e]
  exact average_pow_apply_of_fixed (hy _ (hγ.pow_mem r)) j

theorem average_succ (γ : Γ p) (r : ℕ) (y : Qp p) :
    av γ (r + 1) y = av γ 1 (av (γ ^ p) r y) := by
  refine average_eq_of_pow_mul_eq_sum ?_
  have h1 := pow_mul_average_eq_sum γ 1 (av (γ ^ p) r y)
  rw [pow_one, pow_one] at h1
  rw [pow_succ' (p : Qp p) r, mul_assoc, mul_left_comm, h1, Finset.mul_sum, pow_succ' p r, sum_split]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_p (γ ^ a) r, ← map_mul, pow_mul_average_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← AlgEquiv.mul_apply, ← pow_mul, ← pow_add]

theorem fix_conj {K : Subgroup (Γ p)} {s : Γ p} (hs : ∀ k ∈ K, s⁻¹ * k * s ∈ K) {y : Qp p}
    (hy : ∀ g ∈ K, g y = y) : ∀ g ∈ K, g (s y) = s y := fun g hg => by
  have e : g * s = s * (s⁻¹ * g * s) := by group
  rw [← AlgEquiv.mul_apply, e, AlgEquiv.mul_apply, hy _ (hs g hg)]

theorem conj_mem_Hn (m : ℕ) (s k : Γ p) (hk : k ∈ CyclotomicLevelSubgroup₂ p m) : s⁻¹ * k * s ∈ CyclotomicLevelSubgroup₂ p m := by
  change ‖chi _ - 1‖ ≤ _
  rw [chi_mul, chi_mul, mul_right_comm, chi_inv_mul, one_mul]
  exact hk

theorem Hmm_conj {H : Subgroup (Γ p)} {s : Γ p} (hs : ∀ k ∈ H, s⁻¹ * k * s ∈ H) (m : ℕ) (k : Γ p)
    (hk : k ∈ Hmm H m) : s⁻¹ * k * s ∈ Hmm H m := ⟨hs k hk.1, conj_mem_Hn m s k hk.2⟩

theorem norm_average_le_of_cyclotomic {H : Subgroup (Γ p)} {m r : ℕ} {γ : Γ p} (hγ : IsTowerGenerator H m γ) {v : Qp p}
    (hv : ∀ g ∈ CyclotomicLevelSubgroup₂ p (m + r), g v = v) : ‖av γ r v‖ ≤ p * ‖v‖ := by
  have hm := hγ.two
  obtain ⟨T, h1, h2⟩ := avg_bound hγ.lt (m + r - 1)
  rw [show m + r - 1 + 1 = m + r by omega] at h2
  have hper : (γ ^ p ^ r) v = v := hv _ (hγ.pow_mem r).2
  have hfix : ∀ i : ℕ, ∀ g ∈ CyclotomicLevelSubgroup₂ p (m + r), g ((γ ^ i) v) = (γ ^ i) v := fun i =>
    fix_conj (fun k hk => conj_mem_Hn _ _ k hk) hv
  have h3 : ∀ i : ℕ, T ((γ ^ i) v) = T v := fun i => by
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, (h2 _ (hfix i)).1, ih]
  have h4 : av γ r v = T v := by
    have hg : γ (av γ r v) = av γ r v := by rw [average_comm_apply, average_apply_generator hper]
    rw [← h1 _ hg]
    have : T (av γ r v) = ((p ^ r : ℕ) : ℚ_[p])⁻¹ • ∑ i ∈ Finset.range (p ^ r), T ((γ ^ i) v) := by
      rw [av, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum]
      rfl
    rw [this]
    simp only [h3, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, inv_mul_cancel₀, one_smul]
    exact_mod_cast (pow_pos (Fact.out : p.Prime).pos r).ne'
  rw [h4]
  exact (h2 v hv).2

end GaloisAveraging
end
end PhiModuleTheory.T
end
section

open scoped Matrix
open PadicHodge

namespace PhiModuleTheory.T
variable (p : ℕ) [Fact p.Prime]
def ApproxInvariantsFiniteModPow : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (δ : Γ p), IsRepL H ρ →
  ∃ c : ℕ, ∀ k : ℕ, ∃ F : Finset (Fin n → ℂ_[p]), ∀ x : Fin n → ℂ_[p], (∀ i, ‖x i‖ ≤ 1) →
    (∀ g ∈ H, ∀ i, ‖(((ρ g).val.map (W.cI δ) *ᵥ fun l => σC g (x l)) - x) i‖ ≤ ‖(p : ℂ_[p])‖ ^ (k + c)) →
    ∃ f ∈ F, ∀ i, ‖x i - f i‖ ≤ ‖(p : ℂ_[p])‖ ^ k
end PhiModuleTheory.T
end
