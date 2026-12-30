import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.DivisorSwitching.DyadicTerms

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Switch

open NumberField Finset Filter Topology
open Real (log exp)
open scoped Classical ContDiff

variable {F : Type} [Field F] [NumberField F] {ε X Z Q U R : ℝ} {γ : F} {𝔨 : Ideal (𝓞 F)} {w : ℝ → ℂ} {k : Vec F → ℂ}

theorem sum_switch (k : 𝔨 ≠ ⊥) (𝔢) (f : ℝ → ℂ) (h : ∀ n > 0, f n ≠ 0 → n ≤ U ∧ 𝔨.absNorm / n ≤ Z) :
    ∑ 𝔮 ∈ ideals F U, (if 𝔢 * 𝔮 ∣ 𝔨 then f 𝔮.absNorm else 0) = ∑ 𝔥 ∈ ideals F Z, if 𝔢 ∣ 𝔥 ∧ 𝔥 ∣ 𝔨 then f (𝔨.absNorm / 𝔥.absNorm) else 0 := by
  have key {𝔮 𝔥} (e : 𝔨 = 𝔮 * 𝔥) : 𝔮 ≠ ⊥ ∧ 𝔥 ≠ ⊥ ∧ (𝔨.absNorm / 𝔥.absNorm : ℝ) = 𝔮.absNorm ∧ (𝔢 * 𝔮 ∣ 𝔨 ↔ 𝔢 ∣ 𝔥 ∧ 𝔥 ∣ 𝔨) := by
    obtain ⟨q, n⟩ : 𝔮 ≠ ⊥ ∧ 𝔥 ≠ ⊥ := by simpa [e] using k
    exact ⟨q, n, by simp [e, (absNorm_pos n).ne'], by simp [e, mul_comm 𝔢, mul_dvd_mul_iff_left q]⟩
  choose! c e using fun 𝔮 (d : 𝔢 * 𝔮 ∣ 𝔨) => dvd_of_mul_left_dvd d
  refine sum_bij_ne_zero (fun 𝔮 _ _ => c 𝔮) ?_ ?_ ?_ ?_ <;> simp only [ite_ne_right_iff, exists_prop]
  · rintro 𝔮 - ⟨d, n⟩
    obtain ⟨a, b, e, -⟩ := key ((e 𝔮 d).trans (mul_comm ..))
    exact mem_ideals.2 ⟨a, e ▸ (h _ (absNorm_pos b) n).2⟩
  · exact fun 𝔮 _ a 𝔯 _ b i => mul_right_cancel₀ (key (e 𝔮 a.1)).2.1 ((e 𝔮 a.1).symm.trans (i ▸ e 𝔯 b.1))
  · rintro 𝔥 - ⟨d, n⟩
    obtain ⟨𝔮, i⟩ := exists_eq_mul_left_of_dvd d.2
    obtain ⟨a, -, j, l⟩ := key i
    rw [j] at n
    exact ⟨𝔮, mem_ideals.2 ⟨a, (h _ (absNorm_pos a) n).1⟩, ⟨l.2 d, n⟩, mul_left_cancel₀ a ((e 𝔮 (l.2 d)).symm.trans i)⟩
  · exact fun 𝔮 _ a => by simp only [key (e 𝔮 a.1)]

def ring (b : ContDiffBump (0 : ℝ)) (z : ℝ) : ℝ := b z - b (2 * z)

def shell (b : ContDiffBump (0 : ℝ)) (w : ℝ → ℂ) (x : Vec F × ℝ) : ℂ := (∏ v, ring b (x.1 v) : ℝ) * w (∑ v, log (x.1 v) + x.2)

section

variable {b : ContDiffBump (0 : ℝ)} {z : ℝ}

theorem of_ring (h : ring b z ≠ 0) : b.rIn / 2 ≤ |z| ∧ |z| ≤ b.rOut := by
  have := abs_nonneg z
  constructor <;> contrapose! h
  · rw [ring, b.one_of_mem_closedBall (by simp; linarith), b.one_of_mem_closedBall (by simp; linarith), sub_self]
  · rw [ring, b.zero_of_le_dist (by simp; linarith), b.zero_of_le_dist (by simp; linarith), sub_self]

theorem sum_ring {m : ℕ} (l : |z| ≤ b.rIn) (h : b.rOut ≤ |z| * 2 ^ m) : ∑ j ∈ range m, ring b (z / 2⁻¹ ^ j) = 1 := by
  convert sum_range_sub' (fun j => b (z * 2 ^ j)) m using 2
  · simp only [ring, inv_pow, div_inv_eq_mul]; ring_nf
  rw [b.one_of_mem_closedBall (by simpa), b.zero_of_le_dist (by simpa), sub_zero]

theorem test_shell (h : IsTest w) (two : 2 ≤ b.rIn) : IsTest (shell (F := F) b w) := by
  have supp {x : Vec F × ℝ} (n : shell b w x ≠ 0) (v) := of_ring (prod_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul n)) v (mem_univ _))
  obtain ⟨R, one, s⟩ := exists_radius h.compact
  refine ⟨contDiff_iff_contDiffAt.2 fun x => ?_, .of_support_subset_isCompact
    ((isCompact_closedBall 0 b.rOut).prod (isCompact_closedBall 0 (R + ∑ _ : InfinitePlace F, b.rOut))) fun x n => ⟨?_, ?_⟩⟩
  · by_cases! z : ∀ v, x.1 v ≠ 0
    · have : ContDiff ℝ ∞ b := b.contDiff
      exact (Complex.ofRealCLM.contDiff.comp (contDiff_prod fun v _ => by unfold ring; fun_prop)).contDiffAt.mul (h.smooth.comp_contDiffAt _
        (.add (.sum fun v _ => .log (by fun_prop) (z v)) (by fun_prop)))
    obtain ⟨v, z⟩ := z
    have : ∀ᶠ y : Vec F × ℝ in 𝓝 x, |y.1 v| < 1 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp [z])
    exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (this.mono fun y l => not_not.1 fun n => by linarith [(supp n v).1])
  · exact mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonempty _).2 fun v => (supp n v).2)
  rw [mem_closedBall_zero_iff, ← add_sub_cancel_left (∑ v, log (x.1 v)) x.2]
  refine norm_sub_le_of_le (s _ (right_ne_zero_of_mul n)) (norm_sum_le_of_le _ fun v _ => ?_)
  obtain ⟨l, u⟩ := supp n v
  grw [← Real.log_abs, Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.log_le_self (abs_nonneg _), u]

theorem shell_eq [IsTotallyReal F] (n : γ ≠ 0) {η : Vec F} (h : ∀ v, 0 < η v) {r s : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) :
    shell b w (gap η γ, log r + log ((∏ v, η v) / s)) =
      (∏ v : InfinitePlace F, ring b (v (γ - 1) / η v) : ℝ) * w (log ((∏ v : InfinitePlace F, v (γ - 1)) * r / s)) := by
  have e (v) : |gap η γ v| = v (γ - 1) / η v := by rw [gap, abs_div, (sgn_cases n v).2, abs_of_pos (h v)]
  have even (z) : ring b |z| = ring b z := by obtain e | e := abs_choice z <;> simp [e, ring, b.neg]
  simp only [shell, ← e, even]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  have z (v) (m : v ∈ univ) : |gap η γ v| ≠ 0 := ((half_pos b.rIn_pos).trans_le (of_ring (prod_ne_zero_iff.1 (Complex.ofReal_ne_zero.1 z) v m)).1).ne'
  have p : 0 < ∏ v, η v := prod_pos fun v _ => h v
  simp only [← Real.log_abs (gap ..)]
  rw [← Real.log_prod z, ← Real.log_mul hr (by positivity), ← Real.log_mul (prod_ne_zero_iff.2 z) (by positivity)]
  simp only [e, prod_div_distrib]; field_simp

end

theorem exists_steps (p : 0 < ε) {n : ℕ} (z : n ≠ 0) : ∃ C : ℝ, ∀ Z > (0 : ℝ), ∃ m : ℕ, Z ≤ 2 ^ m ∧ m ^ n ≤ C * Z ^ ε := by
  obtain ⟨C, h⟩ := (tendsto_pow_const_div_const_pow_of_one_lt n (Real.one_lt_rpow one_lt_two p)).bddAbove_range
  replace h (m) := (div_le_iff₀ (by positivity)).1 (h ⟨m, rfl⟩)
  have : 0 ≤ C := by simpa [z] using h 0
  refine ⟨C * 2 ^ ε, fun Z pos => ?_⟩
  obtain l | l := le_total Z 1
  · exact ⟨0, by simpa, by simp [z]; positivity⟩
  obtain ⟨m, a, b⟩ := exists_nat_pow_near l one_lt_two
  exact ⟨m + 1, b.le, by grw [h, pow_succ', Real.rpow_pow_comm zero_le_two, a, mul_assoc]⟩

theorem exists_range (h : IsTest w) : ∃ E > 0, ∀ Q > 0, ∀ n > 0, w (log (n / Q)) ≠ 0 → Q / E ≤ n ∧ n ≤ E * Q := by
  obtain ⟨R, -, s⟩ := exists_radius h.compact
  refine ⟨exp R, by positivity, fun Q q n p z => ?_⟩
  obtain ⟨a, b⟩ := abs_le.1 (s _ z)
  rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ q, Real.exp_neg, inv_mul_eq_div] at a
  exact ⟨a, (div_le_iff₀ q).1 (Real.le_exp_of_log_le b)⟩

def off (S : Finset (Place F)) (w : ℝ → ℂ) (Q : ℝ) (f : Ideal (𝓞 F) → ℂ) (𝔮 : Ideal (𝓞 F)) : ℂ :=
  if 𝔮 ≠ ⊥ ∧ ∀ v ∈ S, ¬v.asIdeal ∣ 𝔮 then w (log (𝔮.absNorm / Q)) * f 𝔮 else 0

theorem off_zero (h : ∀ n > 0, w (log (n / Q)) ≠ 0 → n ≤ U) (S f) : ∀ 𝔮 ∉ ideals F U, off S w Q f 𝔮 = 0 := fun _ m =>
  ite_eq_right_iff.2 fun n => not_not.1 fun z => m (mem_ideals.2 ⟨n.1, h _ (absNorm_pos n.1) (left_ne_zero_of_mul z)⟩)

theorem off_insert (h : IsTest w) (q : 0 < Q) {S} {v : Place F} (n : v ∉ S) (f) :
    tsum (off (insert v S) w Q f) = tsum (off S w Q f) - tsum (off S (fun x => w (log v.asIdeal.absNorm + x)) Q fun 𝔮 => f (v.asIdeal * 𝔮)) := by
  obtain ⟨E, -, s⟩ := exists_range h
  have sum (S) : Summable _ := summable_of_ne_finset_zero (off_zero (fun n p z => (s Q q n p z).2) S f)
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← (sum _).tsum_sub (sum _)]
  refine .trans (tsum_congr fun 𝔮 => ?_) ((mul_right_injective₀ v.ne_bot).tsum_eq fun 𝔮 z => ?_)
  · by_cases z : 𝔮 = ⊥; simp [off, z]
    have : (∀ u ∈ S, ¬u.asIdeal ∣ v.asIdeal * 𝔮) ↔ ∀ u ∈ S, ¬u.asIdeal ∣ 𝔮 := forall₂_congr fun u m => by
      simp [u.prime.dvd_mul, ne_of_mem_of_not_mem m n]
    simp [off, z, v.ne_bot, this, mul_div_assoc, Real.log_mul (absNorm_pos v.ne_bot).ne' (div_pos (absNorm_pos z) q).ne']
  by_cases d : v.asIdeal ∣ 𝔮
  exacts [d.imp fun _ => .symm, by simp [off, d] at z]

theorem exists_covers (X R : ℝ) : ∃ Γ : Finset F, Covers X R Γ :=
  ⟨((ideals F X).finite_toSet.biUnion fun 𝔪 _ => (ideals F X).finite_toSet.biUnion fun _ n => finite_links (𝔮 := ⊤) (𝔪 := 𝔪) (mem_ideals.1 n).1 (exp R)).toFinset,
    fun _ m _ n _ γ l b => (Set.Finite.mem_toFinset _).2 <| Set.mem_biUnion m <| Set.mem_biUnion n
      ⟨(l.exists_ideal.choose_spec.2 _).2 (Ideal.dvd_iff_le.2 le_top), fun v => Real.le_exp_of_log_le (le_of_abs_le ((norm_le_pi_norm (logs γ) v).trans b))⟩⟩

variable [IsTotallyReal F]

theorem switch_term {B : ContDiffBump (0 : ℝ)} {E : ℝ} {m : ℕ} (q : 0 < Q) (e : 0 < E) (s : ∀ n > 0, w (log (n / Q)) ≠ 0 → Q / E ≤ n ∧ n ≤ U)
    (big : B.rOut ^ Fintype.card (InfinitePlace F) * E * X / Q ≤ Z) (steps : Z ≤ 2 ^ m) {𝔪 𝔫} (hm : 𝔪 ≠ ⊥) (hn : 𝔫 ∈ ideals F X)
    (small : ∀ v : InfinitePlace F, v (γ - 1) ≤ B.rIn) (a b 𝔢) :
    ∑ 𝔮 ∈ ideals F U, w (log (𝔮.absNorm / Q)) * (coef a b (𝔢 * 𝔮, 𝔪, 𝔫, γ) - coef a b (⊥, 𝔪, 𝔫, γ)) =
      ∑ j ∈ Fintype.piFinset fun _ => range m, ∑ 𝔥 ∈ ideals F ((∏ v, 2⁻¹ ^ j v) * Z), (if 𝔢 ∣ 𝔥 then 1 else 0) * coef a b (𝔥, 𝔪, 𝔫, γ) *
        shell B w (gap (2⁻¹ ^ j ·) γ, log 𝔫.absNorm + log ((∏ v, 2⁻¹ ^ j v) / (𝔥.absNorm * Q))) := by
  obtain ⟨hn, le⟩ := mem_ideals.1 hn
  by_cases! link : ∀ 𝔮, ¬Links 𝔮 𝔪 𝔫 γ; simp [coef, link]
  obtain ⟨_, link⟩ := link
  rw [sum_congr rfl fun j _ => sum_congr rfl fun 𝔥 h => congrArg _ (shell_eq (link.ne_zero hm) (fun _ => by positivity) (absNorm_pos hn).ne'
    (mul_pos (absNorm_pos (mem_ideals.1 h).1) q).ne')]
  by_cases one : γ = 1; simp [coef, one, ring]
  obtain ⟨𝔨, norm, dvd⟩ := link.exists_ideal
  replace norm := absNorm_scale norm
  simp only [IsTotallyReal.mult_eq, pow_one] at norm
  have pos (v : InfinitePlace F) : 0 < v (γ - 1) := InfinitePlace.pos_iff.2 (sub_ne_zero.2 one)
  have ne : 𝔨 ≠ ⊥ := fun z => (mul_pos (prod_pos fun v _ => pos v) (absNorm_pos hn)).ne (by simpa only [z, Ideal.absNorm_bot, Nat.cast_zero] using norm)
  have bound (η : Vec F) (h : ∀ v : InfinitePlace F, v (γ - 1) ≤ B.rOut * η v) (n) (l : Q / E ≤ n) : 𝔨.absNorm / n ≤ (∏ v, η v) * Z := by
    have : 0 < ∏ v, η v := prod_pos fun v _ => pos_of_mul_pos_right ((pos v).trans_le (h v)) B.rOut_pos.le
    have := B.rOut_pos
    grw [← l, norm, prod_le_prod₀ (fun v _ => (pos v).le) fun v _ => h v, ← big, prod_mul_distrib, prod_const, card_univ, le]
    field_simp; rfl
  simp only [coef, dvd, ← norm, ← div_div, show ¬⊥ ∣ 𝔨 from mt zero_dvd_iff.1 ne, ↓reduceIte, sub_zero]
  generalize a 𝔪 / _ * _ = c
  set D := ∑ 𝔮 ∈ ideals F U, if 𝔢 * 𝔮 ∣ 𝔨 then w (log (𝔮.absNorm / Q)) else 0 with hD
  trans ∑ j ∈ Fintype.piFinset fun _ => range m, c * ((∏ v : InfinitePlace F, ring B (v (γ - 1) / 2⁻¹ ^ j v) : ℝ) * D)
  · trans c * D
    · simp [hD, sum_mul, mul_comm c]
    by_cases z : D = 0; simp [z]
    obtain ⟨𝔮, mem, z⟩ := exists_ne_zero_of_sum_ne_zero z
    obtain ⟨d, z⟩ := ite_ne_right_iff.1 z
    rw [← mul_sum, ← sum_mul, ← Complex.ofReal_sum, ← prod_univ_sum _ fun (v : InfinitePlace F) j => ring B (v (γ - 1) / 2⁻¹ ^ j), prod_eq_one, Complex.ofReal_one, one_mul]
    refine fun v _ => sum_ring ((abs_of_pos (pos v)).trans_le (small v)) ?_
    have := bound (fun u => if u = v then v (γ - 1) / B.rOut else 1) (fun u => by
      split_ifs with e
      exacts [by rw [mul_div_cancel₀ _ B.rOut_pos.ne', e], by linarith [small u, B.rIn_lt_rOut]]) _
      ((s _ (absNorm_pos (mem_ideals.1 mem).1) z).1.trans (Automorphic.absNorm_le_of_dvd ne (dvd_of_mul_left_dvd d)))
    rw [div_self (absNorm_pos ne).ne', Fintype.prod_ite_eq', div_mul_eq_mul_div, one_le_div B.rOut_pos] at this
    grw [this, steps, abs_of_pos (pos v)]
  refine sum_congr rfl fun j _ => ?_
  by_cases z : ∏ v : InfinitePlace F, ring B (v (γ - 1) / 2⁻¹ ^ j v) = 0
  · rw [z]; simp
  rw [hD, sum_switch ne 𝔢 (fun n => w (log (n / Q))) fun n p h => ⟨(s n p h).2, bound (2⁻¹ ^ j ·) (fun v => (div_le_iff₀ (by positivity)).1
    (le_of_abs_le (of_ring (prod_ne_zero_iff.1 z v (mem_univ _))).2)) n (s n p h).1⟩, mul_sum, mul_sum]
  congr with 𝔥
  rw [ite_and]; split_ifs <;> ring

variable [HasHybrid F] [HasExpansion F] [HasSigned F]

def Bounded (k : Vec F → ℂ) (w : ℝ → ℂ) (S : Finset (Place F)) (N : ℕ) (ε : ℝ) : Prop := ∃ c > 0, ∃ C, ∀ Q > 0, ∀ X > 0, ∀ Z ≥ c * X / Q, ∀ {a b T},
  Means N Z X a b T → ∀ 𝔢, ‖tsum (off S w Q fun 𝔮 => pair k X a b (𝔢 * 𝔮) - pair k X a b ⊥)‖ ≤ C * ((Z ^ ε) ^ 3 * T)

theorem bounded_empty (hk : IsTest k) (hw : IsTest w) (p : 0 < ε) (l : ε ≤ 1) (N) : Bounded k w ∅ N ε := by
  obtain ⟨R, -, sk⟩ := exists_radius hk.compact
  obtain ⟨E, e, sw⟩ := exists_range hw
  let B : ContDiffBump (0 : ℝ) := ⟨exp R + 2, exp R + 3, by positivity, by linarith⟩
  obtain ⟨C, R', piece⟩ := piece hk (test_shell (b := B) hw (le_add_of_nonneg_left (Real.exp_nonneg R))) p l N
  obtain ⟨D, steps⟩ := exists_steps p (Fintype.card_ne_zero (α := InfinitePlace F))
  have := B.rOut_pos
  refine ⟨B.rOut ^ Fintype.card (InfinitePlace F) * E, by positivity, D * |C|, fun Q q X x Z big a b T means 𝔢 => ?_⟩
  have z : 0 < Z := lt_of_lt_of_le (by positivity) big
  have := means.nonneg
  obtain ⟨m, steps, few⟩ := steps Z z
  obtain ⟨Γ, cover⟩ := exists_covers (F := F) X (max R R')
  replace cover {r} (l : r ≤ max R R') : Covers X r Γ := fun _ m _ n _ γ i j => cover _ m _ n _ γ i (j.trans l)
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_sum_le_of_le (Fintype.piFinset fun _ => range m) fun j _ => piece Z z means (cover le_sup_right) (2⁻¹ ^ j ·)
    (fun _ => ⟨by positivity, pow_le_one₀ (by simp) (by norm_num)⟩) (fun 𝔥 => if 𝔢 ∣ 𝔥 then 1 else 0) (fun 𝔥 => log ((∏ v, 2⁻¹ ^ j v) / (𝔥.absNorm * Q)))
    fun _ => by split_ifs <;> simp).trans ?_)
  swap
  · grw [sum_const, Fintype.card_piFinset, prod_const, card_range, card_univ, nsmul_eq_mul, Nat.cast_pow]
    nth_grw 1 [le_abs_self C, few]; linarith
  have eq (𝔮) : pair k X a b 𝔮 = _ := (cover le_sup_left).pairBy (K := fun γ => k (logs γ)) (fun _ => sk _) a b 𝔮
  rw [tsum_eq_sum (off_zero (fun n p z => (sw Q q n p z).2) _ _)]
  unfold off
  rw [sum_ite_of_true fun 𝔮 m => by simp [(mem_ideals.1 m).1]]
  simp only [eq, ← sum_sub_distrib, mul_sum, terms, sum_product_right (ideals F (_ * Z))]
  rw [sum_comm, sum_comm (s := Fintype.piFinset _)]
  refine sum_congr rfl fun ⟨𝔪, 𝔫, γ⟩ mem => ?_
  simp only [mem_product] at mem ⊢
  by_cases n : k (logs γ) = 0; simp [n]
  simp only [← sub_mul, mul_comm (k _), ← mul_assoc, ← sum_mul]
  refine congrArg (· * _) (switch_term q e (sw Q q) big steps (mem_ideals.1 mem.1).1 mem.2.1 (fun v => ?_) a b 𝔢)
  have := Real.le_exp_of_log_le (le_of_abs_le ((norm_le_pi_norm (logs γ) v).trans (sk _ n)))
  grw [← v.norm_embedding_eq, map_sub, norm_sub_le, v.norm_embedding_eq, this]; simp [B]

theorem bounded (hk : IsTest k) (hw : IsTest w) (p : 0 < ε) (l : ε ≤ 1) (S N) : Bounded k w S N ε := by
  induction S using Finset.induction generalizing w with
  | empty => exact bounded_empty hk hw p l N
  | insert v S n ih =>
    obtain ⟨c, hc, C, h⟩ := ih hw
    obtain ⟨d, hd, D, g⟩ := ih (w := fun x => w (log v.asIdeal.absNorm + x)) ⟨hw.smooth.comp (by fun_prop), hw.compact.comp_homeomorph (.addLeft _)⟩
    refine ⟨max c d, by positivity, C + D, fun Q q X x Z big a b T means 𝔢 => ?_⟩
    simp only [off_insert hw q n, ← mul_assoc 𝔢, add_mul]
    exact norm_sub_le_of_le (h Q q X x Z (le_trans (by gcongr; simp) big) means _) (g Q q X x Z (le_trans (by gcongr; simp) big) means _)

instance : HasSwitch F where
  out {k w} S N hk hw ε p := by
    obtain ⟨c, hc, D, bound⟩ := bounded (ε := min (ε / 3) 1) hk hw (by positivity) (min_le_right ..) S N
    obtain ⟨c, one, le⟩ : ∃ d, 1 ≤ d ∧ c ≤ d := exists_ge_ge 1 c
    obtain ⟨C, large, big⟩ := exists_ge_ge c (|D| * c ^ ε * c ^ N)
    refine ⟨C, by linarith, fun Q q X x a b M h 𝔢 => ?_⟩
    have pos : ∀ 𝔡 ∈ ideals F (C * X / Q), ∀ 𝔵 ∈ ideals F (C * X / Q / 𝔡.absNorm), 0 ≤ M 𝔡 𝔵 := fun 𝔡 d 𝔵 m => by
      simpa using nonneg_of_mul_nonneg_left ((h 𝔡 d 𝔵 m 1 le_rfl 0).trans' (by unfold total; positivity)) (by positivity)
    have sub : ideals F (c * X / Q) ⊆ ideals F (C * X / Q) := Automorphic.ideals_mono (by gcongr)
    have sub' (n : ℕ) : ideals F (c * X / Q / n) ⊆ ideals F (C * X / Q / n) := Automorphic.ideals_mono (by gcongr)
    set T := ∑ 𝔡 ∈ ideals F (C * X / Q), ∑ 𝔵 ∈ ideals F (C * X / Q / 𝔡.absNorm), M 𝔡 𝔵 / (𝔡.absNorm * 𝔵.absNorm)
    have means : Means N (c * X / Q) X a b (c ^ N * T) := by
      refine ⟨fun 𝔡 𝔵 => c ^ N * M 𝔡 𝔵, ?_, fun 𝔡 d 𝔵 m => ?_⟩
      · simp only [mul_div_assoc (c ^ N), ← mul_sum]
        gcongr _ * ?_
        exact (sum_le_sum fun 𝔡 d => sum_le_sum_of_subset_of_nonneg (sub' _) fun 𝔵 m _ => div_nonneg (pos 𝔡 (sub d) 𝔵 m) (by positivity)).trans
          (sum_le_sum_of_subset_of_nonneg sub fun 𝔡 d _ => sum_nonneg fun 𝔵 m => div_nonneg (pos 𝔡 d 𝔵 m) (by positivity))
      have := pos 𝔡 (sub d) 𝔵 (sub' _ m)
      refine ⟨by positivity, fun u Y y => ?_⟩
      grw [h 𝔡 (sub d) 𝔵 (sub' _ m) Y y u, show 1 + 𝔡.absNorm * 𝔵.absNorm * Y * Q / X ≤ c * (1 + 𝔡.absNorm * 𝔵.absNorm / (c * X / Q) * Y) by
        field_simp; nlinarith]
      simp only [mul_pow]; linarith
    have : 0 ≤ T := nonneg_of_mul_nonneg_right means.nonneg (by positivity)
    refine (bound Q (by positivity) X (by positivity) _ (by gcongr) means 𝔢).trans ?_
    grw [le_abs_self D, div_le_self (by positivity) q, Real.rpow_le_rpow_of_exponent_le (one_le_mul_of_one_le_of_one_le one x) (min_le_left ..), ← big]
    rw [← Real.rpow_mul_natCast (by positivity), Real.mul_rpow (by positivity) (by positivity)]
    simp only [Nat.cast_ofNat, div_mul_cancel₀ ε three_ne_zero]; linarith

end SteinbergRankThree.Analysis.Sieve.Switch
