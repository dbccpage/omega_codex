import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Glued
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.BoundedHeightCongruence
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Hypersurface
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Gluing.Points
open Real Finset Filter

variable {I : Index} {e m : ℕ} {P Q : I → Finset ℕ}

theorem many_subset (h : ManyPrimes I P) (sub : ∀ i, Q i ⊆ P i) {ν : I → ℝ} (hν : I.Negligible ν)
    (le : ∀ᶠ i in I.𝒰, (P i).card ≤ ν i * ((Q i).card + 1)) : ManyPrimes I Q := by
  refine ⟨fun i p hp => h.prime i p (sub i hp), h.le.imp fun C h => h.mono fun i h p hp => h p (sub i hp), ?_⟩
  obtain ⟨ε, ε0, many⟩ := h.many
  refine ((Index.not_sizeLE (I := I) (a := 0) (m := fun i => (Q i).card)).1 fun n => ?_).imp fun _ => .imp_right fun h => h.mono fun _ h => by simpa using h.le
  obtain ⟨i, a, b, c⟩ := (many.and (le.and (Index.SizeLE.eventually_lt (hν.mul (n.add (.const 1))) ε0))).exists
  exact (a.trans (b.trans (le_abs_self _))).not_gt c

def Works (X : I → Set (Fin m → Qbar)) (P : I → Finset ℕ) (y : I → ℕ → Fin m → ℤ) : Prop :=
  ∀ b : I → ℕ, (∀ i, b i ≠ 0) → I.Negligible (fun i => log (b i)) → ∃ ε > 0, ∃ ν, I.Negligible ν ∧ (∀ i, 2 ≤ ν i) ∧
    ∀ᶠ i in I.𝒰, Nonempty (Glued (X i) (P i) (y i) (b i) (ν i) (exp (ε * I.U i)))

theorem Works.univ {X : I → Set (Fin m → Qbar)} {y} (h : Works X P y) : Works (fun _ => .univ) P y := fun b p q =>
  let ⟨ε, ε0, ν, hν, two, h⟩ := h b p q
  ⟨ε, ε0, ν, hν, two, h.mono fun _ => .map (·.mono (Set.subset_univ _) le_rfl)⟩

theorem works_of_cover (ih : ∀ (P : I → _) y, ManyPrimes I P → Works (m := e) (fun _ => .univ) P y)
    {R : I → Set (MvPolynomial (Fin m) ℤ)} {ξ : I → Fin e → _} {n c : I → ℕ} (C : ∀ i, Cover (R i) (ξ i) (n i) (c i))
    (hn : I.Negligible fun i => n i) (hc : I.Negligible fun i => log (c i)) (hP : ManyPrimes I P) {y : I → ℕ → Fin m → ℤ}
    (hy : ∀ i, ∀ p ∈ P i, ∀ f ∈ R i, (p : ℤ) ∣ MvPolynomial.eval (y i p) f) : Works (fun i => zs (R i)) P y := by
  intro b b0 hb
  have many := many_subset (Q := fun i => {p ∈ P i | ¬ p ∣ c i}) hP (fun _ => filter_subset ..)
    ((Index.SizeLE.const_mul hc 2).add (.const 1)) <| .of_forall fun i => by
      have a : (#{p ∈ P i | p ∣ c i} : ℝ) ≤ (c i).primeFactors.card := Nat.cast_le.2 <| card_le_card fun p h =>
        Nat.mem_primeFactors.2 ⟨hP.prime i p (mem_filter.1 h).1, (mem_filter.1 h).2, (C i).b_ne⟩
      have b := (card_nsmul_le_sum (c i).primeFactors (fun p => log p) 2⁻¹ fun p h => by
        linarith [log_two_gt_d9, log_le_log (y := p) two_pos (mod_cast (Nat.prime_of_mem_primeFactors h).two_le)]).trans
        (sum_log_primeFactors (C i).b_ne)
      rw [← card_filter_add_card_filter_not (s := P i) (· ∣ c i), Nat.cast_add]
      rw [nsmul_eq_mul] at b
      linarith [show 0 ≤ log (c i) * #{p ∈ P i | ¬ p ∣ c i} by positivity]
  obtain ⟨ε, ε0, ν, hν, two, h⟩ := ih _ (fun i p k => MvPolynomial.eval (y i p) (ξ i k)) many (fun i => b i * c i)
    (fun i => mul_ne_zero (b0 i) (C i).b_ne) ((hb.add hc).cast (fun i => by simp [log_mul, b0, (C i).b_ne]) le_rfl)
  have one (r : ℝ) : I.Negligible fun _ => r := .const r
  refine ⟨ε, ε0, _, hν.mul (((one 1).add (hn.mul (one e))).add (hn.mul ((one 1).add ((one m).mul (hν.add hn))))), fun i => ?_,
    h.mono fun i ⟨g⟩ => ((C i).glued g (two i) (exp_pos _) fun p hp => ?_).map (·.mono le_rfl (filter_subset ..))⟩
  · have := two i
    exact this.trans (le_mul_of_one_le_right (by positivity) (by rw [add_assoc]; exact le_add_of_nonneg_right (by positivity)))
  · obtain ⟨a, b⟩ := mem_filter.1 hp
    exact ⟨hP.prime i p a, b, hy i p a⟩

theorem exists_alpha (b : ℕ) (hb : b ≠ 0) : ∃ α : ℕ, α.Prime ∧ ¬ α ∣ b ∧ log α ≤ log 2 + log b := by
  obtain ⟨α, h, lt, le⟩ := Nat.exists_prime_lt_and_le_two_mul b hb
  refine ⟨α, h, Nat.not_dvd_of_pos_of_lt hb.bot_lt lt, ?_⟩
  rw [← log_mul (by simp) (by simpa)]
  exact log_le_log (mod_cast h.pos) (mod_cast le)

theorem works_univ (e : ℕ) : ∀ (P : I → _) y, ManyPrimes I P → Works (m := e) (fun _ => .univ) P y := by
  have one (r : ℝ) : I.Negligible fun _ => r := .const r
  induction e with
  | zero =>
    intro P y hP b b0 hb
    obtain ⟨ε, ε0, many⟩ := hP.many
    refine ⟨ε, ε0, _, (one 2).max hb, fun _ => le_max_left .., many.mono fun i h => ?_⟩
    obtain ⟨α, pr, nd, -⟩ := exists_alpha _ (b0 i)
    exact ⟨P i, le_rfl, card_pos.1 (mod_cast (exp_pos _).trans_le h), b i, b0 i, dvd_rfl, le_max_right .., α, pr, nd, {0}, {0},
      cycle_zero _, cycle_zero _, by rw [sz_zero, mul_one]; exact h.trans (le_mul_of_one_le_left (by simp) (by simp)),
      sz_zero.trans_le (by simp), by simp [Close], by simp [Close]⟩
  | succ e ih =>
    intro P y hP
    classical
    have ex (i) : ∃ (d : ℕ) (f : MvPolynomial (Fin (e + 1)) ℤ), f ≠ 0 ∧ f.totalDegree ≤ d ∧ l1 f ≤ 2 ^ d ∧ ∀ p ∈ P i, f ∈ mx p (y i p) :=
      ⟨∏ p ∈ P i, p, .C (∏ p ∈ P i, p : ℕ),
        MvPolynomial.C_ne_zero.2 (Nat.cast_ne_zero.2 (prod_ne_zero_iff.2 fun p h => (hP.prime i p h).ne_zero)),
        by rw [MvPolynomial.totalDegree_C]; simp, (l1_monomial _ _).trans_le Nat.lt_two_pow_self.le,
        fun p h => by rw [mem_maximalIdeal_iff_dvd_eval, MvPolynomial.eval_C]; exact Int.natCast_dvd_natCast.2 (dvd_prod_of_mem _ h)⟩
    by_cases small : I.Negligible fun i => Nat.find (ex i)
    · choose f f0 dg lf zero using fun i => Nat.find_spec (ex i)
      choose ξ c le C using fun i => cover_hypersurface (f0 i) (dg i) (lf i) (by positivity)
      have hN : I.Negligible fun i => ((Nat.find (ex i) + 1) ^ (e + 1) : ℕ) := by
        simpa using Index.Negligible.pow (small.add (one 1)) (e + 1)
      refine Works.univ <| works_of_cover ih C (by simpa using hN.mul hN) ?_ hP fun i p h _ e => e ▸ mem_maximalIdeal_iff_dvd_eval.1 (zero i p h)
      refine (Index.Negligible.mul ((one 1).add (Index.Negligible.mul ((small.add hN).add (small.add hN)) hN)) (one (log 2))).of_le
        (.of_forall fun i => ?_)
      have c0 := (C i).b_ne
      replace le := le i
      generalize (Nat.find (ex i) + 1) ^ (e + 1) = N at le ⊢
      generalize Nat.find (ex i) = d at le ⊢
      replace le : c i ≤ 2 ^ (1 + (d + N + (d + N)) * N) := le.trans <| by
        simp only [pow_add, pow_mul, pow_one]; gcongr; exact Nat.lt_two_pow_self.le
      rw [abs_of_nonneg (log_natCast_nonneg _)]
      exact (log_le_log (by positivity) (Nat.cast_le.2 le)).trans (by simp)
    intro b b0 hb
    obtain ⟨ε, ε0, big⟩ := Index.not_sizeLE.1 small
    obtain ⟨C, hC⟩ := exists_glued e
    obtain ⟨A, hA⟩ := hP.le
    let t (i) := ⌈exp (ε / 5 * I.U i)⌉₊
    have ht : I.SizeLE (fun i => t i) (ε / 5) := ((Index.SizeLE.exp _).add ((one 1).mono (by positivity))).of_le <|
      .of_forall fun i => by simpa using (Nat.ceil_lt_add_one (exp_nonneg _)).le
    have room {f : I → ℝ} (h : I.Negligible f) : ∀ᶠ i in I.𝒰, ∀ p : ℕ, log p ≤ f i → p ≤ 2 ^ t i :=
      (h.mul (one (log 2)⁻¹) (ε / 5) (by positivity)).mono fun i h p le => by
        have := (mul_inv_le_iff₀ (by positivity)).1 (((le_abs_self _).trans h).trans (Nat.le_ceil _))
        exact_mod_cast le_pow_of_log_le two_pos (le.trans this)
    refine ⟨ε / 5, by positivity, _, (one 2).max ((one C).max hb), fun _ => le_max_left .., ?_⟩
    filter_upwards [big, hA, room ((one (log 2)).add hb), room ((one A).mul I.hasSize_U.sizeLE),
      (ht.pow 4).const_mul (2 * e + 4) ε (by push_cast; linarith)] with i big hA r₁ r₂ lt
    obtain ⟨α, pr, nd, le⟩ := exists_alpha _ (b0 i)
    refine (hC (t := t i) (P := (P i).erase α) (y i) (Nat.ceil_pos.2 (exp_pos _)) (Nat.le_ceil _) (by simp) (b0 i) (by simp) pr nd (r₁ α le)
      (fun p hp => ?_) fun u u0 du lu => ?_).map (·.mono le_rfl (erase_subset ..))
    · obtain ⟨ne, hp⟩ := mem_erase.1 hp
      have q := hP.prime i p hp
      exact ⟨q, r₂ p ((log_le_iff_le_exp (mod_cast q.pos)).2 (hA p hp)), by rwa [Nat.prime_dvd_prime_iff_eq q pr]⟩
    · by_contra! zero
      have t4 : t i ≤ t i ^ 4 := Nat.le_self_pow (by simp) _
      refine Nat.find_min (ex i) (m := (2 * e + 4) * t i ^ 4) (by
        have := ((le_abs_self _).trans lt).trans_lt big
        rw [Nat.abs_cast] at this; exact_mod_cast this) ⟨.C (α : ℤ) * u, by simp [u0, pr.ne_zero], ?_, ?_, fun p hp => ?_⟩
      · grw [MvPolynomial.totalDegree_mul, MvPolynomial.totalDegree_C, du, zero_add]; gcongr; simp
      · grw [l1_mul, ← MvPolynomial.monomial_zero', l1_monomial, Int.natAbs_natCast, r₁ α le, lu, ← pow_add]
        exact Nat.pow_le_pow_right two_pos (by linarith)
      · by_cases eq : p = α
        · simp [mem_maximalIdeal_iff_dvd_eval, eq]
        · exact Ideal.mul_mem_left _ _ (zero p (mem_erase.2 ⟨eq, hp⟩))

instance : PointsThroughPrimes where
  out {m} J p₀ I P y hP hy := by
    classical
    obtain ⟨ι, _, R, sub, cov, all⟩ := exists_components J
    let Q (j i) := {p ∈ P i | ∀ f ∈ R j, ((p : ℕ) : ℤ) ∣ MvPolynomial.eval (y i p) f}
    have one (r : ℝ) : I.Negligible fun _ => r := .const r
    obtain ⟨j, hj⟩ : ∃ j, ∀ᶠ i in I.𝒰, (P i).card ≤ (Fintype.card ι : ℝ) * ((Q j i).card + 1) := by
      obtain ⟨ε, -, many⟩ := hP.many
      rw [← Ultrafilter.eventually_exists_iff]
      filter_upwards [hy, many] with i hy many
      have mem (p) (hp : p ∈ P i) : ∃ j, p ∈ Q j i := by
        obtain ⟨v, rfl, x, hx, cl⟩ := hy p hp
        have hv := hP.prime i _ hp
        obtain ⟨Δ, le, Δ0⟩ : ∃ Δ, (∀ k, v.abs (x k - y i v.p k) < exp (-Δ)) ∧ 0 < Δ :=
          (((eventually_all.2 fun k => ((continuous_exp.comp continuous_neg).tendsto' 0 1 (by simp)).eventually_const_lt
            (cl k)).filter_mono (nhdsWithin_le_nhds (s := .Ioi 0))).and self_mem_nhdsWithin).exists
        refine (all x hx).imp fun j on => mem_filter.2 ⟨hp, fun f hf => (AlgebraicPrime.abs_intCast_lt_iff hv _).1 ?_⟩
        have := abs_aeval_sub_le hv (close_of hv Δ0.le (fun k => AlgebraicPrime.abs_intCast_le hv (y i v.p k))
          fun k => (v.abs.map_sub _ _).trans_le (le k).le) f
        rw [on f hf, sub_zero, aeval_int] at this
        exact this.trans_lt (by simpa)
      obtain ⟨p, hp⟩ := card_pos.1 (mod_cast (exp_pos _).trans_le many : 0 < (P i).card)
      have := (mem p hp).nonempty
      obtain ⟨j, top⟩ := Finite.exists_max fun j => (Q j i).card
      refine ⟨j, mod_cast (card_le_card (t := univ.biUnion (Q · i)) fun p hp => by simpa using mem p hp).trans ?_⟩
      exact card_biUnion_le_card_mul _ _ _ fun j _ => (top j).trans (Nat.le_succ _)
    obtain ⟨e, ξ, n, c, C⟩ := cov j
    obtain ⟨ε, ε0, ν, hν, two, h⟩ := works_of_cover (works_univ e) (fun _ => C) (one _) (one _)
      (many_subset (Q := Q j) hP (fun _ => filter_subset ..) (one _) hj) (y := y) (fun i p h => (mem_filter.1 h).2)
      (fun _ => p₀.factorial) (fun _ => by positivity) (one _)
    have neg : I.Negligible fun i => (1 + m * ν i) * ν i := .mul ((one 1).add ((one m).mul hν)) hν
    have ge (i) : ν i ≤ (1 + m * ν i) * ν i := by
      have := two i; exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
    refine ⟨ε / 2, by positivity, _, neg.max (hν.add (hν.mul (hν.mul ((one m).mul (((one 2).mul hν).add (one 1)))))),
      fun i => le_max_of_le_left (by linarith [two i, ge i]), ?_⟩
    filter_upwards [h, neg (ε / 2) (by positivity)] with i ⟨g⟩ le
    replace le := (le_abs_self _).trans le
    have ν2 := two i
    have sq : exp (ε * I.U i) = exp (ε / 2 * I.U i) * exp (ε / 2 * I.U i) := by rw [← exp_add]; ring_nf
    obtain ⟨S, hS, good⟩ := g.cycle₀.unramified g.ne g.log_le g.small
    refine ⟨g.Q, g.subset.trans (filter_subset ..), g.nonempty, g.Z, g.Z₀, fun z h => sub j (g.cycle.mem z h),
      fun z h => sub j (g.cycle₀.mem z h), g.cycle.stable, g.cycle₀.stable, ?_, le_max_of_le_left ?_,
      fun v hv => (g.near v hv).imp fun _ => .imp_right (close_mono · (inv_anti₀ (by positivity) (le_max_of_le_left (ge i)))),
      g.α, g.prime, le_of_not_ge fun h => g.not_dvd ((Nat.dvd_factorial g.prime.pos h).trans g.dvd),
      fun v hv z hz => (g.deep v hv z hz).imp fun _ => .imp_right (close_mono · ?_), S, le_max_of_le_right hS, good⟩
    · have := sz_nonneg g.Z
      refine le_of_mul_le_mul_left ?_ (exp_pos (ε / 2 * I.U i))
      grw [← mul_assoc, ← sq, g.cycle.sum_height g.ne, g.log_le, mul_left_comm, g.gain, ← mul_assoc, le]
    · have := sz_nonneg g.Z₀
      grw [g.cycle₀.sum_height g.ne, g.log_le, g.small]
    · rw [le_div_iff₀ (by positivity), sq]; gcongr; exact (ge i).trans le

end ShtukaTheory.Gluing.Points
