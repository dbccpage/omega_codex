import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.NormalCoordinates

noncomputable section
namespace SteinbergForms.Abelian.Formal
open PowerSeries Filter Topology
set_option linter.unusedSectionVars false

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] {g h u : K⟦X⟧}

structure Solves (g u : K⟦X⟧) : Prop where
  one : constantCoeff u = 1
  eq (n : ℕ) : n * coeff n u = coeff n (g * u)

theorem coeff_euler (u : K⟦X⟧) (n) : coeff n (X * derivative u) = n * coeff n u := by cases n <;> simp [coeff_derivative, mul_comm]

theorem Solves.succ (s : Solves g u) (n) : coeff (n + 1) u = (∑ a ∈ Finset.HasAntidiagonal.antidiagonal n, coeff (a.1 + 1) g * coeff a.2 u) / (n + 1 : ℕ) := by
  have z : constantCoeff g = 0 := by simpa [s.one] using (s.eq 0).symm
  rw [eq_div_iff (Nat.cast_ne_zero.2 n.succ_ne_zero), mul_comm, s.eq, coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp [z]

theorem solves_exp {f : K⟦X⟧} (z : constantCoeff f = 0) (e : ∀ n : ℕ, n * coeff n f = coeff n g) : Solves g ((exp K).subst f) := by
  obtain rfl : X * derivative f = g := by ext; rw [coeff_euler, e]
  refine ⟨?_, fun n => ?_⟩
  · have := Germ.constantCoeff_pull ⟨fun _ : Unit => f, fun _ => z⟩ (exp K)
    rw [Germ.pull_eq] at this; exact this.trans constantCoeff_exp
  · rw [← coeff_euler, derivative_subst (.of_constantCoeff_zero' z), derivative_exp]; congr 1; ring

def Ghost (g : K⟦X⟧) : Prop := ∃ u, Solves g u ∧ ∀ n, ‖coeff n u‖ ≤ 1

theorem Solves.norm_le (s : Solves g u) {x : ℕ → K⟦X⟧} (a : ∀ m, Ghost (x m)) (t : ∀ n, Tendsto (fun m => coeff n (x m)) atTop (𝓝 (coeff n g))) (n) :
    ‖coeff n u‖ ≤ 1 := by
  choose w a b using a
  refine le_of_tendsto' (x := atTop) (Tendsto.norm ?_) (b · n)
  induction n using Nat.strong_induction_on with | _ n ih
  obtain _ | n := n
  · simp [s.one, (a _).one]
  · simp only [s.succ, (a _).succ]
    exact (tendsto_finsetSum _ fun j m => (t _).mul (ih _ (by simp at m; omega))).div_const _

theorem ghost_of_tendsto {x : ℕ → K⟦X⟧} (a : ∀ m, Ghost (x m)) (t : ∀ n, Tendsto (fun m => coeff n (x m)) atTop (𝓝 (coeff n g))) : Ghost g := by
  have z m : coeff 0 (x m) = 0 := let ⟨_, s, _⟩ := a m; by simpa [s.one] using (s.eq 0).symm
  replace z : 0 = coeff 0 g := by simpa only [z, tendsto_const_nhds_iff] using t 0
  have s := solves_exp (g := g) (f := mk fun n => coeff n g / n) (by simp) fun n => by
    rw [coeff_mk, mul_div_cancel_of_imp' fun e => by rw [Nat.cast_eq_zero.1 e, ← z]]
  exact ⟨_, s, s.norm_le a t⟩

theorem ghost_zero : Ghost (0 : K⟦X⟧) := ⟨1, ⟨by simp, by simp +contextual⟩, fun n => by cases n <;> simp⟩

theorem Ghost.add (a : Ghost g) (b : Ghost h) : Ghost (g + h) := by
  obtain ⟨u, ⟨a, e⟩, k⟩ := a; obtain ⟨w, ⟨b, f⟩, l⟩ := b
  simp only [← coeff_euler, ← PowerSeries.ext_iff] at e f
  refine ⟨u * w, ⟨by simp [a, b], fun n => ?_⟩, fun n => ?_⟩
  · rw [← coeff_euler]; congr 1; simp; linear_combination w * e + u * f
  · rw [coeff_mul]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun _ _ => (norm_mul_le_of_le (k _) (l _)).trans_eq (one_mul _)

theorem Ghost.nsmul (a : Ghost g) (k : ℕ) : Ghost (k • g) := by
  induction k with
  | zero => simpa using ghost_zero
  | succ k b => rw [succ_nsmul]; exact b.add a

theorem Ghost.expand (a : Ghost g) {q : ℕ} (z : q ≠ 0) : Ghost ((q : K) • expand q z g) := by
  obtain ⟨u, s, k⟩ := a
  refine ⟨u.expand q z, ⟨by simp [s.one], fun n => ?_⟩, fun n => by rw [coeff_expand]; split_ifs <;> simp [k]⟩
  rw [smul_mul_assoc, ← map_mul, coeff_smul, coeff_expand, coeff_expand, ← s.eq]
  obtain ⟨n, rfl⟩ | d := em (q ∣ n) <;> simp [*, mul_assoc]

theorem ghost_pow {p : ℕ} [o : Fact p.Prime] (l : ‖(p : K)‖ < 1) {c : K} (b : ‖c‖ ≤ 1) : Ghost (typical p (fun j => c ^ p ^ j) ()) := by
  have a (m : ℕ) : Ghost (mk fun n => if n ≠ 0 ∧ ∀ q < m, q.Prime → q ∣ n → q = p then c ^ n else 0) := by
    induction m generalizing c with
    | zero =>
      refine ⟨mk (c ^ ·), ⟨by simp, ?_⟩, fun n => by simpa using pow_le_one₀ (norm_nonneg c) b⟩
      rintro (_ | n); · simp
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.sum_congr rfl (g := fun _ => c ^ (n + 1)) fun a m => by
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 m]; simp; ring]
      simp
    | succ q a =>
      simp only [Nat.forall_lt_succ_right]
      by_cases! r : q.Prime → q = p
      · convert a b using 5; tauto
      obtain ⟨r, n⟩ := r
      choose k e using fun m => Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq ((Nat.ModEq.pow_totient ((Nat.coprime_primes o.1 r).2 n.symm)).pow m))
      have t : Tendsto (fun m => (k m * q : K)) atTop (𝓝 (0 - 1)) :=
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : K) ^ q.totient) (by
          simpa using pow_lt_one₀ (norm_nonneg _) l (by simpa using r.ne_zero))).sub_const 1).congr fun m => by
            rw [mul_comm, ← Nat.cast_mul, ← e]; simp [Nat.cast_sub (NeZero.one_le (n := (p ^ q.totient) ^ m))]
      refine ghost_of_tendsto (fun m => (a b).add (((a (c := c ^ q) (by simpa using pow_le_one₀ (norm_nonneg c) b)).expand r.ne_zero).nsmul (k m))) fun d => ?_
      simp only [map_add, map_nsmul, coeff_smul, coeff_expand, coeff_mk]
      simp only [nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
      convert (t.mul_const _).const_add _ using 2
      obtain ⟨d, rfl⟩ | z := em (q ∣ d)
      · have : (∀ s < q, s.Prime → s ∣ q * d → s = p) ↔ ∀ s < q, s.Prime → s ∣ d → s = p :=
          forall₃_congr fun s l k => by simp [k.dvd_mul, Nat.prime_dvd_prime_iff_eq k r, l.ne]
        simp only [this]; simp [r, n, r.ne_zero, pow_mul, ite_add_ite]
      · simp [z]
  refine ghost_of_tendsto a fun n => tendsto_nhds_of_eventually_eq ((eventually_gt_atTop n).mono fun m l => ?_)
  rw [coeff_mk]
  obtain ⟨j, rfl⟩ | z := em (∃ j, p ^ j = n)
  · exact (ite_eq_left ⟨NeZero.ne _, fun q _ r => Nat.prime_eq_prime_of_dvd_pow r o.1⟩).trans (coeff_typical (c := fun j => c ^ p ^ j) j).symm
  · exact (ite_eq_right fun h => z ⟨_, (Nat.eq_prime_pow_of_unique_prime_dvd h.1 fun r d => h.2 _ ((Nat.le_of_dvd h.1.bot_lt d).trans_lt l) r d).symm⟩).trans
      (coeff_typical_eq_zero (by simpa [Finsupp.unique_single_eq_iff] using z)).symm

end SteinbergForms.Abelian.Formal
