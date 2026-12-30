import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.Defs

noncomputable section
namespace Automorphic.Fourth.Euler
open NumberField Finset
open Real (log)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {a b b' : Ideal (𝓞 F) → ℂ} {M M' : ℝ} {v : Place F} {p q q' r : ℕ → ℂ}

def HeckeSumDominatedCost (a b : Ideal (𝓞 F) → ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ ψ G, HasCompactSupport G → ∃ ℓ ≥ 0, ‖hsum b ψ G‖ ≤ M * ‖hsum a ψ fun x => G (x + ℓ)‖

theorem cost_eulerFactorBound_of_eq_mul (z : ℂ) (h : ∀ 𝔫 ≠ ⊥, b 𝔫 = z * a 𝔫) : HeckeSumDominatedCost a b ‖z‖ := ⟨norm_nonneg _, fun ψ G _ => ⟨0, le_rfl, by
  rw [← norm_mul, hsum, hsum, ← tsum_mul_left]
  refine (congrArg _ (tsum_congr fun 𝔫 => ?_)).le
  by_cases n : 𝔫 = ⊥ <;> simp [n, h, mul_assoc]⟩⟩

theorem HeckeSumDominatedCost.trans (h : HeckeSumDominatedCost a b M) (k : HeckeSumDominatedCost b b' M') : HeckeSumDominatedCost a b' (M' * M) := ⟨mul_nonneg k.1 h.1, fun ψ G c => by
  obtain ⟨ℓ, p, le⟩ := k.2 ψ G c
  obtain ⟨m, q, le'⟩ := h.2 ψ (fun x => G (x + ℓ)) (c.comp_homeomorph (.addRight ℓ))
  have := k.1
  exact ⟨m + ℓ, by positivity, by grw [le, le']; simp [mul_assoc, add_assoc]⟩⟩

theorem HeckeSumDominatedCost.mono (h : HeckeSumDominatedCost a b M) (le : M ≤ M') (e : ∀ 𝔫 ≠ ⊥, b' 𝔫 = b 𝔫) : HeckeSumDominatedCost a b' M' := ⟨h.1.trans le, fun ψ G c =>
  ((h.trans (cost_eulerFactorBound_of_eq_mul (b := b') 1 (by simpa))).2 ψ G c).imp fun _ k => ⟨k.1, by grw [k.2, le]; simp⟩⟩

theorem HeckeSumDominatedCost.add (h : HeckeSumDominatedCost a b M) (k : HeckeSumDominatedCost a b' M') : HeckeSumDominatedCost a (b + b') (M + M') := ⟨add_nonneg h.1 k.1, fun ψ G c => by
  obtain ⟨ℓ, p, le⟩ := h.2 ψ G c
  obtain ⟨m, q, le'⟩ := k.2 ψ G c
  obtain ⟨X, s⟩ := exists_ideals (F := F) c
  have e (b) : hsum b ψ G = _ := tsum_eq_sum (s := ideals F X) fun 𝔫 n => by
    by_cases z : 𝔫 = ⊥
    exacts [by simp [z], by simp [not_not.1 (mt (s 𝔫 z) n)]]
  rw [show hsum (b + b') ψ G = hsum b ψ G + hsum b' ψ G by simp [e, add_mul, sum_add_distrib]]
  have := h.1; have := k.1
  obtain t | t := le_total ‖hsum a ψ fun x => G (x + ℓ)‖ ‖hsum a ψ fun x => G (x + m)‖
  exacts [⟨m, q, by grw [norm_add_le, le, le', t, add_mul]⟩, ⟨ℓ, p, by grw [norm_add_le, le, le', t, add_mul]⟩]⟩

theorem cost_eulerFactorBound_of_dilate (v : Place F) (z : ∀ 𝔫, ¬v.asIdeal ∣ 𝔫 → b 𝔫 = 0) (e : ∀ 𝔫 ≠ ⊥, b (v.asIdeal * 𝔫) = a 𝔫) : HeckeSumDominatedCost a b 1 := by
  refine ⟨zero_le_one, fun ψ G _ => ⟨log (pnorm v), Real.log_natCast_nonneg _, ?_⟩⟩
  grw [← ψ.norm_le v.asIdeal]
  rw [← norm_mul, hsum, hsum, ← tsum_mul_left, ← (mul_right_injective₀ v.ne_bot).tsum_eq]
  · refine (congrArg _ (tsum_congr fun 𝔫 => ?_)).le
    by_cases n : 𝔫 = ⊥
    · simp [n]
    simp only [e _ n, map_mul, Nat.cast_mul, Real.log_mul (pnorm_pos v).ne' (absNorm_pos n).ne']
    rw [add_comm]; ring
  · intro 𝔫 n
    obtain ⟨𝔪, rfl⟩ : v.asIdeal ∣ 𝔫 := by by_contra d; simp [z _ d] at n
    exact ⟨𝔪, rfl⟩

def Local (v : Place F) (p q : ℕ → ℂ) (M : ℝ) : Prop := ∀ e : Ideal (𝓞 F) → ℂ, (∀ 𝔫 ≠ ⊥, e (v.asIdeal * 𝔫) = e 𝔫) →
  HeckeSumDominatedCost (fun 𝔫 => p (multiplicity v.asIdeal 𝔫) * e 𝔫) (fun 𝔫 => q (multiplicity v.asIdeal 𝔫) * e 𝔫) M

theorem Local.refl : Local v p p 1 := fun _ _ => norm_one (α := ℂ) ▸ cost_eulerFactorBound_of_eq_mul 1 (by simp)

theorem Local.mono (h : Local v p q M) (le : M ≤ M') (e : ∀ k, r k = q k) : Local v p r M' := fun _ i => (h _ i).mono le (by simp [e])

theorem Local.mul (h : Local v p q M) (z : ℂ) : Local v p (z * q ·) (‖z‖ * M) := fun _ i => (h _ i).trans (cost_eulerFactorBound_of_eq_mul z fun _ _ => mul_assoc ..)

theorem Local.add (h : Local v p q M) (k : Local v p q' M') : Local v p (fun k => q k + q' k) (M + M') :=
  fun _ i => ((h _ i).add (k _ i)).mono le_rfl fun _ _ => add_mul ..

theorem Local.shift (h : Local v p q M) (z : r 0 = 0) (s : ∀ k, r (k + 1) = q k) : Local v p r M := fun e i =>
  one_mul M ▸ (h _ i).trans (cost_eulerFactorBound_of_dilate v (fun _ d => by simp [mult_eq_zero d, z]) fun 𝔫 n => by
    rw [i _ n, mult_mul v v.ne_bot n, ← s, add_comm, ← mult_pow v 1, pow_one])

structure Bounded (v : Place F) (p : ℕ → ℂ) (R : ℝ) : Prop where
  zero : p 0 = 1
  one : 1 ≤ R
  le (k) : ‖p k‖ ≤ R ^ k
  shift (k) : Local v p (fun m => p (m + k)) (R ^ k)
  remove : Local v p (sym 0 0) R

theorem bounded_one : Bounded v (sym 0 0) 1 where
  zero := sym_zero
  one := le_rfl
  le k := by cases k <;> simp [-sym_zero_right, sym_zero_zero]
  shift k := (Local.refl.mul (0 ^ k)).mono (by cases k <;> simp) (by simp [pow_add, mul_comm])
  remove := .refl

theorem bounded_cubic (u : ℕ → ℂ) {A : ℂ} {R : ℝ} (le : 2 * ‖A‖ + 2 ≤ R) (u0 : u 0 = 0) (u1 : u 1 = 0) (u2 : u 2 = 1)
    (step : ∀ n, u (n + 3) = A * u (n + 2) + -A * u (n + 1) + u n) : Bounded v (fun m => u (m + 2)) R := by
  have one : 1 ≤ R := by linarith [norm_nonneg A]
  have l1 : Local v (fun m => u (m + 2)) (fun m => u (m + 1)) 1 := Local.refl.shift u1 fun _ => rfl
  have l0 := l1.shift u0 fun _ => rfl
  have all (n) : ‖u n‖ ≤ R ^ (n - 2) ∧ Local v (fun m => u (m + 2)) (fun m => u (m + n)) (R ^ (n - 2)) := by
    induction n using Nat.strong_induction_on with | _ n ih => ?_
    obtain _ | _ | _ | n := n
    · simpa [u0]
    · simpa [u1]
    · simpa [u2] using .refl
    have sum : ‖A‖ * R ^ (n + 2 - 2) + ‖-A‖ * R ^ (n + 1 - 2) + R ^ (n - 2) ≤ R ^ (n + 1) := by
      grw [pow_le_pow_right₀ one (by omega : n + 1 - 2 ≤ n), pow_le_pow_right₀ one (n.sub_le 2), Nat.add_sub_cancel, norm_neg, pow_succ]
      nlinarith [one_le_pow₀ (n := n) one]
    have ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := And.intro (ih (n + 2) (by simp)) (And.intro (ih (n + 1) (by omega)) (ih n (by omega)))
    exact ⟨le_trans (by grw [step, norm_add₃_le, norm_mul, norm_mul, a, b, c]) sum,
      (((a'.mul A).add (b'.mul (-A))).add c').mono sum fun m => step (m + n)⟩
  refine ⟨u2, one, fun k => (all (k + 2)).1, fun k => (all (k + 2)).2, ?_⟩
  refine (((Local.refl.add (l1.mul (-A))).add (l0.mul A)).add ((l0.shift (r := fun m => u (m - 1)) u0 fun _ => rfl).mul (-1))).mono
    (by simp; linarith) fun k => ?_
  cases k <;> simp [u0, u1, u2, step]
  ring

variable {c d : Place F → ℕ → ℂ} {R : Place F → ℝ} {𝔡 𝔨 𝔫 : Ideal (𝓞 F)}

theorem cost_eulerFactorBound_euler_modify_finset (one : ∀ v, c v 0 = 1) (h : ∀ v, Local v (c v) (d v) (R v)) (T : Finset (Place F)) :
    HeckeSumDominatedCost (euler c) (euler fun v => if v ∈ T then d v else c v) (∏ v ∈ T, R v) := by
  induction T using Finset.induction with
  | empty => simpa using cost_eulerFactorBound_of_eq_mul (a := euler c) (b := euler c) 1 (by simp)
  | insert v T o ih =>
    have split (T : Finset (Place F)) {𝔫} (n : 𝔫 ≠ ⊥) : _ = euler (fun v => if v ∈ T then d v else c v) 𝔫 := mul_finprod_cond_ne v <|
      (T ∪ primeFactors 𝔫).finite_toSet.subset fun w => not_imp_comm.1 <| by simp +contextual [mem_primeFactors n, mult_eq_zero, one]
    have := h v (fun 𝔫 => ∏ᶠ (w) (_ : w ≠ v), (if w ∈ T then d w else c w) (multiplicity w.asIdeal 𝔫)) fun 𝔫 n =>
      finprod_congr fun w => finprod_congr fun e => by rw [mult_mul w v.ne_bot n, mult_eq_zero (mt place_dvd_iff.1 e), zero_add]
    refine ((ih.mono le_rfl fun 𝔫 n => ?_).trans this).mono (prod_insert o).ge fun 𝔫 n => ?_ <;> rw [← split _ n] <;> simp +contextual [o]

def power (R : Place F → ℝ) (𝔫 : Ideal (𝓞 F)) : ℝ := ‖euler (fun v k => R v ^ k) 𝔫‖

theorem power_eq (p : ∀ v, 1 ≤ R v) (n : 𝔫 ≠ ⊥) {T} (s : primeFactors 𝔫 ⊆ T) : power R 𝔫 = ∏ v ∈ T, R v ^ multiplicity v.asIdeal 𝔫 := by
  rw [power, euler_eq_prod (by simp) fun _ d => s ((mem_primeFactors n).2 d)]
  simp [abs_of_pos (one_pos.trans_le (p _))]

theorem norm_le_power (h : ∀ v, Bounded v (c v) (R v)) (n : 𝔫 ≠ ⊥) : ‖euler c 𝔫‖ ≤ power R 𝔫 := by
  rw [power_eq (h · |>.one) n subset_rfl, euler_eq (h · |>.zero) n, norm_prod]
  gcongr with v; exact (h v).le _

theorem cost_eulerFactorBound_coprime_shift (h : ∀ v, Bounded v (c v) (R v)) (n : 𝔡 ≠ ⊥) (m : 𝔨 ≠ ⊥) :
    HeckeSumDominatedCost (euler c) (fun 𝔫 => if IsCoprime 𝔫 𝔨 then euler c (𝔡 * 𝔫) else 0) (power R 𝔡 * power R 𝔨) := by
  let d (v : Place F) (k) := if v.asIdeal ∣ 𝔨 ∧ k ≠ 0 then 0 else c v (k + multiplicity v.asIdeal 𝔡)
  have l (v) : Local v (c v) (d v) (R v ^ multiplicity v.asIdeal 𝔡 * R v ^ multiplicity v.asIdeal 𝔨) := by
    have one := (h v).one
    by_cases k : v.asIdeal ∣ 𝔨
    · refine ((h v).remove.mul (c v (multiplicity v.asIdeal 𝔡))).mono ?_ fun j => by cases j <;> simp [d, k]
      gcongr
      exacts [(h v).le _, le_self_pow₀ one (Nat.one_le_iff_ne_zero.1 ((finite_mult v m).le_multiplicity_of_pow_dvd (by rwa [pow_one])))]
    · exact ((h v).shift _).mono (le_mul_of_one_le_right (by positivity) (one_le_pow₀ one)) (by simp [d, k])
  refine (cost_eulerFactorBound_euler_modify_finset (h · |>.zero) l (primeFactors 𝔡 ∪ primeFactors 𝔨)).mono ?_ fun 𝔫 z => ?_
  · rw [prod_mul_distrib, power_eq (h · |>.one) n subset_union_left, power_eq (h · |>.one) m subset_union_right]
  split_ifs with k
  · refine finprod_congr fun v => ?_
    have : ¬(v.asIdeal ∣ 𝔨 ∧ multiplicity v.asIdeal 𝔫 ≠ 0) := fun ⟨a, b⟩ => b (mult_eq_zero (isCoprime_place.1 (k.symm.of_isCoprime_of_dvd_left a)))
    dsimp only; rw [mult_mul v n z, add_comm]
    split_ifs with t
    · simp only [d, this, ite_false]
    · rw [mult_eq_zero (𝔫 := 𝔡) fun e => t (mem_union_left _ ((mem_primeFactors n).2 e)), add_zero]
  obtain ⟨v, a, b⟩ : ∃ v ∈ primeFactors 𝔨, multiplicity v.asIdeal 𝔫 ≠ 0 := by
    contrapose! k
    rw [← prod_primeFactors m]
    exact .prod_right fun v e => (isCoprime_place.2 (by simpa using (finite_mult v z).not_pow_dvd_of_multiplicity_lt ((k v e).trans_lt one_pos))).symm.pow_right
  refine (finprod_eq_zero _ v (by simp [a, b, d, (mem_primeFactors m).1 a]) ?_).symm
  exact (primeFactors 𝔡 ∪ primeFactors 𝔨 ∪ primeFactors 𝔫).finite_toSet.subset fun w => not_imp_comm.1 <| by
    simp +contextual [mem_primeFactors z, mult_eq_zero, (h w).zero]

end Automorphic.Fourth.Euler
