import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Nonvanishing.Main
import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.Main
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Main
import Gln.GaussianModel.RankTwo.Automorphic.Primes.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Reflection.Main
import Gln.GaussianModel.RankTwo.Automorphic.WiltonBound.Main

namespace Automorphic
open Filter Topology Finset ComplexConjugate Primes
open GaussianFoundations.Statement.Hecke (power power_χ one_χ coprime_top)
variable {F : Type} [Field F] [NumberField F] {T : Traces F} {f : Eigenform F} {b t : Place F → ℂ}

namespace Primes

theorem power_eq (τ) (v : Place F) : (power τ ⊤ top_ne_bot).χ v.asIdeal = osc τ v := (power_χ ..).trans (ite_eq_left ⟨v.ne_bot, coprime_top _⟩)

theorem opposite (o : Mean (fun v => (‖b v‖ ^ 2 : ℝ)) 1) (w : MeanSquare t 1) (le : ∀ᶠ v in degOne F, ‖t v‖ ≤ 2)
    (k : ∀ τ, ∃ m : ℕ, Residue (fun v => t v * conj (b v)) τ (-m))
    (often : ∃ ℓ > 0, ∃ c > 0, ∃ᶠ P in atTop, c ≤ ‖primeSum ℓ P fun v => t v * conj (b v)‖) : ∃ τ, MeanSquare (b + t * osc τ) 0 := by
  choose m k using k
  have lim (τ) (n : ℕ) (e : ∀ u, m (u + τ) = if u = 0 then n else 0) {ℓ} (l : 0 < ℓ) :=
    tendsto_dominated (g := fun v => osc (-τ) v * (t v * conj (b v))) (r := -n) (h := (‖b ·‖ ^ 2 + 1)) (m := 1 + 1)
      (fun u => by simpa [e, neg_ite] using residue_shift (τ := u) (-τ) (k _)) (by simpa using o.add mean_one)
      (le.mono fun v l => by simp; nlinarith [sq_nonneg (‖b v‖ - 1), norm_nonneg (b v)]) l
  obtain ⟨τ, n⟩ : ∃ τ, m τ ≠ 0 := not_forall.1 fun z => have ⟨_, l, c, p, e⟩ := often
    p.not_ge (by simpa using ge_of_tendsto_of_frequently (lim 0 0 (by simp [z]) l).norm (b := c) (by simpa using e))
  have B (S : Finset ℝ) : ∑ τ ∈ S, m τ ^ 2 ≤ 1 := by rify; simpa using bessel o w (m := (-m ·)) (by simpa using k) S
  refine ⟨-τ, fun ℓ l => ?_⟩
  convert (((o.tendsto (r := 1) (fun _ => sq_nonneg _) l).add (w ℓ l)).add (((Complex.continuous_re.tendsto _).comp (lim τ 1 (fun u => ?_) l)).const_mul 2)) using 2
  · rw [Function.comp, ← primeSum_re, ← primeSum_const_mul, ← primeSum_add, ← primeSum_add]
    refine primeSum_congr fun v _ => ?_
    rw [Pi.add_apply, add_comm, Complex.sq_norm, Complex.normSq_add, mul_left_comm, ← mul_assoc (t v)]
    simp [Complex.normSq_eq_norm_sq, add_comm]
  · simp; ring
  split_ifs with z
  · have := B {τ}; rw [sum_singleton] at this; rw [z, zero_add]; nlinarith [n.pos]
  · have := B {u + τ, τ}; rw [sum_pair (by simpa)] at this; nlinarith [n.pos]

theorem eventually_unit (ψ : Hecke F) : ∀ᶠ v : Place F in cofinite, ψ.χ v.asIdeal * conj (ψ.χ v.asIdeal) = 1 :=
  (eventually_not_dvd ψ.ne_bot).mono fun v n => by simp [Complex.mul_conj', ψ.norm_eq _ v.ne_bot (isCoprime_place.2 n)]

variable [HasUnitarity] [HasStandard] [HasSaving] [HasFourth] (n : ¬T.Rep 2 (f.α + f.β))
include n

theorem residues (r : T.Rep 2 t) (τ) : ∃ m : ℕ, Residue (fun v => t v * conj (f.α v + f.β v)) τ (-m) := by
  obtain ⟨ψ, g, x, c⟩ := Reflection.exists_rankinSelbergContinues f
  obtain ⟨A, (e : ∀ᶠ v in _, t v * ψ.χ v.asIdeal = A.α v + A.β v)⟩ := T.tempered (T.mul ψ r)
  obtain h | ⟨m, h⟩ := (c A).dichotomy τ
  · refine (n (T.congr (T.mul (power (-τ) ⊤ top_ne_bot) r) ?_)).elim
    filter_upwards [e, degOne_le h, degOne_le (eventually_unit ψ)] with v e h u
    have : t v = (f.α v + f.β v) * osc τ v := mul_right_cancel₀ (left_ne_zero_of_mul_eq_one u) (by simp only [e, h.1, x]; ring)
    simp [this, power_eq, oscillation_neg₂, mul_assoc, Complex.mul_conj']
  refine ⟨m, residue_congr h ?_⟩
  filter_upwards [e, degOne_le (eventually_unit ψ)] with v e u
  rw [← e, (x v).1, (x v).2, ← mul_add, map_mul, ← mul_assoc, mul_assoc (t v), u, mul_one]

theorem residues_one (o : Mean (fun v => (‖f.α v + f.β v‖ ^ 2 : ℝ)) 1) (r : T.Rep 1 t) (τ) :
    ∃ m : ℕ, Residue (fun v => t v * conj (f.α v + f.β v)) τ (-m) := by
  choose m k using residues n (T.add 1 (T.hecke 1))
  replace k (u) : Residue (fun v => 1 * conj (f.α v + f.β v)) u (2⁻¹ * -m u : ℝ) :=
    residue_congr ((k u).mul 2⁻¹) (.of_forall fun v => by simp only [Pi.add_apply, one_χ v.ne_bot]; ring)
  obtain ⟨u, z⟩ : ∃ u, m u = 0 := not_forall_not.1 fun z => by
    obtain ⟨S, c⟩ := Infinite.exists_subset_card_eq ℝ 5
    have := (S.card_nsmul_le_sum _ (1 / 4 : ℝ) fun u _ => by nlinarith [show (1 : ℝ) ≤ m u from mod_cast Nat.pos_of_ne_zero (z u)]).trans
      (bessel o (meanSquare_unit (by simp)) k S)
    norm_num [c] at this
  refine (residues n (T.add (power (τ - u) ⊤ top_ne_bot) r) τ).imp fun j h => ?_
  exact residue_congr (h.add ((residue_shift (τ - u) (k _)).mul (-1))) (.of_forall fun v => by simp only [Pi.add_apply, power_eq]; ring) (by simp [z])

end Primes

variable [HasUnitarity] [HasStandard] [HasSaving] [HasFourth] [Known.RankinSelberg]

theorem Tempered.agrees (A : Tempered F) (s : A.Stable) (e : f.α + f.β =ᶠ[degOne F] A.α + A.β) : Agrees A f := by
  obtain ⟨ψ, g, x, c⟩ := Reflection.exists_rankinSelbergContinues f
  obtain ⟨B, b⟩ := s ψ
  obtain h | ⟨m, h⟩ := (c B).dichotomy 0
  · filter_upwards [h, b, eventually_unit ψ] with v h b u
    have z := left_ne_zero_of_mul_eq_one u
    simp only [b, x, oscillation_zero] at h
    exact ⟨mul_left_cancel₀ z (by linear_combination h.1), mul_left_cancel₀ (pow_ne_zero 2 z) (by linear_combination h.2)⟩
  have e : ∀ᶠ v in degOne F, B.α v + B.β v = g.α v + g.β v := by
    filter_upwards [e, degOne_le b] with v (e : f.α v + f.β v = A.α v + A.β v) b
    simp only [b.1, ← e, x, mul_add]
  have := (residue_congr (h.add ((mean_eigenvalue g 0).mul (-1))) (g' := 0) (e.mono fun v e => by simp [e, Complex.mul_conj', -map_add]) rfl).nonneg (by simp)
  simp at this; linarith

theorem Traces.CorrelatesWithTrace.rep (h : T.CorrelatesWithTrace (f.α + f.β)) : T.Rep 2 (f.α + f.β) := by
  obtain ⟨d, l, t, r, p, w, often, sign⟩ := h
  by_contra n
  interval_cases d
  · obtain ⟨τ, h⟩ := opposite (mean_eigenvalue f) w ((T.unit r).elim fun ψ e => e.mono fun _ e => e ▸ (ψ.norm_le _).trans one_le_two)
      (residues_one n (mean_eigenvalue f) r) often
    obtain ⟨ψ, e⟩ := T.unit (T.mul (power τ ⊤ top_ne_bot) r)
    exact not_meanSquare_hecke f ψ (h.congr (e.mono fun v e => by simp [← e, power_eq]))
  obtain ⟨A, e⟩ := T.tempered r
  exact (opposite (mean_eigenvalue f) w (e.mono fun v e => by grw [e, Pi.add_apply, norm_add_le]; norm_num [A.unit]) (residues n r) often).elim (sign rfl)

end Automorphic
