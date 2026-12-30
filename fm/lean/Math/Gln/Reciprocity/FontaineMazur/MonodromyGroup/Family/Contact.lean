import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Basic
import Gln.Reciprocity.FontaineMazur.Primes.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {E : Bundle Λ} {P : PrimeDepths Λ} {l : Filter ℝ} [IsRange l] {p : ℕ} {t ε s θ u : ℝ} {Q : Set ℕ}
  {S T S' T' : E.Sub} {A B : ℝ → E.Sub}

namespace Lemma1

theorem eventually_large (N : ℝ) : ∀ᶠ x : ℝ in atTop, ∀ p : ℕ, p.Prime → x ≤ log p → N ≤ p := by
  filter_upwards [eventually_ge_atTop N] with x le p _ h
  exact le.trans (h.trans (log_le_self p.cast_nonneg))

theorem exists_prime (share : HasShare Q s) (pos : 0 < s) (hθ : 0 < θ) (N : ℝ) :
    ∀ᶠ x in atTop, ∃ p ∈ Q, p.Prime ∧ N ≤ p ∧ log p ∈ Icc x (x + θ) := by
  filter_upwards [share θ hθ, eventually_large N] with x h large
  obtain ⟨p, mem, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((mul_pos pos hθ).trans_le h).ne'
  rw [Primes.mem_between_exp] at mem
  exact ⟨p, mem_of_indicator_ne_zero (right_ne_zero_of_mul ne), mem.1, large p mem.1 mem.2.1, mem.2⟩

theorem contact_eq (hp : p.Prime) (S T : E.Sub) :
    contact (t • P p) S T = t * log p * (relVal S T - relAt P p t S T) := by
  rw [contact, lengthMod_eq_mul_relAt, size_depth hp, mul_sub]

theorem distAt_sup_le (hp : p.Prime) (pos : 0 < t) : distAt P p t (S ⊔ T) (S' ⊔ T') ≤
    distAt P p t S S' + distAt P p t T T' + (relVal S T - relAt P p t S T) + (relVal S' T' - relAt P p t S' T') := by
  have key (S T S' T' : E.Sub) : relAt P p t (S ⊔ T) (S' ⊔ T') ≤
      relAt P p t S S' + relAt P p t T T' + (relVal S T - relAt P p t S T) := by
    have := (lengthMod_sup_le (depth_nonneg P p pos.le) S T (S' ⊔ T')).trans (add_le_add
      (add_le_add (lengthMod_mono le_rfl le_rfl le_sup_left) (lengthMod_mono le_rfl le_rfl le_sup_right)) le_rfl)
    simp only [contact_eq hp, lengthMod_eq_mul_relAt, ← mul_add] at this
    exact le_of_mul_le_mul_left this (mul_pos pos (log_prime_pos hp))
  simp only [distAt]
  linarith [key S T S' T', key S' T' S T]

theorem distAt_inf_le (hp : p.Prime) (pos : 0 < t) : distAt P p t (S ⊓ T) (S' ⊓ T') ≤
    distAt P p t S S' + distAt P p t T T' + (relVal S T - relAt P p t S T) + (relVal S' T' - relAt P p t S' T') := by
  have key (S T S' T' : E.Sub) : relAt P p t (S ⊓ T) (S' ⊓ T') ≤
      relAt P p t S S' + relAt P p t T T' + (relVal S' T' - relAt P p t S' T') := by
    have := (lengthMod_inf_le (depth_nonneg P p pos.le) (S ⊓ T) S' T').trans (add_le_add
      (add_le_add (lengthMod_mono le_rfl inf_le_left le_rfl) (lengthMod_mono le_rfl inf_le_right le_rfl)) le_rfl)
    simp only [contact_eq hp, lengthMod_eq_mul_relAt, ← mul_add] at this
    exact le_of_mul_le_mul_left this (mul_pos pos (log_prime_pos hp))
  simp only [distAt]
  linarith [key S T S' T', key S' T' S T]

theorem abs_relAt_sub_le (S T S' T' : E.Sub) :
    |relAt P p t S T - relAt P p t S' T'| ≤ distAt P p t S S' + distAt P p t T T' := by
  have tri := relAt_triangle (P := P) (p := p) (t := t) (E := E)
  have nonneg (S T : E.Sub) : 0 ≤ relAt P p t S T := relAt_nonneg
  simp only [distAt, abs_le]
  constructor
  · linarith [tri S' S T', tri S T T', nonneg S S', nonneg T' T]
  · linarith [tri S S' T, tri S' T' T, nonneg S' S, nonneg T T']

theorem relVal_le_add_dist (S T S' T' : E.Sub) : relVal S' T' ≤ relVal S T + dist S S' + dist T T' := by
  simp only [dist_eq_relVal_add_relVal]
  linarith [relVal_triangle S' S T', relVal_triangle S T T', relVal_nonneg S S', relVal_nonneg T' T]

variable (P) in
def Both (Q : Set ℕ) (ε θ : ℝ) (A B : ℝ → E.Sub) (u : ℝ) : Prop := InvariantAt P Q ε θ A u ∧ InvariantAt P Q ε θ B u

def threshold (ε θ : ℝ) : ℝ := max θ⁻¹ (exp (2 / (ε * θ ^ 2)))

theorem Both.abs_le (h : Both P Q ε θ A B u) (mem : p ∈ Q) (large : threshold ε θ ≤ p) :
    |relAt P p (θ * exp u) (A u) (B u) - relAt P p (θ * exp u) (A (u + log p)) (B (u + log p))| ≤ 2 * ε :=
  (abs_relAt_sub_le ..).trans (by
    linarith [h.1.distAt_le p mem (le_of_max_le_left large), h.2.distAt_le p mem (le_of_max_le_left large)])

variable [E.IsNeutral] (hε : 0 < ε) (hθ : 0 < θ)
include hε hθ

theorem Both.good (h : Both P Q ε θ A B u) (hp : p.Prime) (large : threshold ε θ ≤ p) :
    relVal (A u) (B u) - relAt P p (θ * exp u) (A u) (B u) ≤ 3 * ε := by
  have pos : 0 < θ * exp u := by positivity
  have a := h.1.height.contact_le h.2.height (depth_nonneg P p pos.le)
  rw [contact_eq hp, size_depth hp] at a
  have b : 2 / (ε * θ ^ 2) ≤ log p := (le_log_iff_exp_le (by exact_mod_cast hp.pos)).2 (le_of_max_le_right large)
  have c : exp u / θ + exp u / θ ≤ θ * exp u * log p * ε := calc
    _ = θ * exp u * (2 / (ε * θ ^ 2)) * ε := by field_simp; ring
    _ ≤ _ := by gcongr
  exact le_of_mul_le_mul_left (by linarith) (mul_pos pos (log_prime_pos hp))

variable (share : HasShare Q s) (pos : 0 < s)
include share pos

theorem exists_rise (P : PrimeDepths Λ) (A B : ℝ → E.Sub) : ∃ C, ∀ u v, Both P Q ε θ A B u → Both P Q ε θ A B v → u + C ≤ v →
    relVal (A u) (B u) ≤ relVal (A v) (B v) + 7 * ε := by
  obtain ⟨C, h⟩ := eventually_atTop.1 (exists_prime share pos hθ (threshold ε θ))
  refine ⟨C, fun u v hu hv le => ?_⟩
  obtain ⟨p, mem, hp, large, near⟩ := h (v - u) (by linarith)
  have near : u + log p ∈ Icc v (v + θ) := ⟨by linarith [near.1], by linarith [near.2]⟩
  linarith [hu.good hε hθ hp large, (_root_.abs_le.1 (hu.abs_le mem large)).2, hv.1.dist_le _ near, hv.2.dist_le _ near,
    (relAt_le_relVal : relAt P p (θ * exp u) (A (u + log p)) (B (u + log p)) ≤ _),
    relVal_le_add_dist (A v) (B v) (A (u + log p)) (B (u + log p))]

theorem le_of_forall (h : ∀ u, Both P Q ε θ A B u) (u v : ℝ) : relVal (A v) (B v) ≤ relVal (A u) (B u) + 12 * ε := by
  obtain ⟨C, rise⟩ := exists_rise hε hθ share pos P A B
  set w := 2 / (ε * θ ^ 2 * s) with hw
  obtain ⟨x, many, large, low⟩ := ((share w (by positivity)).and ((eventually_large (threshold ε θ)).and
    (eventually_ge_atTop (v + C - u)))).exists
  set I := Primes.between (exp x) (exp (x + w))
  set t : ℕ → ℝ := fun p => θ * exp (v - log p) * Q.indicator 1 p with ht
  have t0 (p : ℕ) : 0 ≤ t p := mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have apart : Depth.Apart I fun p => t p • P p := ⟨fun p _ => depth_nonneg P p (t0 p),
    fun p _ q _ ne => Depth.smul_inf_smul_eq_zero (P.disjoint ne) (t0 p) (t0 q)⟩
  have total : θ * exp v * (s * w) ≤ size (∑ p ∈ I, t p • P p) := by
    refine (mul_le_mul_of_nonneg_left many (by positivity)).trans_eq ?_
    rw [size_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p mem => ?_
    have hp := (Primes.mem_between_exp.1 mem).1
    simp only [size_depth hp, ht, exp_sub, exp_log (Nat.cast_pos.2 hp.pos)]
    ring
  have lower : size (∑ p ∈ I, t p • P p) * (relVal (A v) (B v) - relVal (A u) (B u) - 9 * ε) ≤
      contact (∑ p ∈ I, t p • P p) (A v) (B v) := by
    rw [contact_sum apart, size_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun p mem => ?_
    obtain ⟨hp, le, -⟩ := Primes.mem_between_exp.1 mem
    by_cases hQ : p ∈ Q
    · rw [contact_eq hp, size_depth hp]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (t0 p) (log_prime_pos hp).le)
      have a := (_root_.abs_le.1 ((h (v - log p)).abs_le hQ (large p hp le))).1
      rw [sub_add_cancel] at a
      simp only [ht, indicator_of_mem hQ, Pi.one_apply, mul_one]
      linarith [rise (v - log p) u (h _) (h _) (by linarith),
        (relAt_le_relVal : relAt P p (θ * exp (v - log p)) (A (v - log p)) (B (v - log p)) ≤ _)]
    · simp [ht, hQ]
  have upper := (h v).1.height.contact_le (h v).2.height (Finset.sum_nonneg apart.1)
  have eq : exp v / θ + exp v / θ = θ * exp v * (s * w) * ε := by rw [hw]; field_simp; ring
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right total hε.le]) (lt_of_lt_of_le (by positivity) total)

theorem eventually_le (h : ∀ᶠ u in l, Both P Q ε θ A B u) :
    ∀ᶠ u in l, ∀ v, u ≤ v → relVal (A v) (B v) ≤ relVal (A u) (B u) + 12 * ε := by
  rcases IsRange.eq (l := l) with rfl | rfl
  · exact .of_forall fun u v _ => le_of_forall hε hθ share pos h u v
  obtain ⟨C, rise⟩ := exists_rise hε hθ share pos P A B
  obtain ⟨a, h⟩ := eventually_atTop.1 h
  have bdd : BddAbove (range fun v : Ici a => relVal (A v) (B v)) := ⟨E.dim, forall_mem_range.2 fun v =>
    (sub_le_self _ (CompleteMetricLattice.val_nonneg _)).trans (CompleteMetricLattice.val_le_mass _)⟩
  obtain ⟨b, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ v : Ici a, relVal (A v) (B v)) hε)
  filter_upwards [eventually_ge_atTop a, eventually_ge_atTop (b + C)] with u ha hb v le
  linarith [rise b u (h b b.2) (h u ha) hb, le_ciSup bdd ⟨v, ha.trans le⟩]

end Lemma1

open Lemma1

variable [E.IsNeutral]

omit [IsRange l] in
theorem Invariant.tame_sup_inf (hA : Invariant P l Q ε A) (hB : Invariant P l Q ε B) :
    (Invariant P l ∅ (ε + ε) fun u => A u ⊔ B u) ∧ Invariant P l ∅ (ε + ε) fun u => A u ⊓ B u := by
  obtain ⟨θ, (hθ : 0 < θ), a, b⟩ := (eventually_mem_nhdsWithin.and (hA.eventually.and hB.eventually)).exists
  constructor <;> refine .of_bounds (k := 2 / θ) (N := 0) hθ hθ ((a.and b).mono fun u h => ⟨fun v hv => ?_, ?_, by simp⟩)
  · exact (dist_sup_sup_le_add ..).trans (add_le_add (h.1.dist_le v hv) (h.2.dist_le v hv))
  · exact (h.1.height.sup h.2.height).mono le_rfl (le_of_eq (by ring))
  · exact (dist_inf_inf_le_add ..).trans (add_le_add (h.1.dist_le v hv) (h.2.dist_le v hv))
  · exact (h.1.height.inf h.2.height).mono le_rfl (le_of_eq (by ring))

theorem Invariant.sup_inf (hA : Invariant P l Q ε A) (hB : Invariant P l Q ε B) (hε : 0 < ε) (share : HasShare Q s)
    (pos : 0 < s) : (Invariant P l Q (22 * ε) fun u => A u ⊔ B u) ∧ Invariant P l Q (22 * ε) fun u => A u ⊓ B u := by
  obtain ⟨θ, (hθ : 0 < θ), a, b⟩ := (eventually_mem_nhdsWithin.and (hA.eventually.and hB.eventually)).exists
  have both : ∀ᶠ u in l, Both P Q ε θ A B u := a.and b
  have tame := hA.tame_sup_inf hB
  refine ⟨(tame.1.mono le_rfl (by linarith)).of_congruent (N := threshold ε θ) hθ ?_,
    (tame.2.mono le_rfl (by linarith)).of_congruent (N := threshold ε θ) hθ ?_⟩
  all_goals
    filter_upwards [both, eventually_le hε hθ share pos both] with u h le p mem hp large
    first
    | refine (Lemma1.distAt_sup_le hp (by positivity)).trans ?_
    | refine (Lemma1.distAt_inf_le hp (by positivity)).trans ?_
    linarith [h.1.distAt_le p mem (le_of_max_le_left large), h.2.distAt_le p mem (le_of_max_le_left large),
      h.good hε hθ hp large, (abs_le.1 (h.abs_le mem large)).2, le _ (le_add_log u p)]

end FontaineMazurTheory.Monodromy
