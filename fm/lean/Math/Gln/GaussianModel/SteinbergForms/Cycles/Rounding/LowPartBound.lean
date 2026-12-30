import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.TaylorInequality
import Gln.GaussianModel.SteinbergForms.Cycles.Rounding.DerivativeSpanning

noncomputable section

namespace SteinbergForms.Round
open CategoryTheory Cx Theory Set
open scoped NNReal

def rates (k : ℕ) : ℕ → List ℝ≥0
  | 0 => []
  | l + 1 => (k + l + 1 : ℕ) :: rates k l

theorem rates_add (k l e) : rates k (l + e) = rates (k + l) e ++ rates k l := by induction e <;> simp [← add_assoc, rates, *]
@[simp] theorem length_rates (k l) : (rates k l).length = l := by induction l <;> simp [rates, *]

theorem mem_rates {k l a} (m : a ∈ rates k l) : 0 < a ∧ a ≤ (k + l : ℕ) := by
  induction l with
  | zero => cases m
  | succ l i => obtain rfl | m := List.mem_cons.1 m; exacts [⟨by positivity, le_rfl⟩, (i m).imp_right (·.trans (by simp))]

def omitted (k e : ℕ) : List ℝ≥0 := rates (k + 1) e ++ rates 0 k

theorem rates_eq (k e) : rates 0 (k + 1 + e) = rates (k + 1) e ++ (k + 1 : ℝ≥0) :: rates 0 k := by rw [rates_add]; simp [rates]
theorem above_omitted (k e) : Above (omitted k e) (rates 0 (k + 1 + e)) := rates_eq k e ▸ Above.append (.cons_right Above.rfl) _

variable {σ : Type} {𝔅 : Bundles σ} {E F G A B : Cx 𝔅} {K : Theory 𝔅} {Φ : System 𝔅} {m ε t : ℝ} {n c : ℕ} {j : ℤ}

theorem Theory.le_coneMap (K : Theory 𝔅) {f : F ⟶ G} {g : A ⟶ B} (a b) (e : a ≫ g = f ≫ b) : K.ρ a ≤ K.ρ f + (K.tw (-1) 0).ρ (coneMap a b e) := by
  have := (K.tw (-1) 0).ghost (exact_snd f) (𝟙 _) (shiftMap a 1)
  grw [show snd (cofibre f) ≫ shiftMap a 1 = coneMap a b e ≫ snd _ by ext1; blocks [], le_left _ (coneMap ..)] at this
  simpa [ρ_shiftMap] using this

theorem Theory.rho_comp_cok_le_rho_coneMap (K : Theory 𝔅) {f : F ⟶ G} {g : A ⟶ B} (a b) (e : a ≫ g = f ≫ b) : K.ρ (b ≫ toMappingCone g) ≤ K.ρ (coneMap a b e) :=
  K.le_of_comp (toMappingCone f) (𝟙 _) (by ext1; blocks [])

abbrev cones (S : Set (Part E)) : System 𝔅 where
  I := S
  obj p := cone p.1.b
  Step _ _ g := ∃ f e, g = coneMap f (𝟙 E) e
  id _ := ⟨𝟙 _, by simp, by ext1; simp⟩
  comp := by rintro _ _ _ _ _ ⟨f, a, rfl⟩ ⟨g, b, rfl⟩; exact ⟨f ≫ g, by simp [a, b], by ext1; blocks []⟩

theorem System.Bound.kernel {S : Set (Part E)} (h : (cones S).Bound (K.tw (-1) 0) m) (p : S) (z : 0 < ε) :
    ∃ (q : S) (f : _), f ≫ q.1.b = p.1.b ∧ K.ρ f ≤ K.ρ p.1.b + m + ε := by
  obtain ⟨q, _, ⟨f, e, rfl⟩, l⟩ := h p ε z
  exact ⟨q, f, by simpa using e, by linarith [K.le_coneMap _ _ e]⟩

def System.Near (Φ : System 𝔅) (K : Theory 𝔅) (c : ℕ) (m : ℝ) : Prop := ∀ j : ℤ, j.natAbs ≤ c → Φ.Bound (K.tw j 0) m

variable [𝔅.Perfect]

def lagrange (n T : ℕ) : ℝ≥0 := ∑ r ∈ .range n, T ^ r * (2 * ((n + 1) ^ n * 2 ^ n))

theorem System.size (d : K.Dim n) (z : 0 ≤ m) (h : ∀ k e, k + 1 + e = n → Φ.Near (K.IteratedDerivative (omitted k e)) (2 * n) m) (T : ℕ) :
    Φ.Bound (K.tw 0 (-T)) (lagrange n T * m) := by
  have := d.tame
  have first (l k e : ℕ) (o : k + l + 1 + e = n) : Φ.Near (K.IteratedDerivative (rates (k + l + 1) e ++ rates 0 k)) (2 * n - l) (2 ^ l * m) := by
    induction l generalizing k e with
    | zero => simpa [omitted] using h k e o
    | succ l i =>
      intro j u
      have a := i k (1 + e) (by omega) j (by omega)
      have b := i (k + 1) e (by omega) (1 + j) (by omega)
      rw [rates_add] at a; rw [show k + 1 + l = k + l + 1 by omega] at b
      have t := (K.tri_iteratedDerivative_append_cons (a := k + 1) (b := l + 1 + (k + 1)) le_add_self (rates (k + l + 1 + 1) e) (rates 0 k)).trd.tw j 0
      rw [add_tsub_cancel_right, show (l + 1 + (k + 1) : ℝ≥0) = k + l + 1 + 1 by ring] at t
      refine ((t.bound (m := 2 ^ l * m) (m' := 2 ^ l * m) (by simpa [rates] using a) (by simpa [rates] using b)).of_smul (c := l + 1) (by positivity)).mono ?_
      grw [inv_le_one_of_one_le₀ (by simp), pow_succ]; linarith
  have second (r k : ℕ) (o : r + k < n) : Φ.Near (K.IteratedDerivative (.replicate r 0 ++ rates 0 k)) (n - r) ((n + 1) ^ r * (2 ^ n * m)) := by
    induction r generalizing k with
    | zero => exact fun j u => (first (n - k - 1) k 0 (by omega) j (by omega)).mono (by rw [pow_zero, one_mul]; gcongr <;> first | omega | simp)
    | succ r i =>
      intro j u
      have t := (K.tri_iteratedDerivative_append_cons (a := 0) (b := k + 1) zero_le (.replicate r 0) (rates 0 k)).fst.tw j 0
      rw [List.replicate_succ', List.append_assoc]
      refine (t.bound (m := (k + 1) * ((n + 1) ^ r * (2 ^ n * m))) (m' := (n + 1) ^ r * (2 ^ n * m)) (by simpa using (i k (by omega) (-1 + j) (by omega)).smul (k + 1))
        (by simpa [rates] using i (k + 1) (by omega) j (by omega))).mono ?_
      grw [show (k + 1 : ℝ) ≤ n by norm_cast; omega, pow_succ]; linarith
  have a r (l : r < n) (j : ℤ) (u : j.natAbs ≤ 1) := (second r 0 l j (by omega)).mono (m' := (n + 1) ^ n * (2 ^ n * m)) (by gcongr; simp)
  simpa [lagrange, Finset.sum_mul, mul_assoc] using Φ.taylor d (m := (n + 1) ^ n * (2 ^ n * m))
    (fun r l => ⟨by simpa [rates] using a r l 0, by simpa [rates] using a r l 1⟩) T

namespace Theory

def lower (K : Theory 𝔅) (n : ℕ) (E : Cx 𝔅) : Set (Part E) := core (K.lowTheories (rates 0 n) 0 0) univ

theorem high [K.Tame] (s : K.Spanned []) {w} (h : Above (rates 0 n) w) (pos : ∀ a ∈ w, 0 < a) (l : j ≤ 0) (u : t ≤ 0) :
    (cones (K.lower n E)).Bound ((K.IteratedDerivative w).tw j t) 0 := fun ⟨p, m⟩ ε z => by
  obtain ⟨e, k, b⟩ := s.all pos j t (cone p.b) ε z
  obtain ⟨i, o⟩ := p.cone_attach e
  exact ⟨⟨_, attach_core m (core_mono (lowComplexes_subset_of_above h l u) le_rfl k)⟩, _, ⟨_, _, o.symm⟩, by simpa⟩

theorem high_omitted [K.Tame] (s : K.Spanned []) (k e) (l : j < 0) (u : t ≤ 0) : (cones (K.lower (k + 1 + e) E)).Bound ((K.IteratedDerivative (omitted k e)).tw j t) 0 := by
  have h {a : ℝ≥0} {j} (p : 0 < a) (q : a ≤ k + 1) (l : j ≤ 0) := high (E := E) (n := k + 1 + e) s (w := rates (k + 1) e ++ a :: rates 0 k)
    (rates_eq k e ▸ Above.append (.cons q Above.rfl) _) (by simpa [or_imp, forall_and, p] using ⟨fun _ m => (mem_rates m).1, fun _ m => (mem_rates m).1⟩) l u
  have p : (0 : ℝ≥0) < k + 1 := by positivity
  simpa [omitted] using (((K.tri_iteratedDerivative_append_cons (half_le_self p.le) _ _).trd.tw j t).vanishes (h p le_rfl l.le)
    (by simpa using h (j := 1 + j) (half_pos p) (half_le_self p.le) (by omega))).of_smul (K := (K.IteratedDerivative _).tw j t) (tsub_pos_of_lt (half_lt_self p)).ne'

variable (d : K.Dim n) (s : K.Spanned []) (T : ℕ)
include d

theorem lower_vanishes (l : 2 * n < j) : (system (K.lower n E)).Bound (K.tw j (-T)) 0 := by
  have := d.tame
  simpa using (system (K.lower n E)).size (d.tw j 0) le_rfl (fun k e o i u => by
    subst o; simpa [lower] using (kills_core_lowComplexes (K := K) (T := (univ : Set (Part E))) (j := 0) (j' := j + i) (t := 0) (above_omitted k e) (by omega) le_rfl).bound) T

include s

theorem upper_vanishes (l : j + 2 * n < 0) : (cones (K.lower n E)).Bound (K.tw j (-T)) 0 := by
  have := d.tame
  simpa using (cones (K.lower n E)).size (d.tw j 0) le_rfl (fun k e o i u => by subst o; simpa using high_omitted (j := j + i) s k e (by omega) le_rfl) T

theorem lower_omitted {k e} (o : k + 1 + e = n) (b : (K.tw j 0).Small E (n * (reach n + 1)) m) :
    (system (K.lower n E)).Bound ((K.IteratedDerivative (omitted k e)).tw j 0) ((cost n + n) ^ n * m) := by
  have := d.tame; have := b.nonneg
  obtain l | l := lt_or_ge 0 j
  · exact (kills_core_lowComplexes (o ▸ above_omitted k e) l le_rfl).bound.mono (by positivity)
  intro p ε z
  obtain ⟨q, f, x, y⟩ := System.Bound.kernel (K := (K.IteratedDerivative (omitted k e)).tw j 0) (m := 0) (by subst o; simpa using high_omitted (j := j + -1) s k e (by omega) le_rfl) p z
  have a := ((d.tw j 0).small_dim_iteratedDerivative (c := 0) (γ := omitted k e) (M := n) (fun a m => by
    obtain m | m := List.mem_append.1 m <;> exact (mem_rates m).2.trans (by gcongr; omega)) (b.mono (by simp [omitted]; omega))).h
  grw [iteratedDerivative_tw, show (omitted k e).length ≤ n by simp [omitted]; omega] at a
  · exact ⟨q, f, x, by grw [y, le_target, a]; simp⟩
  · exact le_add_of_nonneg_of_le (by simp) (by simp; omega)

theorem lower_le (b : (K.tw j 0).Small E (n * (reach n + 3)) m) : (system (K.lower n E)).Bound (K.tw j (-T)) (lagrange n T * ((cost n + n) ^ n * m)) := by
  have := d.tame; have := b.nonneg
  simpa using (system (K.lower n E)).size (m := (cost n + n) ^ n * m) (d.tw j 0) (by positivity) (fun k e o i u => by
    simpa using lower_omitted (j := j + i) d s o (by simpa using b.tw i (t := 0) (2 * n) (by simp) (k := n * (reach n + 1)) (by linarith))) T

end Theory
end SteinbergForms.Round
