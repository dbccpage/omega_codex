import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Points.Local

noncomputable section
namespace ShtukaTheory.Gluing.Points
open Finset MvPolynomial

variable {e p : ℕ} {f g : MvPolynomial (Fin e) ℤ} {y : Fin e → ℤ}

theorem l1_eq {s : Finset (Fin e →₀ ℕ)} (h : f.support ⊆ s) : l1 f = ∑ μ ∈ s, (f.coeff μ).natAbs :=
  sum_subset h (by simp)

theorem l1_add (f g : MvPolynomial (Fin e) ℤ) : l1 (f + g) ≤ l1 f + l1 g := by
  rw [l1_eq support_add, l1_eq (f := f) (subset_union_left (s₂ := g.support)),
    l1_eq (f := g) (subset_union_right (s₁ := f.support)), ← sum_add_distrib]
  exact sum_le_sum fun μ _ => by simpa using Int.natAbs_add_le _ _

theorem l1_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin e) ℤ) : l1 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, l1 (f j) :=
  le_sum_of_subadditive l1 (by simp [l1]) l1_add s f

@[simp] theorem l1_monomial (μ : Fin e →₀ ℕ) (c : ℤ) : l1 (monomial μ c) = c.natAbs := by
  simp [l1_eq support_monomial_subset]

theorem l1_mul (f g : MvPolynomial (Fin e) ℤ) : l1 (f * g) ≤ l1 f * l1 g := by
  conv_lhs => rw [f.as_sum, g.as_sum, sum_mul_sum]
  conv_rhs => rw [l1, l1, sum_mul_sum]
  exact (l1_sum _ _).trans <| sum_le_sum fun μ _ => (l1_sum _ _).trans <| by simp [Int.natAbs_mul]

def mx (p : ℕ) (y : Fin e → ℤ) : Ideal (MvPolynomial (Fin e) ℤ) := (Ideal.span {(p : ℤ)}).comap (eval y)

theorem mem_maximalIdeal_iff_dvd_eval : f ∈ mx p y ↔ (p : ℤ) ∣ eval y f := Ideal.mem_span_singleton

def jet (p : ℕ) (y : Fin e → ℤ) : Ideal (MvPolynomial (Fin e) ℤ) := mx p y * mx p y ⊔ Ideal.span {(p : MvPolynomial (Fin e) ℤ)}

theorem mul_mem_jet (a : f ∈ mx p y) (b : g ∈ mx p y) : f * g ∈ jet p y := Ideal.mem_sup_left (Ideal.mul_mem_mul a b)

theorem exists_affine (hp : 0 < p) (y : Fin e → ℤ) (f) : ∃ w, w.totalDegree ≤ 1 ∧ l1 w ≤ (e + 1) * p ∧ f - w ∈ jet p y := by
  obtain ⟨c, a, h⟩ : ∃ (c : ℤ) (a : Fin e → ℤ), f - (C c + ∑ k, C (a k) * X k) ∈ jet p y := by
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨c, 0, by simp⟩
    | add f g a b =>
      obtain ⟨⟨c, a, h⟩, c', a', h'⟩ := And.intro a b
      exact ⟨c + c', a + a', by convert add_mem h h' using 1; simp [add_mul, sum_add_distrib]; ring⟩
    | mul_X f k h =>
      obtain ⟨c, a, h⟩ := h
      obtain ⟨t, ht⟩ : ∃ t, eval y (C c + ∑ k, C (a k) * X k) = t := ⟨_, rfl⟩
      refine ⟨y k * (c - t), fun l => y k * a l + if l = k then t else 0, ?_⟩
      convert add_mem (Ideal.mul_mem_right (X k) _ h) (mul_mem_jet (f := C c + ∑ k, C (a k) * X k - C t)
        (g := X k - C (y k)) (by rw [mem_maximalIdeal_iff_dvd_eval, map_sub, ht]; simp) (by simp [mem_maximalIdeal_iff_dvd_eval])) using 1
      simp [add_mul, sum_add_distrib, mul_assoc, ← mul_sum]; ring
  have lt (c : ℤ) : (c % p).natAbs ≤ p := by
    have := Int.emod_lt_of_pos c (b := p) (by omega); have := Int.emod_nonneg c (b := p) (by omega); omega
  have md (c : ℤ) : C c - C (c % p) ∈ jet p y :=
    Ideal.mem_sup_right (Ideal.mem_span_singleton.2 ⟨C (c / p), by simp [Int.emod_def]⟩)
  refine ⟨C (c % p) + ∑ k, C (a k % p) * X k, ?_, ?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; simp) (totalDegree_finsetSum_le fun k _ => ?_))
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C]; simp)
  · rw [add_mul, add_comm (e * p), one_mul]
    refine (l1_add _ _).trans (add_le_add ((l1_monomial _ _).trans_le (lt _)) ((l1_sum _ _).trans ?_))
    simp only [C_mul_X_eq_monomial, l1_monomial]
    exact (sum_le_sum fun k _ => lt _).trans (by simp)
  · convert add_mem (add_mem h (md c)) (sum_mem (t := univ) fun k _ => Ideal.mul_mem_right (X k) _ (md (a k))) using 1
    simp only [sub_mul, sum_sub_distrib]; ring

theorem exists_vanishing (y : ℕ → Fin e → ℤ) {Q : Finset ℕ} {k H : ℕ} (pos : ∀ p ∈ Q, p ≠ 0) (h : ∏ p ∈ Q, p < H ^ k ^ e) :
    ∃ u ≠ 0, u.totalDegree ≤ e * k ∧ l1 u ≤ k ^ e * H ∧ ∀ p ∈ Q, u ∈ mx p (y p) := by
  have (p : Q) : NeZero p.1 := ⟨pos p p.2⟩
  let ι (μ : Fin e → Fin k) : Fin e →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => μ j
  have inj : Function.Injective ι := fun μ ν h => funext fun j => Fin.ext congr($h j)
  let φ (c : (Fin e → Fin k) → Fin H) := ∑ μ, monomial (ι μ) ((c μ).1 : ℤ)
  obtain ⟨c, c', ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun c (p : Q) => ((eval (y p) (φ c) : ℤ) : ZMod p))
    (by simpa [prod_attach Q fun p => p] using h)
  have sub : φ c' - φ c = ∑ μ, monomial (ι μ) ((c' μ).1 - (c μ).1 : ℤ) := by simp only [φ, map_sub, sum_sub_distrib]
  refine ⟨φ c' - φ c, fun h => ne (funext fun μ => ?_), ?_, ?_, fun p hp => ?_⟩
  · have := congrArg (·.coeff (ι μ)) h
    simp [φ, inj.eq_iff] at this
    omega
  · rw [sub]
    refine totalDegree_finsetSum_le fun μ _ => (totalDegree_monomial_le _ _).trans ?_
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact (sum_le_sum fun j _ => (μ j).2.le).trans (by simp)
  · rw [sub]
    exact (l1_sum _ _).trans ((sum_le_sum (g := fun _ => H) fun μ _ => by rw [l1_monomial]; omega).trans (by simp))
  · rw [mem_maximalIdeal_iff_dvd_eval, map_sub]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun eq ⟨p, hp⟩)

theorem exists_interpolation (y : ℕ → Fin e → ℤ) {P : Finset ℕ} {m n B Λ : ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≤ Λ ∧ ¬ p ∣ m) (J : ℕ)
    (step : ∀ Q ⊆ P, Q.card < J → ∃ u, u.totalDegree ≤ n ∧ l1 u ≤ B ∧ (∀ p ∈ Q, u ∈ mx p (y p)) ∧ ∃ p ∈ P, u ∉ mx p (y p)) :
    ∃ Q ⊆ P, Q.card = J ∧ ∀ T : ℕ → MvPolynomial (Fin e) ℤ, ∃ g : MvPolynomial (Fin e) ℤ, g.totalDegree ≤ 2 * n + 1 ∧
      l1 g ≤ J * (m * B * B * ((e + 1) * Λ)) ∧ ∀ p ∈ Q, T p - m * g ∈ jet p (y p) := by
  induction J with
  | zero => exact ⟨∅, by simp, rfl, fun _ => ⟨0, by simp [l1]⟩⟩
  | succ J ih =>
    obtain ⟨Q, sub, card, h⟩ := ih fun Q a b => step Q a (by omega)
    obtain ⟨u, du, lu, zero, p, hp, nz⟩ := step Q sub (by omega)
    obtain ⟨pr, le, nd⟩ := hP p hp
    refine ⟨insert p Q, insert_subset hp sub, by rw [card_insert_of_notMem (mt (zero p) nz), card], fun T => ?_⟩
    obtain ⟨g, dg, lg, hg⟩ := h T
    have pr' := Nat.prime_iff_prime_int.1 pr
    rw [mem_maximalIdeal_iff_dvd_eval] at nz
    obtain ⟨r, s, rs⟩ := (pr'.coprime_iff_not_dvd (n := m * eval (y p) u * eval (y p) u)).2
      (pr'.not_dvd_mul (pr'.not_dvd_mul (by exact_mod_cast nd) nz) nz)
    have one : 1 - s * (m * u * u) ∈ mx p (y p) := mem_maximalIdeal_iff_dvd_eval.2 ⟨r, by simp; linarith⟩
    obtain ⟨w, dw, lw, hw⟩ := exists_affine pr.pos (y p) ((T p - m * g) * (2 * s - s * s * (m * u * u)))
    refine ⟨g + u * u * w, (totalDegree_add _ _).trans (max_le dg ?_), ?_, forall_mem_insert _ _ _ |>.2 ⟨?_, fun q hq => ?_⟩⟩
    · have := totalDegree_mul (u * u) w; have := totalDegree_mul u u; omega
    · rw [add_one_mul J]
      refine (l1_add _ _).trans (add_le_add lg ((l1_mul _ _).trans (Nat.mul_le_mul ((l1_mul _ _).trans ?_) (lw.trans (by gcongr)))))
      exact Nat.mul_le_mul (lu.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (by rintro rfl; simp at nd)))) lu
    · convert add_mem (Ideal.mul_mem_left _ (T p - m * g) (mul_mem_jet one one)) (Ideal.mul_mem_left _ (m * u * u) hw) using 1
      ring
    · convert sub_mem (hg q hq) (Ideal.mul_mem_left _ (m * w) (mul_mem_jet (zero q hq) (zero q hq))) using 1
      ring

theorem hensel [hp : Fact p.Prime] {h : Fin e → MvPolynomial (Fin e) ℤ} (hh : ∀ k, h k ∈ jet p y) :
    ∃ z : Fin e → ℂ_[p], ∀ k, ‖z k - y k‖ ≤ (p : ℝ)⁻¹ ∧ y k - aeval z (h k) = z k := by
  let r : ℝ := (p : ℝ)⁻¹
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have np : ‖(p : ℂ_[p])‖ = r := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]
  let c (k) : ℂ_[p] := y k
  let S := Metric.closedBall c r
  have add {a b : ℂ_[p]} {M : ℝ} (p : ‖a‖ ≤ M) (q : ‖b‖ ≤ M) : ‖a + b‖ ≤ M :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le p q)
  have co (z z' : Fin e → ℂ_[p]) (k) : ‖z k - z' k‖ ≤ dist z z' := by rw [← dist_eq_norm]; exact dist_le_pi_dist ..
  have one {z} (hz : z ∈ S) (f : MvPolynomial (Fin e) ℤ) : ‖aeval z f‖ ≤ 1 := by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using IsUltrametricDist.norm_intCast_le_one ℂ_[p] a
    | add f g a b => rw [map_add]; exact add a b
    | mul_X f k a =>
      simpa [c] using norm_mul_le_of_le a (add (((co z c k).trans hz).trans r1.le) (IsUltrametricDist.norm_intCast_le_one _ (y k)))
  have lip {z z'} (hz : z ∈ S) (hz' : z' ∈ S) (f : MvPolynomial (Fin e) ℤ) : ‖aeval z f - aeval z' f‖ ≤ dist z z' := by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add f g a b => rw [map_add, map_add, add_sub_add_comm]; exact add a b
    | mul_X f k a =>
      convert add (norm_mul_le_of_le (one hz (X k)) a) (norm_mul_le_of_le (one hz' f) (co z z' k)) using 1
      · congr 1; simp; ring
      · simp
  have small {z} (hz : z ∈ S) {f} (hf : f ∈ mx p y) : ‖aeval z f‖ ≤ r := by
    obtain ⟨t, ht⟩ := mem_maximalIdeal_iff_dvd_eval.1 hf
    have : ‖aeval c f‖ ≤ r := by
      rw [aeval_int, ht]; simpa using norm_mul_le_of_le np.le (IsUltrametricDist.norm_intCast_le_one _ t)
    simpa using add ((lip hz (Metric.mem_closedBall_self r0) f).trans hz) this
  have key {z z'} (hz : z ∈ S) (hz' : z' ∈ S) (k) : ‖aeval z (h k)‖ ≤ r ∧ ‖aeval z (h k) - aeval z' (h k)‖ ≤ r * dist z z' := by
    let P (f : MvPolynomial (Fin e) ℤ) := ‖aeval z f‖ ≤ r ∧ ‖aeval z f - aeval z' f‖ ≤ r * dist z z'
    have ad (f g) (a : P f) (b : P g) : P (f + g) := by
      simp only [P, map_add, add_sub_add_comm]; exact ⟨add a.1 b.1, add a.2 b.2⟩
    obtain ⟨f, hf, g, hg, eq⟩ := Submodule.mem_sup.1 (hh k)
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hg
    rw [← eq]
    refine ad _ _ ?_ ⟨?_, ?_⟩
    refine Submodule.mul_induction_on hf (fun a ha b hb => ⟨?_, ?_⟩) ad
    · simpa using norm_mul_le_of_le (small hz ha) (one hz b)
    · convert add (norm_mul_le_of_le (small hz ha) (lip hz hz' b)) (norm_mul_le_of_le (small hz' hb) (lip hz hz' a)) using 2
      simp only [map_mul]; ring
    · simpa using norm_mul_le_of_le np.le (one hz g)
    · simpa [← mul_sub] using norm_mul_le_of_le np.le (lip hz hz' g)
  let Φ (z : Fin e → ℂ_[p]) (k) := c k - aeval z (h k)
  have maps : Set.MapsTo Φ S S := fun z hz => (dist_pi_le_iff r0).2 fun k => by simpa [Φ] using (key hz hz k).1
  obtain ⟨z, hz, fix, -⟩ := ContractingWith.exists_fixedPoint' (K := ⟨r, r0⟩) Metric.isClosed_closedBall.isComplete maps
    ⟨r1, .of_dist_le_mul fun z z' => (dist_pi_le_iff (by positivity)).2 fun k =>
      ((dist_sub_left _ _ _).trans (dist_eq_norm _ _)).trans_le (key z.2 z'.2 k).2⟩
    (Metric.mem_closedBall_self r0) (edist_ne_top _ _)
  exact ⟨z, fun k => ⟨(co z c k).trans hz, congrFun fix k⟩⟩

end ShtukaTheory.Gluing.Points
