import Gln.GaussianModel.Varieties.YoungSymmetricGroup.Garnir
import Gln.GaussianModel.Varieties.YoungSymmetricGroup.RootPerturbation
import Gln.GaussianModel.Varieties.YoungSymmetricGroup.ZetaFunctionPade
import Gln.GaussianModel.Varieties.YoungSymmetricGroup.EigenvalueRigidity

noncomputable section

namespace GaussianVarieties.Young
open Finset Filter Topology Asymptotics MvPolynomial

variable {ι J R S : Type*} [CommRing R] [CommRing S] {w : ι → ℕ} {ρ a b : J → ℝ} {l : Filter J} {x : J → ι → ℂ} {f g : MvPolynomial ι ℝ} {s t : Finset ι}

variable (w ρ) in
def Below (f : MvPolynomial ι ℝ) (b : J → ℝ) : Prop := ∀ d ∈ f.support, ∀ j, ‖ρ j‖ ^ d.weight w ≤ b j

theorem Below.prod {f : ι → MvPolynomial ι ℝ} {b : ι → J → ℝ} (h : ∀ i ∈ s, Below w ρ (f i) (b i)) : Below w ρ (∏ i ∈ s, f i) (∏ i ∈ s, b i ·) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp [Below]
  | cons i s _ ih =>
    simp only [prod_cons, forall_mem_cons] at h ⊢
    intro d a j
    obtain ⟨d, m, e, n, rfl⟩ := mem_add.1 (support_mul _ _ a)
    rw [map_add, pow_add]
    exact mul_le_mul (h.1 _ m j) (ih h.2 _ n j) (by positivity) (le_trans (by positivity) (h.1 _ m j))

theorem coeff_factors (x : ι → R) (k : ℕ) : (factors s x).coeff k = esym s (-x) k := by
  simp only [factors, sub_eq_add_neg, ← neg_mul, ← map_neg, prod_one_add, prod_mul_distrib, ← map_prod, prod_const, map_sum, PowerSeries.coeff_C_mul_X_pow,
    esym, powersetCard_eq_filter, sum_filter, eq_comm (a := k), Pi.neg_apply]

variable [Fintype ι]

theorem IsZeta.mul_factors {H : PowerSeries R} {p : ℕ → R} (h : IsZeta H p) (x : ι → R) : IsZeta (H * factors {i | Even (w i)} x)
    (fun n => p n - power w x (n + 1) + ∑ i with ¬Even (w i), -x i ^ (n + 1)) := by
  convert h.mul (isZeta_factors _ x) using 2 with n
  simp [power, neg_one_pow_eq_ite, sum_ite, -Nat.not_even_iff_odd]; ring

variable (ρ3 : ∀ j, 3 ≤ ρ j) (hx : ∀ j i, ‖x j i‖ = ρ j ^ w i) {N : J → ℕ → ℂ}

variable (w ρ l x N) in
def Traces : Prop := ∀ m > 0, ∀ (c : Equiv.Perm (Fin m) → ℝ) (W : ℕ), (∀ f, W ≤ ∑ k, w (f k) → Kills w c f) →
  (fun j => ∑ σ, c σ • (cyc (N j) σ - cyc (power w (x j)) σ)) =o[l] fun j => ∑ v ∈ range W, ρ j ^ v

include ρ3

theorem Traces.isLittleO (T : Traces w ρ l x N) {g : MvPolynomial ℕ ℝ} (h : Below w ρ (char w g) b) :
    (fun j => aeval (fun n => N j (n + 1)) g - aeval (x j) (char w g)) =o[l] b := by
  let W := (char w g).support.sup (·.weight w + 1)
  obtain ⟨s, c, k, e⟩ := exists_index_kills (w := w) (W := W) g fun d a => notMem_support_iff.1 fun m =>
    a.not_gt (le_sup (f := fun d : ι →₀ ℕ => d.weight w + 1) m)
  refine .trans_isBigO (g := fun j => ∑ v ∈ range W, ρ j ^ v) ?_ (.fun_sum fun v m => .of_norm_le fun j => ?_)
  · have (j : J) (n) : aeval (x j) (power w (X (R := ℝ)) n) = power w (x j) n := by simp [power]
    simp only [e, map_sum, char, aeval_index, map_smul, map_cyc, this, ← sum_sub_distrib, ← smul_sub]
    refine .fun_sum fun m a => ?_
    obtain rfl | m0 := m.eq_zero_or_pos
    exacts [by simp, T m m0 _ W (k m a)]
  · obtain ⟨d, m, a⟩ := Finset.lt_sup_iff.1 (mem_range.1 m)
    exact (norm_pow ..).trans_le ((pow_le_pow_right₀ (by grw [← Real.le_norm_self, ← ρ3]; norm_num) (by omega)).trans (h d m j))

include hx

theorem Traces.factors (T : Traces w ρ l x N) (ne : ∀ i ∈ s, ∀ k ∈ t, w k ≠ w i) {r : Finset ι} {F : PowerSeries (MvPolynomial ℕ ℝ)}
    (e : F.map (char w).toRingHom = .C (∏ i ∈ s, ∏ k ∈ t, (X k - X i)) * factors r X) {U : Set ℂ} (hU : U ∈ 𝓝 1) (n : ℕ) :
    ∀ᶠ j in l, ∃ c ≠ 0, ∃ u : ι → ℂ, (∀ i, u i ∈ U) ∧ c = aeval (fun n => N j (n + 1)) (F.coeff 0) ∧
      .X ^ n ∣ F.map (aeval fun n => N j (n + 1)).toRingHom - .C c * factors r (x j * u) := by
  have ρ0 (j) : 0 < ρ j := by linarith [ρ3 j]
  have x0 (j i) : x j i ≠ 0 := norm_pos_iff.1 (hx j i ▸ pow_pos (ρ0 j) _)
  have bX (i) : Below w ρ (X i) (‖x · i‖) := by simp [Below, support_X, Finsupp.weight_single, hx, abs_of_pos (ρ0 _)]
  have far {i k} (h : w k ≠ w i) (j) : ‖x j k‖ ≤ 2 * ‖x j k - x j i‖ := by
    have {i k} (h : w k < w i) : 3 * ‖x j k‖ ≤ ‖x j i‖ := by grw [ρ3 j, hx, hx, ← pow_succ']; exact pow_le_pow_right₀ (by linarith [ρ3 j]) h
    have a := abs_le.1 (abs_norm_sub_norm_le (x j k) (x j i))
    rcases h.lt_or_gt with h | h <;> linarith [this h, norm_nonneg (x j k)]
  let D (j) := ∏ i ∈ s, ∏ k ∈ t, (x j k - x j i)
  have D0 (j) : D j ≠ 0 := prod_ne_zero_iff.2 fun i a => prod_ne_zero_iff.2 fun k b h => by simpa [h, x0] using far (ne i a k b) j
  classical
  have bD := Below.prod fun i a => Below.prod fun k b => show Below w ρ (X k - X i) (fun j => 2 * ‖x j k - x j i‖) from fun d m j =>
    (mem_union.1 (support_sub _ _ _ m)).elim (fun m => (bX k d m j).trans (far (ne i a k b) j))
      fun m => (bX i d m j).trans ((far (ne i a k b).symm j).trans_eq (by rw [norm_sub_rev]))
  refine (eventually_roots hU (s := r) (x := -x) (by simpa using x0) (b := fun j k => (D j)⁻¹ * aeval (fun n => N j (n + 1)) (F.coeff k)) (fun k => ?_) n).mono ?_
  · have : Below w ρ (char w (F.coeff k)) fun j => (2 ^ #t) ^ #s * (‖D j‖ * esym r (‖x j ·‖) k) := fun d m j => by
      rw [show char w (F.coeff k) = _ from congr(($e).coeff k), PowerSeries.coeff_C_mul, coeff_factors] at m
      obtain ⟨d, md, e, n, rfl⟩ := mem_add.1 (support_mul _ _ m)
      obtain ⟨q, a, n⟩ := mem_biUnion.1 (support_sum n)
      grw [map_add, pow_add, bD d md j, Below.prod (fun i _ d m => bX i d (by simpa using m)) e n j]
      beta_reduce
      grw [single_le_sum (f := fun q => ∏ i ∈ q, ‖x j i‖) (fun _ _ => by positivity) a]
      simp [D, esym, prod_mul_distrib, mul_assoc]
    refine ((isBigO_refl (fun j => (D j)⁻¹) l).norm_right.mul_isLittleO (T.isLittleO ρ3 this).of_const_mul_right).congr (fun j => ?_) (by simp [D0])
    rw [show char w (F.coeff k) = _ from congr(($e).coeff k), PowerSeries.coeff_C_mul, coeff_factors, map_mul, show aeval (x j) (∏ i ∈ s, _) = D j by simp [D]]
    simp [mul_sub, D0, esym]
  rintro j ⟨b0, u, m, h⟩
  refine ⟨_, right_ne_zero_of_mul b0, u, m, rfl, PowerSeries.X_pow_dvd_iff.2 fun k a => ?_⟩
  rw [map_sub, PowerSeries.coeff_C_mul]
  simpa [sub_eq_zero, coeff_factors, mul_assoc, D0] using h k a

theorem Traces.near (T : Traces w ρ l x N) {U : Set ℂ} (hU : U ∈ 𝓝 1) (n : ℕ) :
    ∀ᶠ j in l, ∃ u : ι → ℂ, (∀ i, u i ∈ U) ∧ ∀ k < n, N j (k + 1) = power w (x j * u) (k + 1) := by
  obtain ⟨H, z⟩ : ∃ H, IsZeta H (X (R := ℝ)) := ⟨_, isZeta_newton _⟩
  have e : H.map (char w).toRingHom * Young.factors {i | Even (w i)} X = Young.factors {i | ¬Even (w i)} X :=
    ((z.map _).mul_factors _).unique (by convert isZeta_factors _ _ using 2; simp [char])
  obtain ⟨F, h⟩ := exists_denominator _ X_ne_zero e
  have ne : ∀ i ∈ ({i | Even (w i)} : Finset ι), ∀ k ∈ ({i | ¬Even (w i)} : Finset ι), w k ≠ w i := by grind
  filter_upwards [T.factors ρ3 hx ne h hU (n + 1), T.factors ρ3 hx ne (F := H * F) (by rw [map_mul, h, mul_left_comm, e]) hU (n + 1)]
  rintro j ⟨c, c0, u, mu, hc, P⟩ ⟨c', -, v, mv, hc', Q⟩
  obtain rfl : c = c' := by simp [hc, hc', z.1]
  let y (i) := if Even (w i) then u i else v i
  refine ⟨y, by grind, fun k a => ?_⟩
  have := ((z.map (aeval fun n => N j (n + 1)).toRingHom).mul_factors (w := w) (x j * y)).eq_of_dvd (isZeta_factors {i | ¬Even (w i)} (x j * y)) ?_ a
  · simpa [sub_eq_zero] using this
  rw [← (c0.isUnit.map PowerSeries.C).dvd_mul_left, show Young.factors {i | Even (w i)} (x j * y) = Young.factors _ (x j * u) from prod_congr rfl (by simp +contextual [y]),
    show Young.factors {i | ¬Even (w i)} (x j * y) = Young.factors _ (x j * v) from prod_congr rfl (by simp +contextual [y, -Nat.not_even_iff_odd])]
  convert Q.sub (P.mul_left (H.map (aeval fun n => N j (n + 1)).toRingHom)) using 1
  rw [map_mul]; ring

theorem eventually_eq (T : ∀ e : J → ℕ, (∀ j, 0 < e j) → Traces w (fun j => ρ j ^ e j) l (fun j i => x j i ^ e j) fun j n => N j (e j * n)) :
    ∀ᶠ j in l, ∀ n > 0, N j n = power w (x j) n := by
  obtain ⟨n, ε, ε0, H⟩ := exists_expand w
  have (j : J) : ∃ e > 0, Near w (x j) (N j) n ε e → ∀ e > 0, Near w (x j) (N j) n ε e := by
    by_contra! h
    obtain ⟨e, e0, a⟩ := (h 1 one_pos).2
    exact a (h e e0).1
  choose e e0 h using this
  filter_upwards [(T e e0).near (fun j => (ρ3 j).trans (le_self_pow₀ (by linarith [ρ3 j]) (e0 j).ne')) (fun j i => by rw [norm_pow, hx, pow_right_comm])
    (Complex.exp_zero ▸ Complex.isOpenMap_exp.image_mem_nhds (Metric.closedBall_mem_nhds 0 ε0)) n] with j ⟨u, m, a⟩
  choose v m hv using m
  refine H _ _ _ (ρ3 j) (hx j) (h j ⟨v, by simpa using m, ?_⟩)
  rintro (_ | k) k0 b
  exacts [absurd rfl k0.ne, by simpa only [hv, Pi.mul_def] using a k b]

end GaussianVarieties.Young
