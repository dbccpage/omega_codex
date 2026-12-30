import Gln.GaussianModel.SteinbergRankThree.Lamination.Functions.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main

noncomputable section

namespace SteinbergRankThree.Lam
open GaussianFoundations Maass RankTwoForms Half Filter Finset
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {n : σ → ℕ}

theorem monomialAt_mul_monomialAt (x : P) (d e y) : monomialAt x d y * monomialAt x e y = monomialAt x (d + e) y := by
  simp [monomialAt, pow_add, prod_mul_distrib]

theorem isMult_monomialAt_of_degree_eq {μ : σ → Var P →₀ ℕ} {a} (h : ∀ᶠ i in σ.𝒰, (μ i).degree = expo a i) (x : P) : IsMult fun i => monomialAt x (μ i) :=
  IsMult.prod fun v _ => ((isFn_coord (𝕜 := ⊥) v).isMult.sub (.const _)).power ((IsCount.expo a).mono (h.mono fun i h => h ▸ Finsupp.le_degree v (μ i)))

theorem isOper_reindex {α : σ → Type} (S : ∀ i, Finset (α i)) {d e : ∀ i, α i → Var P →₀ ℕ} (c : IsCount n)
    (l : ∀ᶠ i in σ.𝒰, ∀ a, (d i a).degree ≤ n i ∧ (e i a).degree ≤ n i) (x : P) :
    IsOper fun i f y => ∑ a ∈ S i, (Half.taylor x f).coeff (d i a) * monomialAt x (e i a) y := by
  refine ⟨(eventually_atTop.1 (Coef.eventually_has x)).imp fun _ h => .of_forall fun i 𝕜 k => ⟨fun a => ?_, fun a b => ?_, fun _ a => ?_⟩, fun R' => ?_⟩
  · exact IsFn.sum fun _ _ => (isFn_const (a.coeff_mem (h 𝕜 k) _)).mul (isFn_monomialAt (h 𝕜 k) _)
  · ext; simp [a.taylor_add b, add_mul, sum_add_distrib]
  · ext; simp [a.taylor_smul, mul_assoc, mul_sum]
  obtain ⟨R, r⟩ := exists_region x
  refine ⟨R, (c.pow_le_size (ℓ ^ (R + 1) * (1 ⊔ (ℓ ^ R' + ‖coord x‖₊)))).imp fun t h => (h.and l).mono fun i h 𝕜 f m y b => ?_⟩
  refine le_trans (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun a _ => ?_) h.1
  rw [nnnorm_mul, mul_pow]
  refine mul_le_mul' (le_trans ?_ (pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) (h.2 a).1)) (le_trans ?_ (pow_le_pow_right₀ le_sup_left (h.2 a).2))
  · have p := pow_pos ell_pos (R + 1)
    have l := mul_height_lt r ((inv_mul_lt_one₀ p).2 (pow_lt_pow_right₀ one_lt_ell R.lt_succ_self))
    have c : _ ≤ (1 : ℝ≥0) := (m.1.cauchy l).1 (fun y k => m.2 y (disc_subset_region r l k)) (d i a)
    rwa [inv_pow, mul_inv_le_iff₀ (pow_pos p _), one_mul] at c
  rw [monomialAt, nnnorm_prod, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum]
  exact prod_le_prod fun v _ => by grw [nnnorm_pow, nnnorm_sub_le, b.1 v, nnnorm_le_pi_nnnorm (coord x) v, ← le_sup_right]

theorem exists_monomials {a s : ℝ} (p : 0 ≤ a) (q : 0 < s) : ∃ (n : ℕ) (μ : Fin n → σ → Var Hs →₀ ℕ), n ≤ a / s + 2 ∧
    (∀ j, ∀ᶠ i in σ.𝒰, (μ j i).degree = expo a i) ∧ ∀ᶠ i in σ.𝒰, ∀ d : Var Hs →₀ ℕ, expo (a + s) i ≤ d.degree → ∃ j, μ j i ≤ d := by
  let μ (j : ℕ) (i : σ) : Fin 2 →₀ ℕ := .single 0 (j * expo s i ⊓ expo a i) + .single 1 (expo a i - j * expo s i)
  refine ⟨⌈a / s⌉₊ + 1, (μ ·), by push_cast; linarith [Nat.ceil_lt_add_one (div_nonneg p q.le)], fun j => .of_forall fun i => ?_, ?_⟩
  · change (μ j i).degree = _; simp only [μ, map_add, Finsupp.degree_single]; omega
  filter_upwards [scaledExponent_add p q.le, scaledExponent_pos q, eventually_exponent_nat_mul ⌈a / s⌉₊ s, scaledExponent_mono ((div_le_iff₀ q).1 (Nat.le_ceil (a / s)))] with i e o f l
  intro (d : Fin 2 →₀ ℕ) (h : _ ≤ Finsupp.degree (σ := Fin 2) d)
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at h
  suffices ∃ j ≤ ⌈a / s⌉₊, μ j i ≤ d from let ⟨j, a, b⟩ := this; ⟨⟨j, by omega⟩, b⟩
  obtain k | k := le_total (expo a i) (d 0)
  · exact ⟨_, le_rfl, by simp [μ, Finsupp.le_def, Fin.forall_fin_two]; omega⟩
  have := Nat.div_mul_le_self (d 0) (expo s i); have := Nat.lt_div_mul_add (a := d 0) o
  exact ⟨d 0 / expo s i, Nat.le_of_mul_le_mul_right (by omega) o, by simp [μ, Finsupp.le_def, Fin.forall_fin_two]; omega⟩

namespace Jets
variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] (J : Jets K P) (x : P)

theorem exists_divisions {κ : Type} [Fintype κ] {μ : κ → σ → Var P →₀ ℕ} {a r : ℝ} (e : ∀ j, ∀ᶠ i in σ.𝒰, (μ j i).degree = expo a i)
    (h : ∀ᶠ i in σ.𝒰, ∀ d : Var P →₀ ℕ, expo r i ≤ d.degree → ∃ j, μ j i ≤ d) (τ : ℝ) : ∃ A : κ → σ → _, (∀ j, IsOper (A j)) ∧
      J.app (fun i => taylorPoly (expo τ i) x) = J.app (fun i => taylorPoly (expo τ i) x) * J.app (fun i => taylorPoly (expo r i) x) +
        ∑ j, J.mul (fun i => monomialAt x (μ j i)) * J.app (A j) := by
  classical
  let c (i : σ) (d : Var P →₀ ℕ) : Option κ := if h : expo r i ≤ d.degree ∧ ∃ j, μ j i ≤ d then h.2.choose else none
  have o (j) := isOper_reindex (fun i => {d : Jet P (expo τ i) | c i d.1 = some j}) (d := fun _ d => d.1) (e := fun i d => d.1 - μ j i) (.expo τ)
    (.of_forall fun i d => ⟨d.2.le, (Finsupp.degree_mono tsub_le_self).trans d.2.le⟩) x
  have t (r) := isOper_taylorPoly (σ := σ) (.expo r) x
  have m (j) := (isMult_monomialAt_of_degree_eq (e j) x).isOper
  refine ⟨_, o, ?_⟩
  simp only [Jets.mul, ← app_comp (m _) (o _), ← app_comp (t τ) (t r)]
  rw [← app_sum fun j _ => (m j).comp (o j), ← sub_eq_iff_eq_add', ← app_sub (t τ) ((t τ).comp (t r))]
  refine app_congr ((t τ).sub ((t τ).comp (t r))) ((IsOper.sum fun j (_ : j ∈ univ) => (m j).comp (o j)).congr (.of_forall fun _ _ _ _ => by ext; simp))
    (h.mono fun i h f _ => funext fun y => ?_)
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.mul_apply, mul_sum, sum_filter]
  rw [sum_comm, taylorPoly, taylorPoly, ← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [jetOf, coeff_taylorPoly]
  obtain l | l := lt_or_ge d.1.degree (expo r i)
  · simp [c, l, l.not_ge]
  have k := h _ l
  simp [c, l, k, l.not_gt, mul_left_comm (monomialAt ..), monomialAt_mul_monomialAt, add_tsub_cancel_of_le k.choose_spec]

theorem exists_division {μ : σ → Var P →₀ ℕ} {a t : ℝ} (e : ∀ᶠ i in σ.𝒰, (μ i).degree = expo a i) (p : 0 ≤ a) (q : 0 ≤ t) :
    ∃ A : σ → _, IsOper A ∧ ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → A i (taylorPoly (expo (t + a) i) x (monomialAt x (μ i) * f)) = taylorPoly (expo t i) x f := by
  have l : ∀ᶠ i in σ.𝒰, ∀ d : Jet P (expo t i), (μ i + d.1).degree < expo (t + a) i :=
    (e.and (scaledExponent_add q p)).mono fun i h d => by have := d.2; rw [map_add]; omega
  refine ⟨_, isOper_reindex (fun i => univ (α := Jet P (expo t i))) (.expo (t + a))
    (l.mono fun i l d => ⟨(l d).le, (Finsupp.degree_mono le_add_self).trans (l d).le⟩) x, l.mono fun i l 𝕜 f h => funext fun y => sum_congr rfl fun d _ => ?_⟩
  obtain ⟨𝕜', k, o⟩ := ((Coef.eventually_has x).and (eventually_ge_atTop 𝕜)).exists
  rw [coeff_taylorPoly, ite_eq_left (l d), (isFn_monomialAt k _).taylor_mul (h.mono o), taylor_monomialAt, MvPowerSeries.coeff_add_monomial_mul, one_mul]; rfl

theorem taylor_mul_monomial {μ : σ → Var P →₀ ℕ} {a t : ℝ} (e : ∀ᶠ i in σ.𝒰, (μ i).degree = expo a i) (l : t ≤ a) :
    J.app (fun i => taylorPoly (expo t i) x) * J.mul (fun i => monomialAt x (μ i)) = 0 := by
  have o := isOper_taylorPoly (σ := σ) (.expo t) x
  have m := (isMult_monomialAt_of_degree_eq e x).isOper
  rw [Jets.mul, ← app_comp o m, ← app_zero]
  refine app_congr (o.comp m) .zero ((e.and (scaledExponent_mono l)).mono fun i e f h => taylorPoly_eq_zero.2 fun d l => ?_)
  obtain ⟨𝕜, k⟩ := Jet.exists_has x
  rw [(isFn_monomialAt k _).taylor_mul (h.mono bot_le), taylor_monomialAt, MvPowerSeries.coeff_monomial_mul,
    ite_eq_right fun k => by have := Finsupp.degree_mono k; omega]

end Jets
end SteinbergRankThree.Lam
