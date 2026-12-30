import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Operators
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.CauchyBounds

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {P Q : Type} [Leaf P] [Leaf Q] {𝕜 : Coef} {f f' : P → Cl} {x z : P} {m n R : ℕ} {B : ℝ≥0}

def taylorPoly (n : ℕ) (x : P) (f : P → Cl) (z : P) : Cl := ∑ d : Jet P n, jetOf n x f d * monomialAt x d.1 z

theorem taylorPoly_eq (n) (x : P) (f) : taylorPoly n x f = polyAt x (jetOf n x f) := rfl

theorem exists_isFn_taylorPoly (n) (x : P) (f) : ∃ 𝕜, IsFn 𝕜 (taylorPoly n x f) := exists_isFn_polyAt x _

@[simp] theorem jetOf_taylorPoly (n) (x : P) (f) : jetOf n x (taylorPoly n x f) = jetOf n x f := jetOf_polyAt ..

@[simp] theorem taylorPoly_zero (x : P) (f) : taylorPoly 0 x f = 0 := funext fun _ => Finset.sum_eq_zero fun d => nomatch d.2

theorem isLinear_taylorPoly (h : 𝕜.Has x) (n) : IsLinear 𝕜 (taylorPoly n x) where
  isFn a := isFn_polyAt h fun _ => a.coeff_mem h _
  add a b := by ext; simp [taylorPoly, jetOf, a.taylor_add b, add_mul, Finset.sum_add_distrib]
  smul _ a := by ext; simp [taylorPoly, jetOf, a.taylor_smul, mul_assoc, Finset.mul_sum]

theorem coeff_taylorPoly (n) (x : P) (f d) : (taylor x (taylorPoly n x f)).coeff d = if d.degree < n then (taylor x f).coeff d else 0 := by
  split_ifs with h
  · exact congrFun (jetOf_taylorPoly n x f) ⟨d, h⟩
  obtain ⟨𝕜, k⟩ := Jet.exists_has x
  have := (HasTaylor.sum (s := .univ) fun (e : Jet P n) _ => ((isFn_monomialAt k e.1).hasTaylor x).smul (jetOf n x f e)).eq
  rw [show taylor x (taylorPoly n x f) = _ from this, map_sum]
  exact Finset.sum_eq_zero fun e _ => by simp [MvPowerSeries.coeff_monomial_ne (show d ≠ e.1 from fun q => h (q ▸ e.2))]

theorem taylorPoly_eq_iff : taylorPoly n x f = taylorPoly n x f' ↔ jetOf n x f = jetOf n x f' :=
  ⟨fun h => by simpa using congrArg (jetOf n x) h, congrArg (polyAt x)⟩

theorem taylorPoly_eq_zero : taylorPoly n x f = 0 ↔ ∀ d, d.degree < n → (taylor x f).coeff d = 0 :=
  ⟨fun h d l => by simpa [h, l] using (coeff_taylorPoly n x f d).symm, fun h => funext fun _ => Finset.sum_eq_zero fun d _ => by simp [jetOf, h d.1 d.2]⟩

@[simp] theorem taylorPoly_taylorPoly (m n) (x : P) (f) : taylorPoly m x (taylorPoly n x f) = taylorPoly (m ⊓ n) x f := by
  obtain ⟨⟨𝕜, a⟩, 𝕜', b⟩ := And.intro (exists_isFn_taylorPoly m x (taylorPoly n x f)) (exists_isFn_taylorPoly (m ⊓ n) x f)
  rw [← (a.mono le_sup_left).taylor_inj (b.mono le_sup_right) x]; ext; simp [coeff_taylorPoly, ite_and]

theorem taylorPoly_mul (a : IsFn 𝕜 f) (b : IsFn 𝕜 f') (n x) : taylorPoly n x (f * taylorPoly n x f') = taylorPoly n x (f * f') := by
  obtain ⟨_, c⟩ := exists_isFn_taylorPoly n x f'
  rw [taylorPoly_eq_iff, Pi.mul_def, Pi.mul_def, ← jetMul_mulVec a c, ← jetMul_mulVec a b, jetOf_taylorPoly]

theorem taylor_term_le (m : f ∈ Sec 𝕜 (region P R) fun _ => B) (a : x ∈ region P R) (d z) :
    ‖(taylor x f).coeff d * monomialAt x d z‖₊ ≤ B * ((ℓ : ℝ≥0) ^ (R + 1) * ‖coord z - coord x‖₊) ^ d.degree := by
  have p := pow_pos ell_pos (R + 1)
  have l := mul_height_lt a ((inv_mul_lt_one₀ p).2 (pow_lt_pow_right₀ one_lt_ell R.lt_succ_self))
  have c := (m.1.cauchy l).1 (fun y k => m.2 y (disc_subset_region a l k)) d
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos p _)] at c
  grw [mul_pow, ← mul_assoc, ← c]; exact nnnorm_monomial_le (nnnorm_le_pi_nnnorm (coord z - coord x)) ..

theorem taylorPoly_le_pow (m : f ∈ Sec 𝕜 (region P R) fun _ => B) (a : x ∈ region P R) {s} (p : 1 ≤ s)
    (l : (ℓ : ℝ≥0) ^ (R + 1) * ‖coord z - coord x‖₊ ≤ s) (n) : ‖taylorPoly n x f z‖₊ ≤ B * s ^ n :=
  IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => (taylor_term_le m a d.1 z).trans (by grw [l, pow_le_pow_right₀ p d.2.le])

theorem taylorPoly_le (m : f ∈ Sec 𝕜 (region P R) fun _ => B) (a : x ∈ region P R) (b : z ∈ region P R) (n) :
    ‖taylorPoly n x f z‖₊ ≤ B * ((ℓ : ℝ≥0) ^ (2 * R + 1)) ^ n := by
  have : ‖coord z - coord x‖₊ ≤ ℓ ^ R := pi_nnnorm_le_iff.2 fun i => nnnorm_sub_le_of_le (b.1 i) (a.1 i)
  exact taylorPoly_le_pow m a (one_le_pow₀ one_lt_ell.le) (by grw [this]; exact le_of_eq (by ring)) n

theorem sub_taylorPoly_le (m : f ∈ Sec 𝕜 (region P R) fun _ => B) (a : x ∈ region P R) (b : z ∈ region P R) (n) :
    ‖f z - taylorPoly n x f z‖₊ ≤ B * ((ℓ : ℝ≥0) ^ (R + 1) * ‖coord z - coord x‖₊) ^ n := by
  obtain p | p := le_total 1 ((ℓ : ℝ≥0) ^ (R + 1) * ‖coord z - coord x‖₊)
  · exact nnnorm_sub_le_of_le (le_mul_of_le_of_one_le (m.2 z b) (one_le_pow₀ p)) (taylorPoly_le_pow m a p le_rfl n)
  have l : ‖coord z - coord x‖₊ * ℓ ^ R < 1 := lt_of_mul_lt_mul_right (a := (ℓ : ℝ≥0)) (by convert p.trans_lt one_lt_ell using 1 <;> ring) zero_le
  have s := m.1.hasSum_taylor (mul_height_lt a l) (y := z) (nnnorm_le_pi_nnnorm (coord z - coord x))
  have t : HasSum ((fun d => (taylor x f).coeff d * monomialAt x d z) ∘ ((↑) : {d : Var P →₀ ℕ | d.degree < n} → _)) (taylorPoly n x f z) :=
    hasSum_fintype (β := Jet P n) _
  exact nnnorm_le_of_hasSum (t.hasSum_iff_compl.1 s) fun d => (taylor_term_le m a d z).trans (by grw [pow_le_pow_right_of_le_one' p (not_lt.1 d.2)])

theorem taylorPoly_eq_zero_of_le (a : IsFn 𝕜 f) {r : ℝ≥0} (p : 0 < r) (h : ∀ z ∈ disc x r, ‖f z‖₊ ≤ B * ‖coord z - coord x‖₊ ^ n) :
    taylorPoly n x f = 0 := by
  obtain ⟨r', q, k⟩ := exists_radius x
  refine taylorPoly_eq_zero.2 fun d l => ?_
  rw [← nnnorm_eq_zero, ← le_zero_iff, ← mul_zero B]
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ≥0)) (continuous_const_mul B).continuousWithinAt ?_
  filter_upwards [Ioo_mem_nhdsGT p, Ioo_mem_nhdsGT q] with s u v
  have k : s * height x < 1 := by grw [v.2.le]; exact k
  refine le_of_mul_le_mul_right ((a.cauchy k).1 (fun y m => ?_) d) (pow_pos u.1 _)
  grw [h y (disc_mono u.2.le m), (pi_nnnorm_le_iff (x := coord y - coord x)).2 m, pow_le_pow_right_of_le_one' (radius_lt_one k).le l, pow_succ', mul_assoc]

theorem taylorPoly_comp (a : IsFn 𝕜 f) {φ : Q → P} (b : IsFn 𝕜 φ) (n y) : taylorPoly n y (taylorPoly n (φ y) f ∘ φ) = taylorPoly n y (f ∘ φ) := by
  obtain ⟨_, c⟩ := exists_isFn_taylorPoly n (φ y) f
  rw [taylorPoly_eq_iff, comp_def, comp_def, ← jetPull_mulVec b c, ← jetPull_mulVec b a, jetOf_taylorPoly]

theorem IsCount.taylorPoly_le {n : σ → ℕ} (c : IsCount n) (a : x ∈ region P R) (S) :
    ∃ t, ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region P R) 1, ∀ z ∈ region P S, ‖taylorPoly (n i) x f z‖₊ ≤ size t i := by
  refine (c.pow_le_size (1 ⊔ ℓ ^ (R + 1) * (ℓ ^ S + ‖coord x‖₊))).imp fun t h => h.mono fun i h 𝕜 f m z b => ?_
  exact (taylorPoly_le_pow (B := 1) m a le_sup_left (le_sup_of_le_right (by grw [nnnorm_sub_le, pi_nnnorm_le_iff.2 b.1])) _).trans ((one_mul _).trans_le h)

theorem isOper_taylorPoly {n : σ → ℕ} (c : IsCount n) (x : P) : IsOper fun i => taylorPoly (n i) x :=
  ⟨(eventually_atTop.1 (Coef.eventually_has x)).imp fun _ h => .of_forall fun _ 𝕜 l => isLinear_taylorPoly (h 𝕜 l) _, fun S =>
    (exists_region x).imp fun _ a => c.taylorPoly_le a S⟩

theorem tendsto_card_jet {n : σ → ℕ} {t : ℝ} (h : Tendsto (fun i => (n i / σ.N i : ℝ)) σ.𝒰 (𝓝 t)) (p : 0 < t) :
    Tendsto (fun i => (Fintype.card (Jet P (n i)) / σ.N i ^ Fintype.card (Var P) : ℝ)) σ.𝒰 (𝓝 (t ^ Fintype.card (Var P) / (Fintype.card (Var P)).factorial)) := by
  have k : Tendsto n σ.𝒰 atTop := (tendsto_natCast_atTop_iff (R := ℝ)).1 (by simpa [(σ.N_pos _).ne'] using h.pos_mul_atTop p σ.tendsto_cast)
  refine ((h.pow _).mul ((SteinbergRankThree.tendsto_card_jet (P := P)).comp k)).congr' ((k.eventually_gt_atTop 0).mono fun i p => ?_)
  simp only [comp, div_pow]; field_simp

theorem isProjection_taylorPoly {n : σ → ℕ} {t : ℝ} (h : Tendsto (fun i => (n i / σ.N i : ℝ)) σ.𝒰 (𝓝 t)) (p : 0 < t) (x : P) :
    IsProjection (fun i => taylorPoly (n i) x) (t ^ Fintype.card (Var P) / (Fintype.card (Var P)).factorial) := by
  classical
  obtain ⟨𝕜, k⟩ := Jet.exists_has x
  have e {n} (v : Jet P n → Cl) : ∑ d, v d • monomialAt x d.1 = polyAt x v := by ext; simp [polyAt]
  refine ⟨isOper_taylorPoly (.of_tendsto h) x, (exists_region x).imp fun _ => (IsCount.of_tendsto h).taylorPoly_le, 𝕜, fun i => Jet P (n i), inferInstance,
    fun _ d => monomialAt x d.1, tendsto_card_jet h p, .of_forall fun i => ⟨Fintype.linearIndependent_iff.2 fun v h d => ?_,
    fun d => ⟨isFn_monomialAt k _, ?_⟩, fun _ f _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, e _⟩⟩⟩
  · rw [← jetOf_polyAt x v, ← e, h]; simp [jetOf]
  · simp [taylorPoly_eq, ← e, Pi.single_apply]

theorem IsProjection.zero : IsProjection (0 : σ → (P → Cl) → P → Cl) 0 :=
  ⟨.zero, ⟨0, by simp⟩, ⊥, fun _ => Empty, inferInstance, 0, by simp, by simp⟩

theorem isProjection_hs {t : ℝ} (p : 0 ≤ t) (x : Hs) : IsProjection (fun i : σ => taylorPoly (expo t i) x) (t ^ 2 / 2) := by
  obtain rfl | q := p.eq_or_lt
  · convert IsProjection.zero (σ := σ) (P := Hs) using 1; exacts [by ext; simp, by simp]
  · exact isProjection_taylorPoly (tendsto_exponent_div p) q x

macro_rules | `(tactic| ordinary) => `(tactic| ordinary_by isOper_taylorPoly)

end SteinbergRankThree.Lam
