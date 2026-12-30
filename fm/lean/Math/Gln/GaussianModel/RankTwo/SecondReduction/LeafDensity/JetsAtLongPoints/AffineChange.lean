import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Dilation
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Cover.Taylor

noncomputable section
namespace RankTwoForms.Integers.Dense.Windows
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Polynomial Topology Finset Orbits Orbits.Galois
open Orbits.Cover (series isOper_series)
open ValuedField (red)
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {κ α β : Type} [Finite κ] {c d t : τ → Qbar} {a m : ℝ}
  {K : Lin} [Tensor K] [ValuedField K] {𝒜 : Ordinary Q R K} {x y : Row α 𝒜} {A : α → K.Sub Unit} {D D' : α →₀ ℝ}

theorem mass_embDomain (f : α ↪ β) : mass (D.embDomain f) = mass D := by
  simp only [mass, Finsupp.support_embDomain, sum_map, Finsupp.embDomain_apply_self]

theorem thin_embDomain (f : α ↪ β) (h : Thin a D) (z : 0 ≤ a) : Thin a (D.embDomain f) := fun k => by
  rw [Finsupp.embDomain_apply]; split; exacts [h _, ⟨le_rfl, z⟩]

theorem window_embDomain {γ : Type} {D : γ →₀ ℝ} {y : Row β 𝒜} {B} (f : γ ↪ α) (g : γ ↪ β) (h : ∀ k, x.pt (f k) = y.pt (g k)) (e : ∀ k, A (f k) = B (g k)) :
    x.window κ A (D.embDomain f) a m = y.window κ B (D.embDomain g) a m := by
  suffices ∀ n n', n = n' → 𝒜.res.window κ (red (x.relations (Fin n) A (D.embDomain f))) a m = 𝒜.res.window κ (red (y.relations (Fin n') B (D.embDomain g))) a m from
    this _ _ (by simp only [mass_embDomain])
  rintro n _ rfl
  unfold Row.relations Row.root
  simp only [Finsupp.support_embDomain, inf_map, Function.comp_def, Finsupp.embDomain_apply_self, h, e]

variable [PolyClosed R]

theorem exists_head (h : (fun i => C (t i)) ∈ powerSeqs R) (e : τ → ℕ) : ∃ T U, IsOper R T ∧ IsOper R U ∧ ∀ i f, (T i f).degree ≤ f.degree ∧
    f.comp (X + C (t i)) = T i f + C (t i) ^ e i * U i f ∧ ∀ x n, (X - C x) ^ (n + e i) ∣ f → (X - C x) ^ n ∣ T i f := by
  have ite {p : τ → Prop} [DecidablePred p] {f g} (h : IsPoly R f) (k : IsPoly R g) : IsPoly R fun i => if p i then f i else g i :=
    (τ.𝒰.em p).elim (fun e => h.congr (e.mono fun _ e => by simp [e])) fun e => k.congr (e.mono fun _ e => by simp [e])
  refine ⟨_, _, isOper_series (w := fun i r => if r < e i then C (t i) ^ r else 0) X_mem_powerRing fun r s => ite (h s) .zero,
    isOper_series (w := fun i r => if r < e i then 0 else C (t i) ^ (r - e i)) X_mem_powerRing fun r s =>
      ite .zero (h (s.mono (.of_forall fun _ => Nat.sub_le ..))), fun i f => ⟨(degree_sum_le ..).trans (Finset.sup_le fun r _ => ?_), ?_, ?_⟩⟩
  · have : (taylor X (f.map C)).coeff r = hasseDeriv r f := f.induction_on' (by simp +contextual) fun n a => by
      simp [coeff_X_add_C_pow, ← C_mul_X_pow_eq_monomial (n := n - r)]; ring
    dsimp only; split_ifs
    · rw [this, ← C_pow, mul_comm, ← smul_eq_C_mul]
      exact (degree_smul_le ..).trans ((degree_le_iff_coeff_zero ..).2 fun n l => by
        rw [hasseDeriv_coeff, coeff_eq_zero_of_degree_lt (l.trans_le (by norm_cast; omega)), mul_zero])
    · simp
  · rw [comp, ← eval_map, add_comm, ← taylor_eval, eval_eq_sum]
    simp only [series, sum_def, Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    split_ifs with l
    · simp
    · rw [← pow_sub_mul_pow (C (t i)) (not_lt.1 l)]; ring
  · rintro x n ⟨g, rfl⟩
    refine dvd_sum fun r _ => ?_
    dsimp only; split_ifs with l
    · refine Dvd.dvd.mul_right ?_ _
      rw [Polynomial.map_mul, taylor_mul, coeff_mul]
      refine dvd_sum fun p m => Dvd.dvd.mul_right ?_ _
      rw [show taylor X (((X - C x) ^ (n + e i) : Qbar[X]).map C) = (X + C (X - C x)) ^ (n + e i) by simp [add_sub_assoc], coeff_X_add_C_pow]
      exact (pow_dvd_pow _ (by have := mem_antidiagonal.1 m; omega)).mul_right _
    · simp

theorem isOper_comp {g} (h : g ∈ powerSeqs R) : IsOper R fun i p => p.comp (g i) := .of_monomials (fun _ => ⟨by simp, by simp⟩) fun _ s => by simpa using h s

variable [Q.Linear] (o : ∀ k, On 𝒜.sitesᶜ (A k)) (z : 0 ≤ D)
include o z

theorem oper_mem_relations {T} (h : IsOper R T) (l : ∀ i p, (T i p).degree ≤ p.degree) (le : D ≤ D')
    (dvd : ∀ k ∈ D.support, ∀ᶠ i in τ.𝒰, ∀ p, x.root k (D' k) i ∣ p → y.root k (D k) i ∣ T i p) (u) (w : u ∈ x.relations κ A D') :
    𝒜.oper κ κ T u ∈ y.relations κ A D := y.mem_relations.2 fun k m => by
  have p := x.isMonic_root k (z.trans le k)
  have q := y.isMonic_root k (z k)
  have := 𝒜.oper_mem (κ' := κ) (q.rem.comp h) (𝒜.stable (o k)) (x.mem_relations.1 w k (by simpa using ((z k).lt_of_ne' (by simpa using m) |>.trans_le (le k)).ne'))
  rwa [𝒜.oper_rem (q.rem.comp h) p, 𝒜.oper_congr ((q.rem.comp h).comp p.rem) ((dvd k m).mono fun i d p => modByMonic_eq_of_dvd_sub (q.monic i)
    ((h.linear i).map_sub .. ▸ d _ (dvd_modByMonic_sub p _))), ← 𝒜.oper_oper q.rem h l] at this

variable (hc : (fun i => C (c i)) ∈ powerSeqs R) (ht : (fun i => C (t i)) ∈ powerSeqs R) (small : ∀ θ > 0, 𝒜.res.Kills fun i => t i ^ Q.len θ i)
  (pt : ∀ k, ∀ᶠ i in τ.𝒰, x.pt k i = c i * y.pt k i - t i)
include hc ht small pt

theorem red_le_stretch (fit : mass D < Nat.card κ) : red (x.relations κ A D) ≤ (𝒜.res.oper κ κ (stretch c)).preimage (red (y.relations κ A D)) := by
  have key {η : ℝ} (p : 0 < η) : red (x.relations κ A (D + η • D)) ≤ (𝒜.res.oper κ κ (stretch c)).preimage (red (y.relations κ A D)) := by
    obtain ⟨θ, q, thick⟩ := ((eventually_all_finset D.support).2 fun k m => eventually_le_nhds (mul_pos p ((z k).lt_of_ne' (by simpa using m)))).exists_gt
    obtain ⟨T, U, hT, hU, h⟩ := exists_head ht (Q.len θ)
    have s : IsOper R fun i p => p.comp (C (c i) * X + C (-t i)) := by simpa using isOper_comp (add_mem (mul_mem hc X_mem_powerSeqs) (neg_mem ht))
    rw [𝒜.res.oper_eq_of_kills (T := stretch c) (small θ q) (s.comp hT) (s.comp hU) (.of_forall fun i f => by
      rw [stretch, show C (c i) * X + C 0 = (X + C (t i)).comp (C (c i) * X + C (-t i)) by rw [add_comp, X_comp, C_comp, add_assoc, ← C_add, neg_add_cancel],
        ← comp_assoc, (h i f).2.1]; simp)]
    refine fun _ w => Lin.Map.mem_preimage.2 (𝒜.oper_mem_red (s.comp hT) (oper_mem_relations o z (s.comp hT) (fun i f => (Acts.degree_affine_le ..).trans (h i f).1)
      (le_add_of_nonneg_right (smul_nonneg p.le z)) fun k m => (pt k).mono fun i e f d => ?_) w)
    obtain ⟨g, d⟩ := (h i f).2.2 _ (Q.len (D k) i) ((pow_dvd_pow _ (Nat.le_floor (by
      push_cast; grw [Width.len, Width.len, Nat.floor_le (mul_nonneg (z k) (by simp)), Nat.floor_le (by positivity), thick k m]; simp [add_mul]))).trans d)
    rw [d, mul_comp, pow_comp]
    exact (pow_dvd_pow_of_dvd ⟨C (c i), by simp [e]; ring⟩ _).mul_right _
  have t (a b : ℝ) : Tendsto (a + · * b) (𝓝[>] 0) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine excess_eq_zero₂.1 ((ge_of_tendsto (t 0 (∑ k ∈ D.support, D k * (1 - rk (A k)))) ?_).antisymm (exc_nonneg ..))
  filter_upwards [(t _ (mass D)).eventually_le_const fit, self_mem_nhdsWithin] with η l (p : 0 < η)
  have le : D ≤ D + η • D := le_add_of_nonneg_right (smul_nonneg p.le z)
  have s : (D + η • D).support = D.support := by nth_rw 1 [← one_smul ℝ D, ← add_smul]; exact Finsupp.support_smul_eq (by positivity)
  grw [← key p, excess_of_ge₂ (red.mono (x.relations_anti o z le)), Spec.rk_eq, Spec.rk_eq, x.rk_relations o z fit.le,
    x.rk_relations o (z.trans le) (by simpa [mass, s, sum_add_distrib, Finset.mul_sum] using l)]
  simp [s, add_mul, sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem window_le_stretch (u : ∀ ⦃n : τ → ℕ⦄, Short n → R fun i => d i ^ n i) (e : ∀ᶠ i in τ.𝒰, d i * c i = 1) (ha : 0 ≤ a) (hm : 0 ≤ m) (fit : m ≤ Nat.card κ) :
    x.window κ A D a m ≤ (𝒜.res.oper κ κ (stretch c)).preimage (y.window κ A D a m) := by
  obtain ⟨n, l⟩ := exists_nat_gt (mass D)
  rw [← Nat.card_fin n] at l
  rw [x.window_eq z l.le o ha hm fit, y.window_eq z l.le o ha hm fit]
  exact fun _ w => Lin.Map.mem_preimage.2 (stretch_mem_window ((isOper_comp (mul_mem hc X_mem_powerSeqs)).congr (by simp [stretch])) u e _ (y.isIdeal_red z l.le o)
    (by positivity) (fun _ w => Lin.Map.mem_preimage.1 (red_le_stretch o z hc ht small pt l w)) w)

end RankTwoForms.Integers.Dense.Windows
