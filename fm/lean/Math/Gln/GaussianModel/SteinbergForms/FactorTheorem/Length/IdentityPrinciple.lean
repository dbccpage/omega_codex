import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.Polydiscs
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Integers

noncomputable section
namespace SteinbergForms.Length
open Filter Topology SteinbergRankThree.Half Set
open scoped NNReal

theorem exists_apart {α : Type*} {r : α → α → Prop} (refl : ∀ a, r a a) (symm : ∀ a b, r a b → r b a) (s : Finset α) :
    ∃ t ⊆ s, (∀ a ∈ t, ∀ b ∈ t, r a b → a = b) ∧ ∀ a ∈ s, ∃ b ∈ t, r a b := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨∅, by simp⟩
  | insert a s _ i =>
    obtain ⟨t, sub, p, c⟩ := i
    by_cases h : ∃ b ∈ t, r a b
    · exact ⟨t, by grind, p, by grind⟩
    · exact ⟨insert a t, by grind, by grind, by grind⟩

variable [SteinbergRankThree.Datum] {P : Type} [Leaf P] {U : Set P} {u : ℝ → P → ℝ} {R : ℕ} {κ : ℝ} {z : P}

theorem exists_param (𝕜 : Coef) : ∃ π : 𝕜.int, ∀ c ∈ 𝕜.int, ‖c‖ < 1 ↔ ‖c‖ ≤ ‖π.1‖ :=
  (IsPrincipalIdealRing.principal (IsLocalRing.maximalIdeal 𝕜.int)).1.imp fun π e c m => by
    have := (SetLike.ext_iff.1 e ⟨c, m⟩).trans Ideal.mem_span_singleton
    simpa [isUnit_iff_dvd_one, Coef.dvd_iff, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe] using this

theorem exists_digits (𝕜 : Coef) : ∃ π ∈ 𝕜, ∃ S : Finset Cl, ‖π‖ < 1 ∧ (ℓ : ℝ)⁻¹ ≤ ‖π‖ ∧ (∀ a ∈ S, a ∈ 𝕜.int) ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ‖a - b‖ = 1) ∧
    ∀ b ∈ 𝕜.int, ∃ a ∈ S, ‖b - a‖ ≤ ‖π‖ := by
  obtain ⟨π, k⟩ := exists_param 𝕜
  obtain ⟨S, i, c⟩ := exists_residues 𝕜
  obtain ⟨T, s, p, d⟩ := exists_apart (r := fun a b : Cl => ‖a - b‖ < 1) (by simp) (fun a b => by simp [norm_sub_rev]) S
  refine ⟨π, π.2.1, T, (k _ π.2).2 le_rfl, norm_ell ▸ (k ℓ (natCast_mem ..)).1 norm_l_lt, fun a m => i a (s m), fun a m b m' n =>
    (ultrametric_norm_sub_le₇ (i a (s m)).2 (i b (s m')).2).eq_of_not_lt (mt (p a m b m') n), fun b m => ?_⟩
  obtain ⟨a, ma, l⟩ := c b m
  obtain ⟨a', ma, l'⟩ := d a ma
  exact ⟨a', ma, (k _ (sub_mem m (i _ (s ma)))).1 (by simpa using ultrametric_norm_add_lt₈ l l')⟩

theorem mem_region_norm : z ∈ region P R ↔ (∀ v, ‖coord z v‖ ≤ ℓ ^ R) ∧ ∀ a ∈ walls (P := P), 1 ≤ ℓ ^ R * ‖a (coord z)‖ :=
  and_congr Iff.rfl (forall₂_congr fun a m => by
    rw [← inv_le_iff_one_le_mul₀ (norm_pos_iff.2 (wall_ne_zero m z)), ← norm_inv]; rfl)

theorem exists_mem_region {x : Var P → Cl} (h : ∀ v, ‖x v‖ ≤ ℓ ^ R) (k : ∀ a ∈ walls (P := P), 1 ≤ ℓ ^ R * ‖a x‖) : ∃ z ∈ region P R, coord z = x := by
  obtain ⟨z, rfl⟩ := (exists_coord x).2 fun a m e => by have := k a m; norm_num [e] at this
  exact ⟨z, mem_region_norm.2 ⟨h, k⟩, rfl⟩

theorem exists_mem_line {y : P} {𝕜 : Coef} (my : y ∈ region P R) (mz : z ∈ region P R) (hy : 𝕜.Has y) (hz : 𝕜.Has z) {t : Cl} (l : ‖t‖ ≤ ℓ)
    (h : ∀ γ ∈ 𝕜, ‖γ‖ ≤ ℓ * ‖t - γ‖) : ∃ x ∈ region P (R + 1), coord x = fun v => coord y v + t * (coord z v - coord y v) := by
  rw [mem_region_norm] at my mz
  refine exists_mem_region (fun v => ultrametric_norm_add_le₇ ((my.1 v).trans (pow_le_pow_right₀ one_lt_l.le R.le_succ)) ?_) fun a m => ?_
  · grw [norm_mul, l, ultrametric_norm_sub_le₇ (mz.1 v) (my.1 v), pow_succ']
  have w := Leaf.isWall a m
  have e : (a fun v => coord y v + t * (coord z v - coord y v)) = a (coord y) + t * (a (coord z) - a (coord y)) := by
    obtain ⟨b, -, e⟩ := w
    simp only [e, smul_add, ← mul_smul_comm, smul_sub, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]; ring
  have k := sub_mem (w.mem hz) (w.mem hy)
  rw [e, pow_succ, mul_assoc]; refine (my.2 a m).trans ?_; gcongr
  generalize a (coord z) - a (coord y) = b at k
  obtain rfl | n := eq_or_ne b 0
  · simpa using le_mul_of_one_le_left (norm_nonneg _) one_lt_l.le
  have := h _ (neg_mem (div_mem (w.mem hy) k))
  rwa [norm_neg, sub_neg_eq_add, add_div' _ _ _ n, norm_div, norm_div, ← mul_div_assoc, div_le_div_iff_of_pos_right (norm_pos_iff.2 n), add_comm] at this

theorem IsSuper.identity (h : IsSuper (region P (R + 1)) u) {y : P} (my : y ∈ region P R) {r : ℝ≥0} (p : 0 < r)
    (low : ∀ x ∈ SteinbergRankThree.Half.disc y r, x ∈ region P (R + 1) → ∀ θ ≥ 0, κ * θ ≤ u θ x) (mz : z ∈ region P R) : ∀ θ ≥ 0, κ * θ ≤ u θ z := by
  classical
  obtain ⟨𝕜, hy, hz⟩ := ((Coef.eventually_has y).and (Coef.eventually_has z)).exists
  obtain ⟨π, mπ, S, lt, ge, int, ap, cov⟩ := exists_digits 𝕜
  have q : 0 < ‖π‖ := (inv_pos.2 l_pos).trans_le ge
  have ne := norm_pos_iff.1 q
  let x (t : Cl) (v) := coord y v + t * (coord z v - coord y v)
  let T := {t | ∃ w ∈ region P (R + 1), coord w = x t}
  let c (t) : P := pointAt (x t)
  have ec (t) (m : t ∈ T) : coord (c t) = x t := coord_pointAt (m.imp fun _ h => h.2)
  have C : IsCurve T (region P (R + 1)) c := ⟨fun t ⟨w, m, e⟩ => by simpa [c, ← e], fun v =>
    RatOn.congr (f := (x · v)) (by simp only [x]; fun_prop) fun t m => (congrFun (ec t m) v).symm⟩
  let G (a b : Cl) := ∀ θ ≥ 0, ∀ᶠ t in gaussPoint, κ * θ ≤ u θ (c (a + b * t))
  have big : ‖π‖⁻¹ ≤ ℓ := inv_le_of_inv_le₀ l_pos ge
  have one : 1 < ‖π‖⁻¹ := (one_lt_inv₀ q).2 lt
  have step {a : Cl} (ha : a = 0 ∨ a = 1) (k : ℕ) (g : G a (π ^ k / π) ∨ G a (π ^ k * π)) : G a (π ^ k) := by
    have mem {t : Cl} (l : ‖t‖ ≤ ‖π‖⁻¹) (far : ∀ γ ∈ 𝕜, ‖γ‖ = ‖t‖ → ‖π‖ * ‖γ‖ ≤ ‖t - γ‖) : a + π ^ k * t ∈ T := by
      have l : ‖π ^ k * t‖ ≤ ℓ := by grw [norm_mul, l, big, norm_pow, lt]; simp
      have far (γ) (m : γ ∈ 𝕜) : ‖π‖ * ‖γ‖ ≤ ‖t - γ‖ := not_lt.1 fun d =>
        d.not_ge (far γ m (norm_eq_of_lt (d.trans_le (mul_le_of_le_one_left (norm_nonneg _) lt.le))).symm)
      have far (γ) (m : γ ∈ 𝕜) : ‖γ‖ ≤ ℓ * ‖π ^ k * t - γ‖ := by
        rw [← mul_div_cancel₀ γ (pow_ne_zero k ne), ← mul_sub, norm_mul, norm_mul, mul_left_comm]; gcongr
        grw [← far _ (div_mem m (pow_mem mπ k)), ← ge, mul_inv_cancel_left₀ l_pos.ne']
      obtain rfl | rfl := ha
      · rw [zero_add]; exact exists_mem_line my mz hy hz l far
      · exact (exists_mem_line (t := -(π ^ k * t)) mz my hz hy (by rwa [norm_neg]) fun γ m => by
          simpa only [← neg_add', norm_neg, sub_neg_eq_add] using far _ (neg_mem m)).imp fun _ h => ⟨h.1, h.2.trans (funext fun v => by ring)⟩
    have inn (t) (l : ‖t‖ < ‖π‖⁻¹) (f : ∀ i ∈ S, ‖π‖ < ‖t - id i‖) : a + π ^ k * t ∈ T := mem l.le fun γ m e => by
      have i : ‖γ‖ ≤ 1 := not_lt.1 fun g => by
        have s : ‖γ⁻¹‖ < 1 := norm_inv γ ▸ inv_lt_one_of_one_lt₀ g
        obtain ⟨⟨b, mb, d⟩, b', mb', d'⟩ := And.intro (cov γ⁻¹ ⟨inv_mem m, s.le⟩) (cov 0 (zero_mem _))
        obtain rfl : b = b' := by_contra fun n => (ap b mb b' mb' n).not_lt (by
          convert ultrametric_norm_add_lt₈ (ultrametric_norm_sub_lt₆ s (d.trans_lt lt)) (d'.trans_lt lt) using 2; ring)
        exact (e ▸ l).not_ge (inv_le_of_inv_le₀ (one_pos.trans g) (by simpa using ultrametric_norm_sub_le₇ d d'))
      obtain ⟨b, mb, d⟩ := cov γ ⟨m, i⟩
      grw [i, mul_one]; exact not_lt.1 fun s => (f b mb).not_ge (by simpa using ultrametric_norm_add_le₇ s.le d)
    have far : ∀ᶠ t in gaussPoint, a + π ^ k * (t / π) ∈ T := by
      filter_upwards [gauss_norm, gauss_field 𝕜] with t n g
      refine mem (by simp [n]) fun γ m _ => ?_
      rw [sub_eq_neg_add, div_eq_inv_mul, g _ (neg_mem m) _ (inv_mem mπ), norm_neg]
      exact le_max_of_le_left (mul_le_of_le_one_left (norm_nonneg _) lt.le)
    have near (b) (mb : b ∈ S) : ∀ᶠ t in gaussPoint, a + π ^ k * (b + π * t) ∈ T := by
      filter_upwards [gauss_norm, gauss_field 𝕜] with t n g
      have l : ‖b + π * t‖ ≤ 1 := ultrametric_norm_add_le₇ (int b mb).2 (by simp [n, lt.le])
      refine mem (l.trans one.le) fun γ m e => ?_
      grw [add_sub_right_comm, g _ (sub_mem (int b mb).1 m) _ mπ, e, l]; simp
    intro θ t
    filter_upwards [gauss_norm, S.eventually_all.2 fun b m => gauss_sub (int b m).2] with x n d
    have t' : 0 ≤ (S.card + 1) * θ := by positivity
    have zero {t} (m : t ∈ T) : t ∈ {y ∈ T | 0 ≤ u 0 (c y)} := ⟨m, h.nonneg _ (C.mem t m) 0 le_rfl⟩
    refine le_of_mul_le_mul_left (a := (S.card + 1 : ℝ)) ?_ (by positivity)
    rw [mul_left_comm]
    obtain g | g := g
    · simpa using h.steps C ne lt S id a (π ^ k) x θ _ _ 0 0 n.le (fun b m => ⟨d b m, le_rfl⟩) ap t' (by simp) inn (far.and ((g _ t').mono fun t h => h.trans_eq (by congr 2; ring)))
        fun b m => (near b m).mono fun _ => zero
    obtain ⟨o, mo, l⟩ := cov 0 (zero_mem _)
    have := h.steps C ne lt S id a (π ^ k) x θ 0 0 (fun b => if b = o then (S.card + 1) * θ else 0) (fun b => if b = o then κ * ((S.card + 1) * θ) else 0) n.le
      (fun b m => ⟨d b m, by positivity⟩) ap le_rfl (by simp [mo]) inn (far.mono fun _ => zero) fun b m => ?_
    · simpa [mo] using this
    split_ifs with e
    · refine (near b m).and (((tendsto_shift (a := o / π) (by simpa [div_le_one q] using l)).eventually (g _ t')).mono fun t h => ?_)
      exact h.trans_eq (by congr 2; rw [e, id]; field_simp)
    · exact (near b m).mono fun _ => zero
  have chain {a : Cl} (ha : a = 0 ∨ a = 1) (k : ℕ) : G a (π ^ k) ↔ G a 1 := by
    induction k with
    | zero => rw [pow_zero]
    | succ k i => exact .trans ⟨fun g => step ha k (.inr (pow_succ π k ▸ g)), fun g => step ha _ (.inl (by rwa [pow_succ, mul_div_cancel_right₀ _ ne]))⟩ i
  have lim (b : ℝ≥0) : Tendsto (fun k : ℕ => ‖π‖₊ ^ k * ℓ ^ R * b) atTop (𝓝 0) := by
    simpa using ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := ‖π‖₊) lt).mul_const _).mul_const b
  obtain ⟨k, l, s⟩ := (((lim 1).eventually_lt_const p).and ((lim (ℓ ^ R)).eventually_lt_const one_pos)).exists
  have small {w} (m : w ∈ region P R) {a} (e : coord w = x a) {t : Cl} (n : ‖t‖₊ ≤ 1) : a + π ^ k * t ∈ T ∧ c (a + π ^ k * t) ∈ SteinbergRankThree.Half.disc w r := by
    obtain ⟨w', d, f⟩ := exists_mem_disc (mul_height_lt m s) (x := fun v => π ^ k * t * (coord z v - coord y v)) fun v => by
      grw [nnnorm_mul, nnnorm_mul, n, nnnorm_sub_le_of_le (mz.1 v) (my.1 v)]; simp
    have f : coord w' = x (a + π ^ k * t) := funext fun v => by linear_combination f v + congrFun e v
    exact ⟨⟨w', region_mono R.le_succ (disc_subset_region m (mul_height_lt m s) d), f⟩, by simpa [c, ← f] using disc_mono (by simpa using l.le) d⟩
  have g := (chain (.inl rfl) k).1 fun θ t => gauss_norm.mono fun _ n =>
    have := small my (a := 0) (by simp [x]) n.le
    low _ this.2 (C.mem _ this.1) θ t
  have g := (chain (.inr rfl) k).2 fun θ t => by simpa using (tendsto_shift norm_one.le).eventually (g θ t)
  have m {t : Cl} (n : ‖t‖ ≤ 1) := (small mz (a := 1) (by simp [x]) n).1
  intro θ t
  simpa [c, x] using h.le_of_eventually C (x := 0) (by simp) (fun t l => m (by simpa using l.le)) t ((gauss_norm.mono fun _ n => m n.le).and (g θ t))

end SteinbergForms.Length
