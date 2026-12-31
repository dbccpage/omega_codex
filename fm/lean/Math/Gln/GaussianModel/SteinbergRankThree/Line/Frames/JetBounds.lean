import Gln.GaussianModel.SteinbergRankThree.Line.Frames.GaussNorm
import Gln.GaussianModel.SteinbergRankThree.Line.Frames.LaurentPartialFractions

noncomputable section
namespace SteinbergRankThree.Line
open Maass Adic Polynomial Finset IsUltrametricDist Filter Matrix
open GaussianFoundations.Ideles (Place pnorm)
variable {K : Type} [Field K] [NumberField K] {v : Place K} {E : Type} [NormedField E] [IsUltrametricDist E] (F : Embedding v E)
  {a b : K} {t : ℝ} {n m m₀ : K →₀ ℕ} {e d s : ℕ} {h : E[X]}

variable (v) in
def Separated (e : ℕ) (n : K →₀ ℕ) : Prop := ∀ b, n b ≠ 0 → ∀ a, n a ≠ 0 → a - b ∈ disc v (-e) → a = b

theorem Separated.mono (h : Separated v e m) (l : n ≤ m) : Separated v e n :=
  fun b x a y => h b (by have := l b; omega) a (by have := l a; omega)

theorem exists_compact_orders (D : Div v) : ∃ K, IsCompact K ∧ ∀ g : Shift v, ∃ u, ∀ {r N a}, orders r N (g • D) a ≠ 0 → u + addr v a ∈ K :=
  ⟨_, hasCompactSupport_div D, fun g => ⟨shift.symm g⁻¹, fun h => subset_tsupport _ (of_orders_ne_zero h).2.ne'⟩⟩

theorem exists_separated_orders (D : Div v) : ∃ e, ∀ r N (g : Shift v), Separated v e (orders r N (g • D)) := by
  obtain ⟨K, c, h⟩ := exists_compact_orders D
  obtain ⟨e, s⟩ := ((tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).eventually (eventually_separated c)).exists
  exact ⟨e, fun r N g b x a y => (h g).elim fun u h => s u a b (h y) (h x)⟩

theorem exists_zerosIn_le (D : Div v) (j) : ∃ C : ℕ, ∀ r N (g : Shift v) b, zerosIn v b j (orders r N (g • D)) ≤ C * N := by
  obtain ⟨K, c, h⟩ := exists_compact_orders D
  obtain ⟨A, x⟩ := exists_card_sites_le c
  obtain ⟨B, y⟩ := exists_orders_le D
  refine ⟨A * pnorm v ^ j.toNat * B, fun r N g b => (h g).elim fun u h => ?_⟩
  rw [zerosIn, Finsupp.degree_apply, mul_assoc]
  refine (sum_le_card_nsmul _ _ _ fun a _ => ?_).trans (Nat.mul_le_mul_right _ (x j u b _ fun a m => ?_))
  · rw [Finsupp.filter_apply]; split <;> simp [y]
  · simp only [Finsupp.support_filter, mem_filter, Finsupp.mem_support_iff] at m; exact ⟨m.2, h m.1⟩

omit [IsUltrametricDist E] in
theorem Embedding.base_pow_eq_exp (C N : ℕ) : F.base ^ (C * N) = Real.exp (C * Real.log F.base * N) := by
  rw [mul_right_comm, ← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log F.base_pos]

namespace Embedding

def Small (n m : K →₀ ℕ) (t : ℝ) (h : E[X]) : Prop := ∀ b, ∀ s < m b, ‖(taylor (F.pos b) h).coeff s‖ ≤ t * F.gauss b 0 (F.zeros n)

variable {F} in
theorem Small.mono (s : F.Small n m t h) (l : m₀ ≤ m) : F.Small n m₀ t h := fun b _ q => s b _ (q.trans_le (l b))

theorem gauss_erase : F.gauss b 0 (F.zeros (n.erase b)) = F.gauss b 0 (F.zeros n) := by rw [← F.zeros_erase_mul n b]; simp

section
variable {I : Type} [Fintype I] {c : I ↪ K × ℕ} (hc : ∀ {a j}, (a, j) ∈ Set.range c ↔ j < n a) {x : I → E}
include hc

theorem gauss_numer_le {j : ℤ} (p : 0 ≤ j) (b x) : F.gauss b j (F.numer n c x) ≤ ‖x‖ * F.gauss b j (F.zeros n) := by
  rw [numer, Fintype.linearCombination_apply]
  refine F.gauss_sum_le (by positivity) fun u _ => ?_
  grw [gauss_smul, norm_le_pi_norm, ← F.zeros_sub_mul (n := n) (a := (c u).1) (j := (c u).2 + 1) (hc.1 ⟨u, rfl⟩), map_mul, map_pow, gauss_X_sub_C,
    ← one_le_pow₀ (le_max_of_le_left (one_le_zpow₀ F.one_lt.le p)), mul_one]

theorem coeff_numer_le (h : ∀ v' ≤ s, ‖(F.expand n c b x).coeff v'‖ ≤ t) : ‖(taylor (F.pos b) (F.numer n c x)).coeff s‖ ≤ t * F.gauss b 0 (F.zeros n) := by
  have := (norm_nonneg _).trans (h s le_rfl)
  rw [← coeff_coe, ← F.expand_mul hc, PowerSeries.coeff_mul]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun p m => ?_
  grw [norm_mul, h _ (by have := mem_antidiagonal.1 m; omega), coeff_coe, F.coeff_le_gauss, gauss_erase]

theorem coeff_expand_le (sep : ∀ a, n a ≠ 0 → a - b ∈ disc v (-e) → a = b) (l : zerosIn v b 0 n + s ≤ d)
    (h : ∀ v' ≤ s, ‖(taylor (F.pos b) (F.numer n c x)).coeff v'‖ ≤ t * F.gauss b 0 (F.zeros n)) : ‖(F.expand n c b x).coeff s‖ ≤ F.base ^ (e * d) * t := by
  classical
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h s le_rfl)) (by simp)
  have q : F.gauss b (-e) (F.zeros (n.erase b)) = ‖(F.zeros (n.erase b)).eval (F.pos b)‖ :=
    F.gauss_zeros_eq_eval fun a z m => by rw [Finsupp.erase_apply] at z; grind
  have := norm_coeff_div_le (f := F.expand n c b x) (u := (taylor (F.pos b) (F.zeros (n.erase b)) : E[X])) (s := s) (t := t * (F.base ^ e) ^ zerosIn v b 0 n)
    (F.radius_pos (-e)) (by simpa using F.eval_zeros_ne_zero (n := n.erase b) (by simp))
    (fun s => by rw [coeff_coe, coeff_coe, taylor_coeff_zero, ← q]; apply le_gauss) fun v' l => by
      grw [F.expand_mul hc, coeff_coe, coeff_coe, taylor_coeff_zero, ← q, pow_le_one₀ (F.radius_pos _).le (zpow_le_one_of_nonpos₀ F.one_lt.le (by simp)),
        mul_one, h v' l, ← gauss_erase, F.gauss_zeros_le e (neg_add_cancel _), mul_assoc,
        pow_le_pow_right₀ (one_le_pow₀ F.one_lt.le) (zerosIn_mono le_rfl (le_self_add.trans_eq (n.erase_add_single b)))]
  rw [_root_.zpow_neg, zpow_natCast, inv_pow, mul_inv_le_iff₀ (pow_pos (pow_pos F.base_pos _) _)] at this
  grw [this, pow_mul, ← pow_le_pow_right₀ (one_le_pow₀ F.one_lt.le) l]; apply le_of_eq; ring

theorem norm_le_of_small (sep : Separated v e n) (l : ∀ b, zerosIn v b 0 n ≤ d) (p : 0 ≤ t) (h : F.Small n n t (F.numer n c x)) : ‖x‖ ≤ F.base ^ (e * (2 * d)) * t :=
  (pi_norm_le_iff_of_nonneg (by positivity [F.base_pos])).2 fun u => by
    have : (c u).2 < n (c u).1 := hc.1 ⟨u, rfl⟩
    have := l (c u).1; have := le_zerosIn.trans this
    rw [← F.coeff_expand hc x u]
    exact F.coeff_expand_le hc (sep _ (by omega)) (by omega) fun v' _ => h _ v' (by omega)
end

theorem hermite (sep : Separated v e n) (l : ∀ b, zerosIn v b 0 n ≤ d) (p : 0 ≤ t) (deg : h.degree < (n.degree : ℕ)) (s : F.Small n n t h) (b) :
    F.gauss b 0 h ≤ F.base ^ (e * (2 * d)) * t * F.gauss b 0 (F.zeros n) := by
  have hc {a j} : (a, j) ∈ Set.range (.subtype _ : Slots n ↪ _) ↔ j < n a := by simp
  obtain ⟨x, rfl⟩ := (F.range_numer hc).ge (mem_degreeLT.2 deg)
  grw [F.gauss_numer_le hc le_rfl, F.norm_le_of_small hc sep l p s]

theorem exists_same_gauss {r j : ℤ} (q : m₀ ≤ m) (s : ∀ a, m a ≠ 0 → a ∈ disc v r) (s' : ∀ a, n a ≠ 0 → a ∈ disc v r)
    (l : ∀ b ∈ disc v r, zerosIn v b j m₀ ≤ zerosIn v b j n ∧ zerosIn v b j n ≤ zerosIn v b j m) :
    ∃ z ≥ m₀, z ≤ m ∧ z.degree = n.degree ∧ ∀ b, F.gauss b j (F.zeros z) = F.gauss b j (F.zeros n) := by
  classical
  have (c) (h : c ∈ centres v j r) : ∃ z ≥ m₀.filter (· - c ∈ disc v j), z ≤ m.filter (· - c ∈ disc v j) ∧ z.degree = zerosIn v c j n := by
    obtain ⟨m, rfl⟩ := exists_add_of_le q
    obtain ⟨x, y⟩ := l c (mem_disc_of_centre h)
    rw [zerosIn_add] at y
    obtain ⟨z, le, e⟩ := Finsupp.exists_le_degree_eq _ _ (Nat.sub_le_iff_le_add'.2 y)
    exact ⟨_ + z, le_self_add, by grw [Finsupp.filter_add, le], by rw [map_add, e]; exact Nat.add_sub_cancel' x⟩
  choose! z ge le deg using this
  refine ⟨∑ c ∈ centres v j r, z c, (sum_filter_centres j fun a _ => s a (by have := q a; omega)).ge.trans (sum_le_sum ge),
    (sum_le_sum le).trans_eq (sum_filter_centres j s), ?_, fun b => ?_⟩ <;> rw [← sum_filter_centres j s']
  · rw [map_sum, map_sum]; exact sum_congr rfl deg
  rw [zeros_sum, zeros_sum, map_prod, map_prod]
  refine prod_congr rfl fun c h => ?_
  rw [F.gauss_zeros_of_disc (c := c) fun a x => by_contra fun y => x (by simpa [y] using le c h a), F.gauss_zeros_of_disc (c := c), deg c h, zerosIn]
  simp +contextual [Finsupp.filter_apply]

def Determines (r : ℤ) (n z : K →₀ ℕ) (C : ℝ) : Prop := z.degree = n.degree ∧ ∀ h : E[X], h.degree < (n.degree : ℕ) →
  ∀ t ≥ 0, F.Small n z t h → ∀ b ∈ disc v r, F.gauss b 0 h ≤ C * t * F.gauss b 0 (F.zeros n)

theorem exists_determines {r : ℤ} {j : ℕ} (sep : Separated v e m) (q : m₀ ≤ m) (s : ∀ a, m a ≠ 0 → a ∈ disc v r) (s' : ∀ a, n a ≠ 0 → a ∈ disc v r)
    (l : ∀ b ∈ disc v r, zerosIn v b j m₀ ≤ zerosIn v b j n ∧ zerosIn v b j n ≤ zerosIn v b j m) (l' : ∀ b, zerosIn v b j m ≤ d) :
    ∃ z ≥ m₀, z ≤ m ∧ F.Determines r n z (F.base ^ (2 * (e + j) * d)) := by
  have _ := F.base_pos
  obtain ⟨z, ge, le, dz, q⟩ := F.exists_same_gauss q s s' l
  refine ⟨z, ge, le, dz, fun h deg t p small b hb => ?_⟩
  have key {n z b} (q : F.gauss b j (F.zeros n) = F.gauss b j (F.zeros z)) (l : zerosIn v b j z ≤ zerosIn v b j m) :
      F.gauss b 0 (F.zeros n) ≤ (F.base ^ j) ^ d * F.gauss b 0 (F.zeros z) := by
    refine (F.gauss_mono (r := j) (c := b) (by simp) (by simp)).trans ?_
    grw [q, F.gauss_zeros_le j (zero_add _), pow_le_pow_right₀ (one_le_pow₀ F.one_lt.le) (l.trans (l' b))]
  refine (F.hermite (t := t * (F.base ^ j) ^ d) (sep.mono le) (fun b => (zerosIn_mono (by simp) le).trans (l' b)) (by positivity) (dz ▸ deg) (fun a s x => ?_) b).trans ?_
  · grw [small a s x, key (q a).symm (zerosIn_mono le_rfl le), mul_assoc]
  · grw [key (q b) (l b hb).2]; apply le_of_eq; ring

end Embedding

namespace Poles
variable {σ : Scale} {r : σ → ℤ} {w : ℝ} {ι : σ → Type} (P : Poles v r w ι)

theorem exists_le_orders (A : Div v) : ∃ D ≥ A, ∀ᶠ i in σ.𝒰, P.order i ≤ orders (r i) (σ.N i) D := by
  obtain ⟨K, C, c, h⟩ := P.bounded
  obtain ⟨D, e⟩ : ∃ D : Div v, ∀ u ∈ K, D u = 1 := (exists_profile (G := Shift v) c isOpen_univ (Set.subset_univ _)).imp fun _ h => h.1
  refine ⟨A ⊔ C • D, le_sup_left, h.mono fun i h => le_trans (fun a => ?_) (orders_mono le_rfl le_sup_right)⟩
  by_cases z : P.order i a = 0
  · simp [z]
  obtain ⟨x, y, l⟩ := h a z
  rwa [orders_of_mem x, Divisor.nsmul_apply, e _ y, mul_one, ← Nat.cast_mul, Nat.floor_natCast]

theorem mem_disc : ∀ᶠ i in σ.𝒰, ∀ a, P.order i a ≠ 0 → a ∈ disc v (r i) := let ⟨_, _, _, h⟩ := P.bounded; h.mono fun _ h a z => (h a z).1

theorem compare (top : Tendsto r σ.𝒰 atTop) (D : Div v) (l : D.mass ≠ w) : ∀ᶠ j : ℕ in atTop, ∀ᶠ i in σ.𝒰, ∀ g : Shift v, ∀ b ∈ disc v (r i),
    (zerosIn v b j (orders (r i) (σ.N i) (g • D)) ≤ zerosIn v b j (P.order i) ↔ D.mass ≤ w) := by
  have p : 0 < |D.mass - w| / 3 := by simpa [sub_eq_zero]
  obtain ⟨n, x⟩ := exists_degree_filter_orders D p
  filter_upwards [P.even _ p, eventually_ge_atTop n] with j y hj
  filter_upwards [y, top.eventually_ge_atTop j, σ.tendsto_N.eventually_ge_atTop n] with i y hr hN g b m
  rw [← Nat.cast_le (α := ℝ), ← div_le_div_iff_of_pos_right (mul_pos (pow_pos (GaussianFoundations.Ideles.pnorm_pos v) j) (Nat.cast_pos.2 (σ.N_pos i)))]
  have {a b c : ℝ} (_ : c ≠ w) (_ : |a - c| ≤ |c - w| / 3) (_ : |b - w| ≤ |c - w| / 3) : a ≤ b ↔ c ≤ w := by clear x y p; grind
  exact this l (x j hj _ hN _ hr g b m) (y b m)

theorem exists_determines (top : Tendsto r σ.𝒰 atTop) {A D : Div v} (le : A ≤ D) (z : A = 0 ∨ A.mass < w) (l : w < D.mass) :
    ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ g : Shift v, ∃ z ≥ orders (r i) (σ.N i) (g • A), z ≤ orders (r i) (σ.N i) (g • D) ∧
      F.Determines (r i) (P.order i) z (Real.exp (C * σ.N i)) := by
  have : ∀ᶠ j : ℕ in atTop, ∀ᶠ i in σ.𝒰, ∀ g : Shift v, ∀ b ∈ disc v (r i), zerosIn v b j (orders (r i) (σ.N i) (g • A)) ≤ zerosIn v b j (P.order i) := by
    obtain rfl | z := z
    · simp [zerosIn, Finsupp.filter_zero]
    · simpa only [z.le, iff_true] using P.compare top A z.ne
  obtain ⟨j, x, y⟩ := (this.and (P.compare top D l.ne')).exists
  obtain ⟨e, sep⟩ := exists_separated_orders D
  obtain ⟨C, c⟩ := exists_zerosIn_le D j
  refine ⟨(2 * (e + j) * C : ℕ) * Real.log F.base, ?_⟩
  filter_upwards [x, y, P.mem_disc] with i x y s g
  rw [← F.base_pow_eq_exp, mul_assoc _ C]
  exact F.exists_determines (sep _ _ g) (orders_mono le_rfl fun _ => le _) (fun _ z => (of_orders_ne_zero z).1) s
    (fun b m => ⟨x g b m, le_of_not_ge (mt (y g b m).1 l.not_ge)⟩) (c _ _ g)

variable [∀ i, Fintype (ι i)]

theorem gauss_numerator_le (i b x) : F.gauss b 0 (P.numerator F i x) ≤ ‖x‖ * F.gauss b 0 (F.zeros (P.order i)) := F.gauss_numer_le P.mem_range le_rfl b x

theorem norm_le : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ x, ∀ t ≥ 0, (∀ b ∈ disc v (r i), F.gauss b 0 (P.numerator F i x) ≤ t * F.gauss b 0 (F.zeros (P.order i))) →
    ‖x‖ ≤ Real.exp (C * σ.N i) * t := by
  obtain ⟨D, -, l⟩ := P.exists_le_orders 0
  obtain ⟨e, sep⟩ := exists_separated_orders D
  obtain ⟨C, c⟩ := exists_zerosIn_le D 0
  refine ⟨(e * (2 * C) : ℕ) * Real.log F.base, l.mono fun i l x t p h => ?_⟩
  rw [← one_smul (Shift v) D] at l
  rw [← F.base_pow_eq_exp, mul_assoc e, mul_assoc 2]
  exact F.norm_le_of_small P.mem_range ((sep _ _ _).mono l) (fun b => (zerosIn_mono le_rfl l).trans (c ..)) p fun b s q =>
    (F.coeff_le_gauss ..).trans (h b (of_orders_ne_zero (Nat.ne_zero_of_lt (q.trans_le (l b)))).1)

theorem small_of_laurent {i x} (h : ∀ p : Slots m, ‖(P.laurent F i *ᵥ x) p‖ ≤ t) : F.Small (P.order i) m t (P.numerator F i x) :=
  fun b _ l => F.coeff_numer_le P.mem_range fun v' q => by simpa only [laurent_mulVec] using h ⟨(b, v'), q.trans_lt l⟩

theorem jets_le (A) : ∃ C : ℝ, ∀ᶠ i in σ.𝒰, ∀ x t, F.Small (P.order i) (orders (r i) (σ.N i) A) t (P.numerator F i x) →
    ∀ p, ‖(P.jets F A i *ᵥ x) p‖ ≤ Real.exp (C * σ.N i) * t := by
  obtain ⟨D, le, l⟩ := P.exists_le_orders A
  obtain ⟨e, sep⟩ := exists_separated_orders D
  obtain ⟨C, c⟩ := exists_zerosIn_le D 0
  refine ⟨(e * (2 * C) : ℕ) * Real.log F.base, l.mono fun i l x t h p => ?_⟩
  rw [← one_smul (Shift v) D] at l le
  have q := p.2.trans_le (orders_mono le_rfl le _)
  rw [← F.base_pow_eq_exp, mul_assoc e, mul_assoc 2, two_mul, jets_mulVec]
  exact F.coeff_expand_le P.mem_range (fun a z => sep _ _ _ _ (Nat.ne_zero_of_lt q) a (by have := l a; omega))
    (add_le_add ((zerosIn_mono le_rfl l).trans (c ..)) (q.le.trans (le_zerosIn.trans (c ..)))) fun v' l => h _ v' (l.trans_lt p.2)

theorem bounded_jets (D) : Bounded (P.jets F D) := by
  classical
  exact (P.jets_le F D).imp fun C h => h.mono fun i h p u => by
    simpa [Pi.norm_single] using h (Pi.single u 1) _ (fun b s _ => (F.coeff_le_gauss ..).trans (P.gauss_numerator_le F i b _)) p

open Classical in
theorem exists_rightInverse (h : IsLevel v σ r) {D : Div v} (l : D.mass < w) :
    ∃ b : ∀ i, Matrix (ι i) (Slots (orders (r i) (σ.N i) D)) E, Bounded b ∧ ∀ᶠ i in σ.𝒰, P.jets F D i * b i = 1 := by
  obtain ⟨A, e⟩ : ∃ A : Div v, A.mass = w + 1 := exists_profile_mass (Shift v) (by linarith [D.mass_nonneg])
  obtain ⟨C, c⟩ := P.exists_determines F h.tendsto (D := D + A) le_self_add (.inr l) (by linarith [D.mass_add A, D.mass_nonneg])
  obtain ⟨B, b⟩ := P.norm_le F
  have : ∀ᶠ i in σ.𝒰, ∃ x : Slots (orders (r i) (σ.N i) D) → ι i → E, ∀ p, ‖x p‖ ≤ Real.exp ((B + C) * σ.N i) ∧ P.jets F D i *ᵥ x p = Pi.single p 1 := by
    filter_upwards [c, b] with i c b
    obtain ⟨z, ge, -, deg, c⟩ := c 1
    rw [one_smul] at ge
    let J : (ι i → E) →ₗ[E] Slots z → E := ((P.laurent F i).submatrix Subtype.val id).mulVecLin
    have q (x) : ‖x‖ ≤ Real.exp ((B + C) * σ.N i) * ‖J x‖ := by
      rw [add_mul, Real.exp_add, mul_assoc]
      exact b x _ (by positivity) (c _ (P.degree_numerator F i x) _ (norm_nonneg _) (P.small_of_laurent F (norm_le_pi_norm (J x))))
    choose x e using (J.injective_iff_surjective_of_finrank_eq_finrank (by simp [P.card_eq, deg])).1
      ((injective_iff_map_eq_zero J).2 fun x e => by simpa [e] using q x)
    let f (p : Slots (orders (r i) (σ.N i) D)) : Slots z := ⟨p, p.2.trans_le (ge _)⟩
    exact ⟨fun p => x (Pi.single (f p) 1), fun p => ⟨(q _).trans (by simp [e, Pi.norm_single]),
      funext fun s => (congrFun (e _) (f s)).trans (by simp [Pi.single_apply, f, Subtype.ext_iff])⟩⟩
  obtain ⟨x, h⟩ := Filter.skolem.1 this
  exact ⟨fun i => (Matrix.of (x i))ᵀ, ⟨_, h.mono fun i h u p => (norm_le_pi_norm _ u).trans (h p).1⟩,
    h.mono fun i h => Matrix.ext fun s p => (congrFun (h p).2 s).trans (Pi.single_apply ..)⟩

end Poles
end SteinbergRankThree.Line
