import Gln.GaussianModel.RankTwo.Automorphic.Shimura.Local.Lattice

noncomputable section
namespace Automorphic.Shimura
open NumberField GaussianFoundations.Ideles RankTwoForms.Statement Tate ComplexConjugate
open scoped Classical Matrix
variable {F : Type} [Field F] [NumberField F] {v : Place F} {x x' z z' : v.adicCompletion F} {t t' s s' : (v.adicCompletion F)ˣ}
  {X : Tensor F} {y : Fin 2 → Adele F}
namespace Local
open MeasureTheory hiding integral
open Matrix.GeneralLinearGroup (map)
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_le_one_iff Valued.toNormedField.norm_lt_iff
  Valued.toNormedField.one_lt_norm_iff IdeleGroup.val_ofAdicCompletion_apply

def gauss (d ξ : v.adicCompletion F) : ℂ := if ‖d * ξ ^ 2‖ < (pnorm v : ℝ) ^ 2 then char v (d * ξ ^ 2) else 0

theorem exists_scale {d : v.adicCompletion F} (n : d ≠ 0) :
    ∃ c, ‖d * c ^ 2‖ ≤ 1 ∧ ∀ ξ, ‖d * c * ξ‖ ≤ 1 ↔ ‖d * ξ ^ 2‖ < (pnorm v : ℝ) ^ 2 := by
  have q := one_lt_pnorm' v
  have p := pnorm_pos v
  obtain ⟨c, a, b⟩ : ∃ c, ‖d * c ^ 2‖ ≤ 1 ∧ 1 < (pnorm v : ℝ) ^ 2 * ‖d * c ^ 2‖ := by
    obtain ⟨m, e⟩ := exists_norm_eq_zpow n
    use (unif v).1 ^ ((m + 1) / 2)
    simp only [norm_mul, norm_zpow, e, norm_unif, inv_zpow', ← zpow_natCast, ← zpow_mul, ← zpow_add₀ p.ne']
    exact ⟨zpow_le_one_of_nonpos₀ q.le (by omega), one_lt_zpow₀ q (by omega)⟩
  refine ⟨c, a, fun ξ => ?_⟩
  have : ‖d * c * ξ‖ ^ 2 = ‖d * ξ ^ 2‖ * ‖d * c ^ 2‖ := by simp; ring
  exact ⟨fun l => lt_of_mul_lt_mul_right (this ▸ (pow_le_one₀ (norm_nonneg _) l).trans_lt b) (norm_nonneg (d * c ^ 2)),
    fun l => le_one_of_lt (lt_of_pow_lt_pow_left₀ 2 p.le (by grw [this, a, mul_one]; exact l))⟩

theorem integral_gauss (h : Fit v X) {G : Adele F → ℂ} {d} (i : Integrable fun ξ => char v (d * ev v ξ ^ 2) * G ξ)
    (p : ∀ ξ η, ‖t.1 * η‖ ≤ 1 → G (ξ + adeleAt v η) = G ξ) (s : ∀ ξ, 1 < ‖t * ev v ξ‖ → G ξ = 0) :
    ∫ ξ, char v (d * ev v ξ ^ 2) * G ξ = ∫ ξ, gauss d (ev v ξ) * G ξ := by
  obtain l | l := le_or_gt ‖d‖ (‖t.1‖ ^ 2)
  · congr 1 with ξ
    obtain b | b := lt_or_ge 1 ‖t * ev v ξ‖
    · simp [s ξ b]
    rw [gauss, ite_eq_left]
    grw [norm_mul, l, norm_pow, ← mul_pow, ← norm_mul, b]; gcongr; exact one_lt_pnorm' v
  obtain ⟨c, a, e⟩ := exists_scale (norm_pos_iff.1 ((sq_nonneg _).trans_lt l))
  have b : ‖t * c‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).1 (by grw [norm_mul, mul_pow, l, ← norm_pow, ← norm_mul, a])
  have pos := t.norm_pos
  obtain ⟨n, k⟩ := exists_pow_lt v (ε := ‖t.1‖ / (‖d * c‖ + 1)) (by positivity)
  replace k := ((strictAnti_inv_pnorm v).antitone (show n ≤ 2 * n by omega)).trans_lt k
  rw [lt_div_iff₀ (by positivity)] at k
  refine mul_left_cancel₀ (a := ((digits v n).card : ℂ)) (by simp [card_digits, (one_lt_pnorm v).pos.ne']) ?_
  trans ∑ η ∈ digits v n, ∫ ξ, (fun ξ => char v (d * ev v ξ ^ 2) * G ξ) (ξ + adeleAt v (c * η))
  · simp only [integral_add_right_eq_self fun ξ => char v (d * ev v ξ ^ 2) * G ξ]; simp
  rw [← integral_finsetSum _ fun _ _ => i.comp_add_right _, ← integral_const_mul]
  congr 1 with ξ
  trans (∑ η ∈ digits v n, char v (η * (2 * (d * c * ev v ξ)))) * char v (d * ev v ξ ^ 2) * G ξ
  · simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun η m => ?_
    rw [p _ _ (by grw [← mul_assoc, norm_mul, b, digit_le m, one_mul]), ← AddChar.map_add_eq_mul, char_congr]
    convert_to ‖d * c ^ 2 * η ^ 2‖ ≤ 1 using 2
    · simp; ring
    grw [norm_mul, a, norm_pow, digit_le m]; simp
  obtain b | b := lt_or_ge 1 ‖t * ev v ξ‖
  · simp [s ξ b]
  rw [sum_char h.unramified, gauss]
  · simp only [norm_mul (2 : v.adicCompletion F), h.odd, one_mul, e]; split_ifs <;> ring
  grw [norm_mul 2, h.odd, one_mul, ← b, norm_mul t.1, ← k, norm_mul, mul_assoc]
  gcongr; simp

abbrev test (X : Tensor F) (x : v.adicCompletion F) (t : (v.adicCompletion F)ˣ) : Adele F → ℂ := chirp (adeleAt v x) (atFin v t) X.Φ

theorem wigner_eq (h : Fit v X) (o : ∀ i, ev v (y i) = 0) : wigner (test X x t) (test X x' t') y =
    ∫ ξ, gauss (x' - x) (ev v ξ) * (X.Φ ((atFin v t).1 * (ξ + y 0)) * conj (X.Φ ((atFin v t').1 * (ξ - y 0))) * psi (-(4 * y 1 * ξ))) := by
  have e (ξ) : test X x t (ξ + y 0) * conj (test X x' t' (ξ - y 0)) * psi (-(4 * y 1 * ξ)) = char v ((x' - x) * ev v ξ ^ 2) *
      (X.Φ ((atFin v t).1 * (ξ + y 0)) * conj (X.Φ ((atFin v t').1 * (ξ - y 0))) * psi (-(4 * y 1 * ξ))) := by
    rw [mul_comm (x' - x), mul_sub _ x', AddChar.map_sub_eq_div]
    simp [chirp, mul_comm (adeleAt v _), mul_adeleAt, o, char_apply, AddChar.map_neg_eq_inv, ← Circle.coe_inv_eq_conj]; ring
  simp only [wigner, e]
  refine integral_gauss (t := if ‖t.1‖ ≤ ‖t'.1‖ then t' else t) h ?_ (fun ξ η l => ?_) fun ξ l => ?_
  · have a := X.test.chirp (adeleAt v x) (atFin v t)
    have := a.continuous
    have := (X.test.chirp (adeleAt v x') (atFin v t')).continuous
    simp only [← e]
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (a.compact.comp_homeomorph (.addRight (y 0))).mul_right.mul_right
  · have : ‖t * η‖ ≤ 1 ∧ ‖t' * η‖ ≤ 1 := by
      simp only [norm_mul] at l ⊢; split_ifs at l <;> constructor <;> nlinarith [norm_nonneg η]
    simp [add_right_comm ξ (adeleAt v η), add_sub_right_comm ξ, mul_add _ _ (adeleAt v η), mul_adeleAt, h.periodic _ _ this.1, h.periodic _ _ this.2, o]
  · split_ifs at l
    · simp [h.support ((atFin v t').1 * (ξ - y 0)) (by simpa [o] using l)]
    · simp [h.support ((atFin v t).1 * (ξ + y 0)) (by simpa [o] using l)]

theorem wigner_congr (h : Fit v X) (o : ∀ i, ev v (y i) = 0) (d : ‖z' - z - (x' - x)‖ ≤ (pnorm v : ℝ)⁻¹ * ‖x' - x‖)
    (a : ‖t.1 - s‖ ^ 2 ≤ ‖x' - x‖) (b : ‖t'.1 - s'‖ ^ 2 ≤ ‖x' - x‖) : wigner (test X x t) (test X x' t') y = wigner (test X z s) (test X z' s') y := by
  have p := pnorm_pos v
  have n : ‖z' - z‖ = ‖x' - x‖ := by
    obtain e | e := eq_or_ne (x' - x) 0
    · simpa [e] using d
    exact norm_eq_of_near (d.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 e) (inv_lt_one_of_one_lt₀ (one_lt_pnorm' v))))
  rw [wigner_eq h o, wigner_eq h o]
  congr 1 with ξ
  simp only [gauss, norm_mul, n]
  split_ifs with l
  swap; simp
  have {t s : (v.adicCompletion F)ˣ} (a : ‖t.1 - s‖ ^ 2 ≤ ‖x' - x‖) {η} (e : ev v η = ev v ξ) : X.Φ ((atFin v t).1 * η) = X.Φ ((atFin v s).1 * η) := by
    rw [← h.periodic ((atFin v s).1 * η) ((t - s) * ev v ξ) (le_one_of_lt (lt_of_pow_lt_pow_left₀ 2 p.le (by grw [norm_mul, mul_pow, a, ← norm_pow]; exact l)))]
    congr 1; apply adele_ext_at v <;> simp +contextual [e]; ring
  rw [this a (by simp [o]), this b (by simp [o]), char_congr (le_one_of_lt _)]
  grw [← sub_mul, norm_mul, norm_sub_rev, d]
  rwa [mul_assoc, inv_mul_lt_iff₀ p, ← sq]

theorem mul_le (a : ‖x‖ ≤ 1) (b : ‖z‖ ≤ 1) : ‖x‖ * ‖z‖ ≤ 1 := by grw [a, b, one_mul]

def Away (v : Place F) (𝔫 : Ideal (𝓞 F)) (k : GA F) : Prop := map arch k = 1 ∧ ∀ w ≠ v, map (ev w) k ∈ localLevel w 𝔫

variable (v X) in
theorem exists_away : ∃ 𝔫 : Ideal (𝓞 F), 𝔫 ≠ ⊥ ∧ ∀ (x x' : v.adicCompletion F) t t' y k, (∀ i, ev v (y i) = 0) → Away v 𝔫 k →
    wigner (test X x t) (test X x' t') (y ᵥ* k.1) = wigner (test X x t) (test X x' t') y := by
  obtain ⟨N, n, S, P⟩ := X.test.exists_level
  replace S (x : v.adicCompletion F) (t ξ) (ne : test X x t ξ ≠ 0) (w) (e : w ≠ v) : ‖N * ev w ξ‖ ≤ 1 := by
    simpa [e] using S _ (right_ne_zero_of_mul ne) w
  replace P (x : v.adicCompletion F) (t ξ) {u} (m : u ∈ small F N 0) (o : ev v u = 0) : test X x t (ξ + u) = test X x t ξ := by
    have : (atFin v t).1 * u = u := by apply adele_ext_at v <;> simp +contextual [o]
    simp [chirp, mul_comm (adeleAt v _), mul_adeleAt, o, mul_add, this, P _ _ m]
  obtain ⟨M, m, D⟩ := exists_nat_mul_integral (different F)⁻¹.1
  have ne : (2 * 2 * M * N * N : 𝓞 F) ≠ 0 := by simp [m, n]
  refine ⟨.span {(2 * 2 * M * N * N : 𝓞 F)}, by simpa using ne, fun x x' t t' => ?_⟩
  set W := wigner (test X x t) (test X x' t')
  suffices ∀ y k, (∀ i, ev v (y i) = 0) → Away v (.span {(2 * 2 * M * N * N : 𝓞 F)}) k → W y ≠ 0 → W (y ᵥ* k.1) = W y by
    intro y k o a
    have b := this (y ᵥ* k.1) k⁻¹ (by simp [Matrix.vecMul, dotProduct, o]) (by simpa [Away] using a)
    rw [Matrix.vecMul_vecMul, k.mul_inv, Matrix.vecMul_one] at b
    have := this y k o a
    grind only
  intro y k o a nz
  have size (w) (e : w ≠ v) : ∀ i, ‖ev w (y i) * (2 * 2 * M * N)‖ ≤ 1 := Fin.forall_fin_two.2 <| by
    constructor
    · obtain ⟨ξ, b⟩ := exists_ne_zero_of_integral_ne_zero nz
      simp only [mul_ne_zero_iff, map_ne_zero] at b
      convert mul_le (norm_nat_le w (2 * M)) (sub_le (S _ _ _ b.1.1 w e) (S _ _ _ b.1.2 w e)) using 1
      rw [← norm_mul]; congr 1; simp; ring
    have : ‖ev w (different F).1 * -(4 * N * ev w (y 1))‖ ≤ 1 := psi_local_iff.1 fun u l => Circle.coe_eq_one.1 <| (mul_eq_right₀ nz).1 <| by
      have i : adeleAt w (N * u) ∈ small F N 0 := ⟨by simp, fun w' => by
        obtain rfl | e := eq_or_ne w' w
        · grw [ev_adeleAt, norm_mul, l, mul_one]
        · simp [e]⟩
      simp only [W, wigner, ← integral_const_mul]
      refine .trans ?_ (integral_add_right_eq_self _ (adeleAt w (N * u)))
      congr 1 with ξ
      rw [add_right_comm, add_sub_right_comm, P _ _ _ i (by simp [e.symm]), P _ _ _ i (by simp [e.symm]), mul_left_comm, ← char_apply, ← psi_split]
      apply adele_ext_at w <;> simp +contextual [map_ofNat]; ring
    convert mul_le (D w) this using 1
    have := norm_pos_iff.1 (norm_ev_pos w (different F))
    rw [← norm_mul, ← norm_neg]; congr 1; simp; field_simp; norm_num
  have small (j) : ∃ u ∈ small F N 0, ev v u = 0 ∧ (y ᵥ* k.1) j = y j + u := by
    refine ⟨y 0 * (k.1 - 1) 0 j + y 1 * (k.1 - 1) 1 j, ⟨?_, fun w => ?_⟩, by simp [o], by fin_cases j <;> simp [Matrix.vecMul, dotProduct] <;> ring⟩
    · rw [map_add, map_mul, map_mul, ← map_sub_one, ← map_sub_one, a.1]; simp
    obtain rfl | e := eq_or_ne w v
    · simp [o]
    have (i : Fin 2) : ‖ev w (y i * (k.1 - 1) i j)‖ ≤ ‖(N : w.adicCompletion F)‖ := by
      grw [map_mul, ← map_sub_one, norm_mul, (mem_localLevel.1 (a.2 w e)).1, absAt_span ne, ← one_mul ‖(N : w.adicCompletion F)‖, ← size w e i]
      simp [mul_assoc, map_ofNat]
    rw [map_add]; exact add_le (this 0) (this 1)
  choose u i z e using small
  simp only [W, wigner, e]
  congr 1 with ξ
  rw [← add_assoc, ← sub_sub, sub_eq_add_neg _ (u 0), P _ _ _ (i 0) (z 0), P _ _ _ (neg_mem_small.2 (i 0)) (by simp [z])]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun b => ?_)
  simp only [mul_eq_zero, not_or, map_eq_zero] at b
  have : psi (4 * u 1 * ξ) = 1 := by
    rw [psi_integral fun w => ?_]
    · simp [norm_le_zero_iff.1 (i 1).1]
    obtain rfl | e := eq_or_ne w v
    · simp [z]
    grw [mul_right_comm, map_mul, norm_mul, (i 1).2 w]
    convert mul_le (norm_nat_le w 2) (add_le (S _ _ _ b.1 w e) (S _ _ _ b.2 w e)) using 1
    rw [← norm_mul, ← norm_mul]; congr 1; simp [map_ofNat]; ring
  simp [mul_add, add_mul, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, this]

end Automorphic.Shimura.Local
