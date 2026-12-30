import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.PointTests
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.BoxPolynomials
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.ThinJets.MonicNumerators

noncomputable section

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology Maass Half Real Thin IsUltrametricDist
open Fintype (card)

variable [Datum] {σ : Scale}

structure IsFrame {ν : Type} (𝕜 : Coef) (B r : ℝ) (z : Fin 3 → Cl) (v : ν → Fin 3 → Cl) {m : ℕ} {w : ℝ}
    (u : ∀ i, Idx (fun _ : σ => m) w i → MvPolynomial ν Cl) : Prop where
  distorts : HasBoundedDistortion z B
  mem (l) : z l ∈ 𝕜
  mem_dir (k l) : v k l ∈ 𝕜
  norm_dir (k l) : ‖v k l‖ * r ≤ 1
  mem_coeff (i k e) : (u i k).coeff e ∈ 𝕜
  norm_eval (i k) {ε : ν → Cl} : (∀ j, ‖ε j‖ ≤ r) → ‖(u i k).eval ε‖ = ‖denominatorInv z m fun j => k j‖

section
variable {ν : Type} [Fintype ν] {𝕜 : Coef} {B r w : ℝ} {m : ℕ} {c : Cl} {z : Fin 3 → Cl} {v : ν → Fin 3 → Cl} {ε : ν → Cl}
  {u : ∀ i, Idx (fun _ : σ => m) w i → MvPolynomial ν Cl}

namespace Thin

structure Tiny (B r : ℝ) (m : ℕ) (c : Cl) : Prop where
  ne : c ≠ 0
  le_one : ‖c‖ ≤ 1
  le : ‖c‖ ≤ r
  level : ‖c‖ / r * ℓ ^ m ≤ 1
  lt : ‖c‖ / r * B < 1

theorem exists_tiny (B m) (p : 0 < r) : ∃ c, Tiny B r m c := by
  have a {f : Cl → ℝ} {t} (h : Continuous f) (l : f 0 < t) : ∀ᶠ c in 𝓝[≠] 0, f c < t := nhdsWithin_le_nhds (h.continuousAt.eventually_lt_const l)
  refine Eventually.exists (f := 𝓝[≠] 0) ?_
  filter_upwards [self_mem_nhdsWithin, a (t := 1 ⊓ r) continuous_norm (by simpa), a (f := (‖·‖ / r * ℓ ^ m)) (t := 1) (by fun_prop) (by simp),
    a (f := (‖·‖ / r * B)) (t := 1) (by fun_prop) (by simp)] with c a b d e
  exact ⟨a, b.le.trans inf_le_left, b.le.trans inf_le_right, d.le, e⟩

theorem Tiny.loss_le (t : Tiny B r m c) (k : ℕ) {n N : ℕ} {η : ℝ} (l : n ≤ η * N) : ‖c‖⁻¹ ^ (k * n) ≤ exp (k * log ‖c‖⁻¹ * η * N) := by
  have p := norm_pos_iff.2 t.ne
  have := log_nonneg ((one_le_inv₀ p).2 t.le_one)
  rw [← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_mul, mul_right_comm, mul_assoc _ η]; gcongr

omit [Datum] in
variable (ν) in
theorem poly_card [DecidableEq ν] {n : σ → ℕ} {T : ℝ} (l : ∀ᶠ i in σ.𝒰, n i ≤ T * σ.N i) : σ.Poly fun i => card (ν → Fin (n i)) := by
  have : σ.Poly n := ((Scale.Poly.const ⌈T⌉₊).mul .N).mono <| l.mono fun i l =>
    Nat.cast_le (α := ℝ).1 (l.trans (by push_cast; gcongr; exact Nat.le_ceil T))
  simpa using this.pow (card ν)

def moved (z : Fin 3 → Cl) (v : ν → Fin 3 → Cl) (ε : ν → Cl) (l : Fin 3) : Cl := (moving z v l).eval ε

@[simp] theorem moved_zero : moved z v 0 = z := by ext; simp [moved, moving]

theorem eval_dot (x : Row) : (∑ l, x l • moving z v l).eval ε = dot (moved z v ε) x :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ => map_smul ((MvPolynomial.aeval (R := Cl) ε).restrictScalars ℚ_[ℓ]) _ _)

theorem eval_monic (m a k) : (monic (moving z v) m a k).map (MvPolynomial.eval ε) = monic (moved z v ε) m a k :=
  Thin.map_monic ((MvPolynomial.aeval (R := Cl) ε).restrictScalars ℚ_[ℓ]) ..

theorem denominatorInv_ne (h : HasBoundedDistortion z B) (m k) : denominatorInv z m k ≠ 0 := by
  simp only [denominatorInv, Finset.prod_inv_distrib]
  exact inv_ne_zero (Finset.prod_ne_zero_iff.2 fun _ _ => h.prod_node_ne_zero _ _)

variable (σ) in
theorem exists_change_le (B w : ℝ) : ∃ C ≥ 0, ∀ m, ∀ᶠ i in σ.𝒰, ∀ {y z : Fin 3 → Cl}, HasBoundedDistortion y B → HasBoundedDistortion z B →
    (∀ x ∈ levelSubgroup₈ m, ‖dot z x - dot y x‖ ≤ 1) → ∀ (k : Idx (fun _ => m) w i) (T : Idx (fun _ => m) w i → Cl),
      monic y m 0 (k ·) = ∑ s, T s • monic z m 0 (s ·) → ∀ s : Idx (fun _ => m) w i, ‖(denominatorInv z m (s ·))⁻¹ * T s * denominatorInv y m (k ·)‖ ≤ exp (C * σ.N i) := by
  obtain ⟨C, p, h⟩ := exists_bound (σ := σ) B w
  refine ⟨1 + C, by positivity, fun m => ?_⟩
  filter_upwards [h (.const (ℓ ^ m)), eventually_norm_polyInverse_le Cl (.const (ℓ ^ m)) B w one_pos] with i b h y z hy hz near k T e s
  have o (z k) : binom₃ z m k = denominatorInv z m k • monic z m 0 k := by simpa [MvPolynomial.smul_eq_C_mul] using shifted_binom₃ z m 0 k
  have e : poly z i (fun s : Idx (fun _ => m) w i => (denominatorInv z m (s ·))⁻¹ * T s * denominatorInv y m (k ·)) = binom₃ y m (k ·) := by
    simp only [poly, Fintype.linearCombination_apply, o, e, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1; field_simp [denominatorInv_ne hz]
  have := h z hz (binom₃ y m (k ·))
  rw [← e, hz.polyInverse_poly, e] at this
  refine ((norm_le_pi_norm _ s).trans this).trans ?_
  rw [add_mul, exp_add]; gcongr
  refine size_zero_le_iff.2 fun a c => ?_
  have l : size y m 1 (shifted (site z a - site y a) (binom₃ y m (k ·))) ≤ exp (C * σ.N i) := by
    rw [size_shifted (ρ := 1) (v := site z a - site y a) fun j => near _ (c j), size_one_le_iff]
    simpa only [shifted_binom₃, MvPolynomial.coeff_C_mul] using fun a c => b y hy a c k
  simpa only [shifted_shifted, add_sub_cancel, coeff_zero_shifted] using size_one_le_iff.1 l a c 0

end Thin

namespace IsFrame
variable (h : IsFrame 𝕜 B r z v u)
include h

theorem moving_mem (l) : moving z v l ∈ polys 𝕜 :=
  add_mem (C_mem_polys (h.mem l)) (sum_mem fun k _ => mul_mem (C_mem_polys (h.mem_dir k l)) (X_mem_polys k))

omit [Fintype ν] in
theorem still : IsFrame 𝕜 B r z (0 : ν → Fin 3 → Cl) fun i (k : Idx (fun _ : σ => m) w i) => .C (denominatorInv z m (k ·)) :=
  ⟨h.distorts, h.mem, by simp, by simp, fun _ _ => C_mem_polys <| prod_mem fun _ _ => prod_mem fun _ _ =>
    𝕜.field.inv_mem (by rw [dot_apply]; exact sum_mem fun l _ => 𝕜.field.smul_mem (h.mem l)), by simp⟩

variable (t : Tiny B r m c) (l : ∀ j, ‖ε j‖ ≤ ‖c‖)
include t l

theorem norm_dot_sub_le (x : Row) : ‖dot (moved z v ε) x - dot z x‖ ≤ ‖c‖ / r * ‖x‖ := by
  have p := (norm_pos_iff.2 t.ne).trans_le t.le
  simp only [dot_apply, ← Finset.sum_sub_distrib, ← smul_sub, moved, moving, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    add_sub_cancel_left]
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_smul, mul_comm]; gcongr
  · refine norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
    rw [le_div_iff₀ p, norm_mul, mul_right_comm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.norm_dir k j)).trans (l k)
  · exact norm_le_pi_norm x j

omit t l in
theorem near {v' u'} (h' : IsFrame (σ := σ) (m := m) (w := w) 𝕜 B r z v' u') (t : Tiny B r m c) (l : ∀ j, ‖ε j‖ ≤ ‖c‖) {x : Row} (a : x ∈ levelSubgroup₈ m) :
    ‖dot (moved z v ε) x - dot (moved z v' ε) x‖ ≤ 1 := by
  rw [← sub_add_sub_cancel _ (dot z x)]
  refine ((norm_add_le_max ..).trans (max_le (h.norm_dot_sub_le t l x) ((norm_sub_rev ..).trans_le (h'.norm_dot_sub_le t l x)))).trans ?_
  exact (mul_le_mul_of_nonneg_left a (div_nonneg (norm_nonneg _) ((norm_nonneg _).trans t.le))).trans t.level

theorem norm_dot (x : Row) : ‖dot (moved z v ε) x‖ = ‖dot z x‖ := by
  have p := (norm_pos_iff.2 t.ne).trans_le t.le
  rcases eq_or_ne x 0 with rfl | n
  · simp
  have n : 0 < ‖dot z x‖ := norm_pos_iff.2 ((map_ne_zero_iff _ h.distorts.injective).2 n)
  refine congrArg NNReal.toReal (nnnorm_eq_of_sub_lt (a := dot (moved z v ε) x) (b := dot z x) (NNReal.coe_lt_coe.1 ?_))
  calc _ ≤ _ := h.norm_dot_sub_le t l x
    _ ≤ ‖c‖ / r * B * ‖dot z x‖ := by rw [mul_assoc]; gcongr; exact (h.distorts x).2
    _ < _ := mul_lt_of_lt_one_left n t.lt

theorem hasBoundedDistortion_moved : HasBoundedDistortion (moved z v ε) B := fun x => h.norm_dot t l x ▸ h.distorts x

theorem norm_denominatorInv (k) : ‖denominatorInv (moved z v ε) m k‖ = ‖denominatorInv z m k‖ := by simp only [denominatorInv, norm_prod, norm_inv, h.norm_dot t l]

end IsFrame
end

theorem IsFrame.over {ν α : Type} [Fintype ν] [DecidableEq ν] {𝕜 B r z v m w u} (h : IsFrame (σ := σ) (ν := ν) (m := m) (w := w) 𝕜 B r z v u)
    (p : 0 < r) (q : 0 < w) (A : α → Addr → ℝ) {n : σ → ℕ} {T : ℝ} (l : ∀ᶠ i in σ.𝒰, 0 < n i ∧ n i ≤ T * σ.N i) :
    Over 𝕜 (box n (jetTestFamily (moving z v) _ w u A)) := by
  have o := over_point (σ := σ) A (.const (ℓ ^ m)) q h.distorts h.mem
  obtain ⟨c, t⟩ := exists_tiny B m p
  obtain ⟨C, -, b⟩ := exists_bound (σ := σ) B w
  refine ⟨by simpa only [Fintype.card_prod] using (poly_card ν (l.mono fun _ => And.right)).mul o.poly, ?_, ⟨C + card ν * log ‖c‖⁻¹ * T, ?_⟩,
    .of_forall fun i a => onBox_mem fun r k => ?_⟩
  · filter_upwards [l, o.nonempty] with i l ⟨k⟩ using ⟨fun _ => ⟨0, l.1⟩, k⟩
  · filter_upwards [l, b (.const (ℓ ^ m))] with i l b a r k
    refine (norm_onBox_le (exp_pos (C * σ.N i)).le t.ne t.le_one (fun r k => .of_eval fun ε l => ?_) r k).trans ?_
    · rw [jetTestFamily, Matrix.of_apply]; split_ifs with j
      · rw [map_mul, norm_mul, h.norm_eval i k fun j => (l j).trans t.le, ← h.norm_denominatorInv t l, ← norm_mul, ← MvPolynomial.coeff_map, Thin.eval_monic]
        exact b _ (h.hasBoundedDistortion_moved t l) _ j.1 _ _
      · simp [exp_nonneg]
    · rw [add_mul, exp_add]; gcongr; exact t.loss_le _ l.2
  · rw [jetTestFamily, Matrix.of_apply]; split_ifs
    exacts [(polys 𝕜).mul_mem (h.mem_coeff i k) (Thin.coeff_monic_mem h.moving_mem _ _ _ _), zero_mem _]

end SteinbergRankThree.Coordinates.Many
