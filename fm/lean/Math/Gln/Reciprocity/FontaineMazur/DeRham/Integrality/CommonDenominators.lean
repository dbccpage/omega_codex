import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.LineModuloPrime
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.LineInMovingFamily

open Finset Real Filter NumberField PadicInt FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth

namespace FontaineMazurTheory.DeRham.Integral

theorem exists_basis_repr_le (E : Type) [Field E] [NumberField E] : ∃ (m : ℕ) (ω : Module.Basis (Fin m) ℤ (𝓞 E))
    (C : ℝ), ∀ z h, HouseLE z h → ∀ i, |(ω.repr z i : ℝ)| ≤ exp (C + h) := by
  obtain ⟨C, hC⟩ := Deficiency.exists_sum_repr_le E
  refine ⟨_, (RingOfIntegers.basis E).reindex (Fintype.equivFin _), log C, fun z h hz i => ?_⟩
  grw [Module.Basis.repr_reindex_apply, exp_add, ← le_exp_log, ← houseLE_iff.1 hz, ← hC]
  exact single_le_sum (f := fun a => |((RingOfIntegers.basis E).repr z a : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ _)

theorem IsMoving.mono {Ω : Type} [AddCommGroup Ω] [Finite Ω] {M : Model} {F} {C C' θ θ' d x D : ℝ}
    {Θ : ℝ → M.Point Ω} (h : IsMoving M F C θ d x D Θ) (hC : C ≤ C') (one : 1 ≤ C') (hθ : θ ≤ θ') (pos : 0 ≤ θ')
    (x0 : 0 ≤ x) (D0 : 0 ≤ D) : IsMoving M F 1 θ' d x ((C' * √D) ^ 2) Θ := by
  have le : D ≤ (C' * √D) ^ 2 := by grw [← one, one_mul, sq_sqrt D0]
  have := h.pos
  refine ⟨h.pos, fun μ hμ => ?_, fun μ hμ => M.height_mono (h.height μ hμ) ?_,
    fun μ hμ => (h.shear μ hμ).trans (by gcongr), fun X hX => (h.congruent X hX).trans (by gcongr)⟩
  · grw [h.norm_le μ hμ, hC, one_mul, sqrt_sq (by positivity)]
  · have := zero_le_one.trans hμ.1
    gcongr

theorem exists_log_mem {D : ℝ} (le : 4 ≤ D) : ∃ T : ℕ, 0 < T ∧ D / 4 ≤ log T ∧ log T ≤ D / 2 := by
  have pos := Nat.ceil_pos.2 (exp_pos (D / 4))
  refine ⟨_, pos, (le_log_iff_exp_le (mod_cast pos)).2 (Nat.le_ceil _), (log_le_iff_le_exp (mod_cast pos)).2 ?_⟩
  rw [show D / 2 = D / 4 + D / 4 by ring, exp_add]
  nlinarith [Nat.ceil_lt_add_one (exp_pos (D / 4)).le, add_one_le_exp (D / 4)]

theorem eventually_log_mul_le {A B c a b : ℝ} (A0 : 0 ≤ A) (B0 : 0 ≤ B) (hc : c < 1) (lt : a < b) :
    ∀ᶠ x : ℝ in atTop, A * log (1 + B / x ^ (-c)) * x ^ a ≤ 1 / 3 * x ^ b := by
  have pos : 0 < (b - a) / 2 := by linarith
  filter_upwards [eventually_ge_atTop 2, eventually_mul_rpow_le B hc one_half_pos,
    eventually_mul_rpow_le (A / ((b - a) / 2)) (a := (b - a) / 2 + a) (b := b) (c := 1 / 3) (by linarith) (by simp)]
    with x two h h'
  have x0 : 0 < x := by linarith
  have : 1 + B / x ^ (-c) ≤ x := by rw [rpow_neg x0.le, div_inv_eq_mul]; rw [rpow_one] at h; linarith
  grw [this, log_le_rpow_div x0.le pos, ← h', rpow_add x0]
  exact le_of_eq (by ring)

theorem Moves.commonDenominators {R : Rep} {w : ℕ} (moves : Moves R w) (trivial : HasTrivial R) {E : Type} [Field E]
    [NumberField E] (ι : E →+* ℚ_[R.ℓ]) : ∃ c : ℝ, 0 < c ∧ ∀ {a a' : ℝ}, 1 ≤ a → a < a' →
      (∀ᶠ p : ℕ in atTop, R.Good p → IsFraction ι (R.tr (R.frob p)) (log p ^ a) ∧
        IsFraction ι (R.tr (R.frob p)⁻¹) (log p ^ a)) →
      CommonDenominators ι (fun p => p ^ w * R.tr (R.frob p)⁻¹) a' c := by
  obtain ⟨j, hj⟩ := exists_restrict ι
  obtain ⟨m, ω, Cω, hω⟩ := exists_basis_repr_le E
  obtain ⟨K₀, -, ext⟩ := exists_extends j
  obtain ⟨c₀, hc₀, moves⟩ := moves _ (regular R) (isEntry_regular R) m (Fin.pos_iff_nonempty.2 ω.index_nonempty)
  obtain ⟨c, hc, c₁, c₂⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ / 4 ∧ c ≤ 1 / 4 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨c, hc, fun {a a'} one lt fractions => ?_⟩
  have ratio {t : ℤ_[R.ℓ]} {h} : IsFraction ι t h → IsRatio j t h := fun ⟨d, b, pos, eq, hd, hb⟩ =>
    ⟨d, b, pos, PadicInt.ext (by simpa [hj] using eq), (log_le_iff_le_exp (mod_cast pos)).2 hd, houseLE_iff.2 hb⟩
  obtain ⟨a₁, lt, lt'⟩ := exists_between lt
  obtain ⟨θ, hθ, small⟩ := exists_pos_mul_lt (a := (1 / 200 : ℝ)) (by simp) R.copies
  obtain ⟨C, moves⟩ := moves a₁ (by linarith) θ hθ
  obtain ⟨C', hC, C1⟩ := exists_ge_ge C 1
  obtain ⟨l, hl, l_eq⟩ : ∃ l > 0, 4 * l * C' ^ 2 = θ := ⟨θ / (4 * C' ^ 2), by positivity, by field_simp⟩
  obtain ⟨p₀, far⟩ := eventually_atTop.1 (fractions.and (eventually_ge_atTop R.first))
  obtain ⟨Cw, mertens⟩ := Window.abs_weight_sub_le
  have a0 : 0 < a₁ := by linarith
  have hs := step_pos E R.ℓ
  have third : (0 : ℝ) < 1 / 3 := by simp
  filter_upwards [eventually_ge_atTop 1, moves, eventually_share (ι := j) one lt
      (fractions.mono fun p h good => by simpa [Rep.trace, Rep.tr] using ratio (h good).1) trivial ω hω hθ small.le C,
    tendsto_exp_atTop.eventually_ge_atTop (p₀ : ℝ), tendsto_exp_atTop.eventually_ge_atTop (2 ^ Cw : ℝ),
    eventually_le_rpow 4 a0 one_pos, eventually_rpow_le_exp a₁ (half_pos hs),
    eventually_mul_rpow_le (log (R.ℓ ^ R.order.κ : ℕ) + 2 * w + 2 ^ a) lt (c := 1 / 4) (by simp),
    eventually_le_rpow K₀ (b := -c + a₁ * (1 / 2)) (c := C') (by linarith) (by linarith),
    eventually_le_rpow 2 (b := a₁ * (1 / 2)) (c := l * C') (by linarith) (by positivity),
    eventually_mul_rpow_le (m * (300 / l) * C' ^ 2) (a := -c + a₁) (b := a' - c) (by linarith) one_pos,
    eventually_log_mul_le (A := m * (16 / l ^ 2) * C' ^ 2) (c := c) (by positivity) hl.le (by linarith) lt',
    eventually_mul_rpow_le (m * C' ^ 2) lt' third, eventually_le_rpow (log (R.ℓ ^ R.order.κ : ℕ)) (a0.trans lt') third]
    with x x1 moves share hp₀ hw four level heights carries large e₁ e₂ e₃ e₄
  have x0 : 0 < x := by linarith
  have D0 : 0 < x ^ a₁ := by positivity
  obtain ⟨n, hn⟩ : ∃ n, n = ⌈exp (3 * x)⌉₊ := ⟨_, rfl⟩
  obtain ⟨γ, M, A, _, _, s, σ, F, d, Θ, hγ, hσ, hF, moving, fibre⟩ := moves n hn fun i => toZModPow n (j (ω i))
  obtain ⟨s, rfl⟩ : ∃ s' : 𝓞 E →+ A, (fun i => s' (ω i)) = s := ⟨(ω.constr ℤ s).toAddMonoidHom, funext (ω.constr_basis ℤ s)⟩
  obtain ⟨T, T0, T₁, T₂⟩ := exists_log_mem (D := x ^ a₁) (by linarith)
  have := NeZero.of_pos T0
  obtain ⟨t, ht⟩ := exists_trace R n
  have good (q) (hq : q ∈ window x (exp x)) : R.Good q ∧ IsRatio j (R.tr (R.frob q)⁻¹) (log q ^ a) := by
    obtain ⟨prime, ge, -⟩ := mem_window.1 hq
    obtain ⟨h, first⟩ := far q (Nat.cast_le.1 (hp₀.trans ge))
    exact ⟨⟨prime, first⟩, ratio (h ⟨prime, first⟩).2⟩
  have r_sq : (C' * √(x ^ a₁)) ^ 2 = C' ^ 2 * x ^ a₁ := by rw [mul_pow, sq_sqrt D0.le]
  have log_le : log T ≤ (C' * √(x ^ a₁)) ^ 2 := by grw [r_sq, ← C1]; linarith
  rw [rpow_add x0] at carries e₁
  rw [rpow_mul x0.le, ← sqrt_eq_rpow] at carries large
  obtain ⟨D, e, pos, size, integral, few⟩ := ext.exists_denominators (n := n) (T := T) ω (s := window x (exp x))
    (α := fun q => (R.ℓ ^ R.order.κ : ℕ) * ((q ^ w : ℕ) * R.tr (R.frob q)⁻¹))
    (fun q hq => ((good q hq).2.natCast_mul _ le_rfl).natCast_mul _ <| by
      have h₁ := (log_mem_of_mem_window hq).2
      have h₂ := rpow_le_rpow (log_natCast_nonneg q) h₁ (zero_le_one.trans one)
      have h₃ := self_le_rpow_of_one_le x1 one
      rw [mul_rpow zero_le_two x0.le] at h₂
      rw [Nat.cast_pow q, log_pow]
      linear_combination (w : ℝ) * h₁ + h₂ + 2 * (w : ℝ) * h₃ + log (R.ℓ ^ R.order.κ : ℕ) * x1.trans h₃ + heights + T₁)
    (by
      have h₁ : #(window x (exp x)) ≤ ⌈exp x * exp x⌉₊ := (card_filter_le ..).trans (by simp)
      have h₂ : (#(window x (exp x)) : ℝ) + 2 ≤ 4 * (exp x * exp x) := by
        grw [h₁]
        nlinarith [Nat.ceil_lt_add_one (mul_self_nonneg (exp x)), one_le_exp x0.le]
      grw [h₂, T₂, level, hn, ← Nat.le_ceil, show 3 * x = x + x + x by ring, exp_add, exp_add]
      linarith)
    fun N _ Z z K hK order carry => Setting.exists_common (M := M.toModel) (F := F) (d := d) (Θ := Θ) (ϑ := x ^ (-c))
      (r := C' * √(x ^ a₁)) (y := R.copies⁻¹ • M.neg (ZMod T)) (Z := fun v => Z (t v.1))
      (f := fun e => scalar j n s ((R.ℓ ^ R.order.κ : ℕ) * e.val))
      { moving := moving.mono hC C1 (by
          rw [← rpow_mul_natCast x0.le]
          exact rpow_le_rpow_of_exponent_le x1 (by push_cast; linarith)) (by positivity) x0.le D0.le
        pos := by positivity
        one := rpow_le_one_of_one_le_of_nonpos x1 (by linarith)
        r_pos := by positivity
        x_pos := x0
        weight_le := by linarith [(abs_le.1 (mertens le_rfl hw x0.le)).2]
        log_le
        norm_le := (norm_seed_le ..).trans (sqrt_le_iff.2 ⟨by positivity, log_le⟩)
        height := by simpa using M.height_smul (M.height_neg (ZMod T)) R.copies⁻¹
        order_le := order
        carry := ⟨K, by linarith, fun q hq v u u' e => by
          have conj : R.tr (M.φ q v)⁻¹ = R.tr (R.frob q)⁻¹ := by
            obtain ⟨g, hg⟩ := isConj_iff.1 (M.isConj (good q hq).1 v)
            rw [← hg, conj_inv, R.tr_mul_comm, inv_mul_cancel_left]
          convert carry q hq (t u.1) (t (F q v u').1) e.val e.val_le using 4
          simp only [Prod.fst_add, hF q hq, scalar_apply, add_mul, Matrix.smul_mul, one_mul, map_add, map_nsmul,
            map_smul, ht, Rep.trMod, conj, map_mul, map_natCast]
          simp only [nsmul_eq_mul, smul_eq_mul]
          ring_nf⟩ }
      hl (by linarith) fun μ hμ => le_trans (by rw [r_sq, ← l_eq]; linarith)
        (share n hn M T s hγ T₁ T₂ hσ (moving.norm_le μ hμ) (fibre μ hμ))
  have ℓ0 := R.prime.out.pos
  rw [r_sq] at size few
  refine ⟨D * R.ℓ ^ R.order.κ, e, by positivity, ?_, fun q hq => (integral q hq).imp_right fun ⟨b, hb⟩ => ⟨b, ?_⟩, ?_⟩
  · rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    linear_combination size + e₂ + e₃ + e₄
  · linear_combination few + x * e₁
  · rw [← hj, ← hb]
    push_cast
    ring

end FontaineMazurTheory.DeRham.Integral
