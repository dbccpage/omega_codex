import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.Poles.QuotientsOfIntegers
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Conjugates

noncomputable section

open Real Finset Filter Module NumberField PadicInt FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth

namespace FontaineMazurTheory.DeRham.Integral.Poles

variable {E κ : Type} [Field E] [NumberField E] [Fintype κ] [DecidableEq κ] (b : Basis κ ℤ (𝓞 E))
  {N Q M : ℕ} [NeZero N]

theorem exists_small_form (π' : 𝓞 E →+* ZMod N) (eq : N = M * Q) (lt : Q ^ Fintype.card κ < N) :
    ∃ (u : ZMod N) (f : 𝓞 E →ₗ[ℤ] ℤ), f 1 ≠ 0 ∧ (∀ z, f z = π' z * u) ∧ ∀ i, |f (b i)| ≤ M := by
  have pos : 0 < M := Nat.pos_of_mul_pos_right (eq ▸ NeZero.pos N)
  obtain ⟨u, v, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (u : ZMod N) i =>
    (⟨(π' (b i) * u).val / M, Nat.div_lt_of_lt_mul ((ZMod.val_lt _).trans_eq eq)⟩ : Fin Q)) (by simpa)
  obtain ⟨f, hf⟩ : ∃ f : 𝓞 E →ₗ[ℤ] ℤ, ∀ i, f (b i) = (π' (b i) * u).val - (π' (b i) * v).val :=
    ⟨_, b.constr_basis ℤ _⟩
  have key (z) : f z = π' z * (u - v) := by
    rw [← b.sum_repr z]
    simp only [map_sum, map_zsmul, hf, sum_mul, Int.cast_sum]
    simp [mul_sub, mul_assoc]
  refine ⟨_, f, fun e => ne (by simpa [e, sub_eq_zero] using (key 1).symm), key, fun i => ?_⟩
  have := congrArg (fun g => M * (g i).val) same
  dsimp only at this
  rw [hf, abs_le]
  generalize (π' (b i) * u).val = x, (π' (b i) * v).val = y at *
  have := Nat.div_add_mod x M; have := Nat.div_add_mod y M; have := x.mod_lt pos; have := y.mod_lt pos
  omega

theorem exists_form_near {f : 𝓞 E →ₗ[ℤ] ℤ} (ne : f 1 ≠ 0) (t : κ → ℝ) :
    ∃ y, ∀ i, |f (y * b i) - t i| ≤ ∑ j, |(f (b j * b i) : ℝ)| := by
  have expand (v : κ → ℤ) (z) : f (b.equivFun.symm v * z) = ∑ j, v j * f (b j * z) := by
    simp only [Basis.equivFun_symm_apply, sum_mul, smul_mul_assoc, map_sum, map_zsmul, smul_eq_mul]
  let G : Matrix κ κ ℤ := .of fun j i => f (b j * b i)
  have det : G.det ≠ 0 := fun zero => by
    obtain ⟨v, v0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 zero
    have : f ∘ₗ LinearMap.mulLeft ℤ (b.equivFun.symm v) = 0 := b.ext fun i => (expand ..).trans (congrFun hv i)
    obtain ⟨d, pos, ⟨z, hz⟩, -⟩ := (houseLE_iff.2 (le_exp_log _)).exists_dvd (b.equivFun.symm.map_ne_zero_iff.2 v0)
    have : f (d • 1) = 0 := by rw [nsmul_one, hz]; exact LinearMap.congr_fun this z
    rw [map_nsmul] at this
    simp [ne, pos.ne'] at this
  obtain ⟨x, rfl⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det
    ((Int.castRingHom ℝ).mapMatrix G)).2 (by rw [← RingHom.map_det]; simpa using det)) t
  refine ⟨b.equivFun.symm fun j => round (x j), fun i => ?_⟩
  change |_ - ∑ j, x j * (f (b j * b i) : ℝ)| ≤ _
  rw [expand, Int.cast_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [Int.cast_mul, ← sub_mul, abs_mul, abs_sub_comm]
  exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [abs_sub_round (x j)])

theorem norm_map_le {V : Type} [SeminormedAddCommGroup V] (g : 𝓞 E →+ V) {ε : ℝ} (h : ∀ i, ‖g (b i)‖ ≤ ε) (z) :
    ‖g z‖ ≤ (∑ i, |(b.repr z i : ℝ)|) * ε := by
  conv_lhs => rw [← b.sum_repr z, map_sum]
  rw [sum_mul]
  exact norm_sum_le_of_le _ fun i _ => by grw [map_zsmul, norm_zsmul_le, h, Int.norm_eq_abs]

theorem exists_character_near (π' : 𝓞 E →+* ZMod N) (eq : N = M * Q) (lt : Q ^ Fintype.card κ < N)
    (ω : 𝓞 E →+ UnitAddCircle) : ∃ u, ∀ z, ‖ZMod.toAddCircle (π' z * u) - ω z‖ ≤
      (∑ i, |(b.repr z i : ℝ)|) * ((∑ i, ∑ j, ∑ k, |(b.repr (b j * b i) k : ℝ)|) / Q) := by
  have N0 := NeZero.pos N
  have M0 : 0 < M := Nat.pos_of_mul_pos_right (eq ▸ N0)
  obtain ⟨u, f, ne, hf, small⟩ := exists_small_form b π' eq lt
  choose t ht using fun i => QuotientAddGroup.mk_surjective (ω (b i))
  obtain ⟨y, near⟩ := exists_form_near b ne fun i => N * t i
  refine ⟨π' y * u, norm_map_le b (.mk' (fun z => ZMod.toAddCircle (π' z * (π' y * u)) - ω z)
    fun _ _ => by simp only [map_add, add_mul]; abel) fun i => ?_⟩
  rw [AddMonoidHom.mk'_apply, mul_left_comm, ← mul_assoc, ← map_mul, ← hf, ZMod.toAddCircle_intCast, ← ht,
    ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  have bound (z) : |(f z : ℝ)| ≤ (∑ i, |(b.repr z i : ℝ)|) * M :=
    norm_map_le b f.toAddMonoidHom (fun i => by rw [Int.norm_eq_abs]; exact_mod_cast small i) z
  grw [div_sub' (by positivity), norm_eq_abs, abs_div, near, Nat.abs_cast, sum_le_sum fun j _ => bound (b j * b i),
    ← sum_mul, eq, Nat.cast_mul, mul_comm, mul_div_mul_left _ _ (by positivity)]
  gcongr ?_ / _
  exact single_le_sum (f := fun i => ∑ j, ∑ k, |(b.repr (b j * b i) k : ℝ)|) (fun _ _ => by positivity) (mem_univ i)

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (ι : 𝓞 E →+* ℤ_[ℓ])

def fractions (D : 𝓞 E) (Λ : ℝ) : Set ℚ_[ℓ] := (↑) '' {a : ℤ_[ℓ] | ∃ y, a * ι D = ι y ∧ HouseLE y Λ}

theorem eventually_exists_near : ∀ᶠ Λ : ℝ in atTop, ∃ n : ℕ, n + 1 ≤ Λ ^ 2 ∧ ∀ D ≠ 0,
    ∀ ω : ℚ_[ℓ] →+ UnitAddCircle, ∃ u : ZMod (ℓ ^ n), ∀ a : ℤ_[ℓ], ↑a ∈ fractions ι D Λ →
      ‖ZMod.toAddCircle (toZModPow n a * u) - ω a‖ ≤ exp (-Λ) := by
  classical
  obtain ⟨C, hC⟩ := Deficiency.exists_sum_repr_le E
  set b := RingOfIntegers.basis E
  set k := Fintype.card (Free.ChooseBasisIndex ℤ (𝓞 E))
  have one := hℓ.out.one_lt
  have half : 1 / 2 ≤ log ℓ := le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast one))
  filter_upwards [eventually_ge_atTop (8 * (k + 1) : ℝ),
    tendsto_exp_atTop.eventually_ge_atTop (C * ∑ i, ∑ j, ∑ k, |(b.repr (b j * b i) k : ℝ)|)] with Λ large large'
  have k0 := k.cast_nonneg (α := ℝ)
  obtain ⟨e, lower, upper⟩ : ∃ e : ℕ, 6 * Λ ≤ e ∧ e ≤ 7 * Λ :=
    ⟨_, Nat.le_ceil _, (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)⟩
  refine ⟨e * k + e, by push_cast; nlinarith, fun D ne ω => ?_⟩
  obtain ⟨u, near⟩ := exists_character_near b ((toZModPow (e * k + e)).comp ι) (pow_add ..)
    (by rw [← pow_mul]; exact Nat.pow_lt_pow_right one (Nat.lt_add_of_pos_right (by rify; linarith)))
    (.mk' (fun y => ω (ι y / ι D)) (by simp [add_div]))
  refine ⟨toZModPow _ (ι D) * u, ?_⟩
  rintro a ⟨a', ⟨y, eq, hy⟩, same⟩
  obtain rfl : a' = a := Subtype.ext same
  have := near y
  rw [AddMonoidHom.mk'_apply, RingHom.comp_apply, ← eq, RingHom.map_mul, mul_assoc, PadicInt.coe_mul,
    mul_div_cancel_right₀ _ (by simpa using map_ne ι ne)] at this
  have high : exp (3 * Λ) ≤ (ℓ ^ e : ℕ) := by
    rw [← le_log_iff_exp_le (by positivity), Nat.cast_pow, log_pow]; nlinarith
  grw [this, hC, houseLE_iff.1 hy, ← high, ← mul_div_assoc, mul_right_comm, large', ← exp_add, ← exp_sub]
  exact exp_le_exp.2 (by linarith)

end FontaineMazurTheory.DeRham.Integral.Poles
