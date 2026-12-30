import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.LineInFibre
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.TranslatesOfTrace
import Gln.Reciprocity.FontaineMazur.DeRham.Integrality.SmallResidues
import Gln.Reciprocity.FontaineMazur.Traces.Deficiency.Conjugates

noncomputable section

open Finset Filter Real NumberField PadicInt FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Growth CatZeroCone
open scoped RealInnerProductSpace NNReal Pointwise

namespace FontaineMazurTheory.DeRham.Integral

theorem eventually_mul_rpow_le (C : ℝ) {a b c : ℝ} (lt : a < b) (pos : 0 < c) :
    ∀ᶠ x : ℝ in atTop, C * x ^ a ≤ c * x ^ b := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 lt)).const_mul_atTop pos).eventually_ge_atTop C,
    eventually_gt_atTop 0] with x h hx
  grw [h, mul_assoc, ← rpow_add hx, sub_add_cancel]

theorem eventually_le_rpow (C : ℝ) {b c : ℝ} (hb : 0 < b) (pos : 0 < c) : ∀ᶠ x : ℝ in atTop, C ≤ c * x ^ b := by
  simpa using eventually_mul_rpow_le C hb pos

theorem eventually_rpow_le_exp (a : ℝ) {c : ℝ} (pos : 0 < c) : ∀ᶠ x : ℝ in atTop, x ^ a ≤ c * exp x :=
  ((isLittleO_rpow_exp_atTop a).bound pos).mono fun _ h => (le_abs_self _).trans (by simpa using h)

theorem eventually_rpow_le_level (a : ℝ) {c : ℝ} (pos : 0 < c) : ∀ᶠ x : ℝ in atTop, x ^ a ≤ ⌈exp (3 * x)⌉₊ * c := by
  filter_upwards [eventually_rpow_le_exp a pos, eventually_ge_atTop 0] with x h hx
  grw [h, ← Nat.le_ceil, mul_comm]
  gcongr
  linarith

variable {R : Rep} {E A : Type} [Field E] [NumberField E] [AddCommGroup A] {ι : 𝓞 E →+* ℤ_[R.ℓ]} {n : ℕ}

variable (R) in
abbrev Square (n : ℕ) : Type := Matrix R.Index R.Index (ZMod (R.ℓ ^ n))

variable (ι n) in
@[simps!] def scalar (s : 𝓞 E →+ A) : 𝓞 E →+ Square R n × A :=
  .mk' (fun z => (toZModPow n (ι z) • 1, s z)) (by simp [add_smul])

theorem inner_graph_le_of_contains [Finite A] (trivial : HasTrivial R) {K₀ γ Y Y' U b ν : ℝ} (ext : Extends ι K₀)
    {M : R.Level (R.level n) γ} (s : 𝓞 E →+ A) {σ : ∀ q, M.Place q → Equiv.Perm (Square R n × A)}
    (hσ : ∀ q v ω, σ q v ω = (matrixMod (regular R) n (M.φ q v) * ω.1, ω.2)) {S : Digits R.ℓ n} {T : ℕ} [NeZero T]
    (sub : S.diff ⊆ ball ι n Y) (hT : log T ≤ Y)
    (hY : log (R.ℓ ^ R.order.κ : ℕ) + (log (Fintype.card R.Index) + Y) ≤ Y') (level : Y' ≤ n * step E R.ℓ)
    {𝒮 : Set (Square R n × A)} (mem : ∀ z, HouseLE z (Y' + 1) → scalar ι n s z ∈ 𝒮) {mark h h'}
    (contains : Contains M.toPoints mark 𝒮 U) (hb : 0 < b) (F : M.IsFibre σ (M.eta σ mark 1 b) U ν h)
    (F' : M.IsFibre (fun p v => R.left n (M.φ p v))
      (M.eta (fun p v => R.left n (M.φ p v)) (M.noise (R.kept S (fun i => (R.base i)⁻¹) 1)) 1 b) U ν h')
    {y : M.Point (ZMod T)} (height : M.HeightLE y 0) :
    ⟪M.sum h' y, graph M.toPoints fun e => (e.val : ZMod (R.ℓ ^ n)) • R.vec n 1 1⟫ ≤
      ⟪M.sum h y, graph M.toPoints fun e => scalar ι n s ((R.ℓ ^ R.order.κ : ℕ) * e.val)⟫ +
        √(log (Nat.card (ZMod T))) * (4 * U + 4 * (U + 4 * K₀)) + (‖h‖ + ‖h'‖ + ‖y‖) * (2 * K₀) := by
  obtain ⟨T₁, h₁⟩ := exists_hom (matrixMod (regular R) n) (regular_eq_sum R n)
  obtain ⟨T₂, h₂⟩ := exists_hom (R := R) (n := n) (fun _ => (1 : ZMod (R.ℓ ^ n))) fun g => by
    simp [← map_sum, trivial.sum_coord]
  obtain ⟨Z, K, zero, small, carry⟩ := ext n s
  let Φ (v) : Square R n × A := (T₁ v, Z (T₂ v))
  have key {J : Type} [Fintype J] (c : J → R.Copy) (z : J → 𝓞 E) (v)
      (hz : HouseLE (E := E) ((R.ℓ ^ R.order.κ : ℕ) * ∑ i, z i) Y') :
      Φ v - Φ (v - ∑ i, toZModPow n (ι (z i)) • R.vec n (c i) 1) -
        scalar ι n s ((R.ℓ ^ R.order.κ : ℕ) * ∑ i, z i) ∈ Prod.mk 0 '' K := by
    refine ⟨_, carry (T₂ (v - ∑ i, toZModPow n (ι (z i)) • R.vec n (c i) 1)) 0 _ (hz.mono level), ?_⟩
    simp [Φ, h₁, h₂, zero, ← sum_smul, ← mul_sum, smul_smul, mul_comm]
  rw [← Set.ncard_image_of_injective K (Prod.mk_right_injective (0 : Square R n))] at small
  refine inner_graph_le_of_fibres hb F F' (T := Φ) (fun p v ω ω' => ?_) ?_ height
    ((sqrt_logRange_le fun a => ?_).trans small)
  · have this (g) : T₁ (R.translate n g 1 ω') = matrixMod (regular R) n g * T₁ ω' ∧ T₂ (R.translate n g 1 ω') = T₂ ω' := by
      induction ω' using Rep.Sample.induction with
      | vec c g' => simp [h₁, h₂]
      | add v v' h h' => simp [h, h', mul_add]
      | smul a v h => simp [h]
    simp [hσ, Φ, Rep.left_apply, this, mul_add]
  · choose lift short spec using fun u => sub (S.mem_diff_of_mem (S.low_mem u))
    let z (v : R.Sample n) (i) := lift (((R.r : ZMod (R.ℓ ^ n))⁻¹ • R.read n (R.base i)⁻¹ 1⁻¹) v)
    have hz (v) : HouseLE (E := E) ((R.ℓ ^ R.order.κ : ℕ) * ∑ i, z v i) Y' := by
      refine ((houseLE_natCast le_rfl).mul fun e => ?_).mono hY
      rw [exp_add, exp_log (mod_cast Fintype.card_pos), RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum]
      exact (norm_sum_le_of_le _ fun i _ => short _ e).trans (by simp)
    refine (contains (R.isUniform_kept S R.inv_base_injective 1) Φ
      (fun v => Φ v - Φ (R.kept S (fun i => (R.base i)⁻¹) 1 v) - scalar ι n s ((R.ℓ ^ R.order.κ : ℕ) * ∑ i, z v i))
      fun v v' same e => ?_).trans ?_
    · convert mem _ ((hz v).sub (hz v')) using 1
      rw [same] at e
      rw [map_sub]
      linear_combination (norm := abel) e
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ((sqrt_logRange_le fun v => ?_).trans small) (by simp))
    simpa only [z, spec, Rep.kept, Digits.kept] using key (fun i => (R.base i)⁻¹) (z v) v (hz v)
  · have := key (fun _ : Unit => 1) (fun _ => a.2.val) a.1
    simp only [Fintype.sum_unique, map_natCast] at this
    exact this (((houseLE_natCast le_rfl).mul (houseLE_natCast (log_natCast_mono a.2.val_le))).mono
      (by linarith [log_natCast_nonneg (Fintype.card R.Index)]))

variable {a a₁ C θ : ℝ} (one : 1 ≤ a) (lt : a < a₁)
  (ratio : ∀ᶠ p : ℕ in atTop, R.Good p → IsRatio ι (R.trace p 1) (log p ^ a))
include one lt ratio

theorem eventually_fibre (pos : 0 < θ) (C0 : 0 ≤ C) : ∀ᶠ x : ℝ in atTop, ∀ n, n = ⌈exp (3 * x)⌉₊ →
    ∃ S : Digits R.ℓ n, S.diff ⊆ ball ι n (3 / 4 * x ^ a₁) ∧ ∀ {γ b ν : ℝ} (M : R.Level (R.level n) γ) (T : ℕ) [NeZero T],
      γ ≤ exp (C * x) → 0 < b → 0 < ν → |log ν| ≤ C * x → log T ≤ x ^ a₁ / 2 →
      ∃ y, M.IsFibre (fun p v => R.left n (M.φ p v)) (M.eta (fun p v => R.left n (M.φ p v))
          (M.noise (R.kept S (fun i => (R.base i)⁻¹) 1)) 1 b) (θ * √(x ^ a₁)) ν y ∧
        ‖y‖ ≤ √(R.dim * degree E + 8 * θ ^ 2) * √(x ^ a₁) ∧
        log T - (θ * √(x ^ a₁)) ^ 2 - 8 * (θ * √(x ^ a₁)) * √(log T) ≤ R.copies *
          ⟪M.sum y (R.copies⁻¹ • M.neg (ZMod T)), graph M.toPoints fun e => (e.val : ZMod (R.ℓ ^ n)) • R.vec n 1 1⟫ := by
  obtain ⟨c, c0, C₁, digits⟩ := exists_digits_carry_le ι
  obtain ⟨C₂, hC₂, precise⟩ := R.exists_precise
  obtain ⟨p₀, ratio⟩ := eventually_atTop.1 ratio
  replace hC₂ : (1 : ℝ) ≤ C₂ := mod_cast hC₂
  have hd := degree_pos E
  have hs := step_pos E R.ℓ
  have hc := R.copies_pos
  have hdim := R.dim_pos
  have hℓ : 0 < log R.ℓ := by linarith [R.half_le_log_ℓ]
  have a0 : 0 < a₁ := by linarith
  have four : 4 ≤ C₂ * (C + 4) := by nlinarith
  filter_upwards [eventually_ge_atTop 1, tendsto_exp_atTop.eventually_ge_atTop (p₀ : ℝ),
    eventually_le_rpow (c + step E R.ℓ + R.copyLevel * step E R.ℓ) a0 (c := 1 / 4) (by simp),
    eventually_rpow_le_level a₁ hs, eventually_le_rpow (R.copies * R.dim * log R.ℓ) a0 (pow_pos pos 2),
    eventually_rpow_le_level a₁ (c := R.copies * R.dim * log R.ℓ / θ ^ 2) (by positivity),
    eventually_mul_rpow_le (C₁ * (C₂ * (C + 4) + 2 * C + 2) ^ a) lt (c := θ ^ 2 / (12 * R.copies * R.dim)) (by positivity)]
    with x x1 hp₀ long level long' level' cheap n hn
  rw [← hn] at level level'
  have D0 : 0 < x ^ a₁ := by positivity
  generalize x ^ a₁ = D at *
  have n0 : 0 < n := hn ▸ Nat.ceil_pos.2 (exp_pos _)
  have hl : 0 ≤ R.copyLevel * step E R.ℓ := by positivity
  obtain ⟨k, k₁, k₂⟩ := exists_mul_step E R.ℓ (y := D / 2) (by positivity)
  have low : R.copyLevel ≤ k := Nat.cast_le.1 (le_of_mul_le_mul_right (by linarith) hs)
  have high : k + R.copyLevel ≤ n := Nat.cast_le.1 (le_of_mul_le_mul_right (by push_cast; linarith) hs)
  obtain ⟨S, rfl, sub, carry⟩ := digits (show k ≤ n by omega)
  refine ⟨S, sub.trans (ball_mono ι (by linarith)), fun {γ b ν} M T _ hγ hb hν size hT => ?_⟩
  obtain ⟨ν₁, ν₂⟩ := abs_le.1 size
  have Cx : 0 ≤ C * x := by positivity
  have hP : R.Precise M (θ ^ 2 * D / (R.copies * R.dim * log R.ℓ * n)) (exp (C₂ * ((C + 4) * x))) := by
    refine precise (Λ := exp ((C + 4) * x)) M (by omega) ?_ (hγ.trans (by gcongr; simp)) ?_ (exp_nat_mul ..).ge
    · grw [level']
      exact le_of_eq (by field_simp)
    have : n ≤ exp ((C + 4) * x) := calc
      _ ≤ exp (3 * x) + 1 := hn ▸ (Nat.ceil_lt_add_one (exp_pos _).le).le
      _ ≤ exp (3 * x) * exp x := by nlinarith [add_one_le_exp x, add_one_le_exp (3 * x)]
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith
    grw [← this, ← long']
    exact le_of_eq (by field_simp)
  have shift (u) : exp u * ν = exp (u + log ν) := by rw [exp_add, exp_log hν]
  obtain ⟨y, fibre, norm, line⟩ := exists_fibre_line (U := θ * √D) (X := exp (C₂ * ((C + 4) * x) + C * x))
    (f := fun e : ZMod T => e.val) hP low high (by positivity)
    (by rw [R.unit_sq, mul_pow, sq_sqrt D0.le]; field_simp) hb hν (by simpa) (by rw [shift, exp_le_exp]; linarith) sub
    (fun e => ⟨e.val, houseLE_natCast ((log_natCast_mono e.val_le).trans (by linarith)), by simp only [map_natCast]⟩)
    fun p hp => by
      obtain ⟨prime, ge, le⟩ : p.Prime ∧ exp (C₂ * ((C + 4) * x)) ≤ p ∧ p ≤ exp ((C₂ * (C + 4) + 2 * C + 2) * x) := by
        simp only [mem_window, shift, ← exp_add] at hp
        obtain h | h := hp <;>
          exact ⟨h.1, (exp_le_exp.2 (by linarith)).trans h.2.1, h.2.2.le.trans (exp_le_exp.2 (by linarith))⟩
      have hx := mul_le_mul_of_nonneg_right four (zero_le_one.trans x1)
      refine (carry (h := ((C₂ * (C + 4) + 2 * C + 2) * x) ^ a) (one_le_rpow (by linarith) (by linarith))
        ((ratio p (Nat.cast_le.1 (hp₀.trans ((exp_le_exp.2 (by linarith)).trans ge)))
          ⟨prime, Nat.cast_le.1 (hP.first_le.trans ge)⟩).mono
          (rpow_le_rpow (log_natCast_nonneg p) ((log_le_iff_le_exp (mod_cast prime.pos)).2 le) (by linarith)))).trans ?_
      grw [mul_rpow (by positivity) (by positivity), ← mul_assoc, cheap]
      exact le_of_eq (by field_simp)
  refine ⟨y, fibre, ?_, by simpa only [Nat.card_zmod] using line⟩
  rw [← sqrt_mul' _ D0.le]
  rw [mul_pow, sq_sqrt D0.le, log_eq_mul_step E] at norm
  have : S.k * step E R.ℓ ≤ D := by linarith
  exact le_sqrt_of_sq_le (by linear_combination norm + (R.dim : ℝ) * degree E * this)

omit one lt ratio in
theorem norm_seed_le (P : Points) (T : ℕ) [NeZero T] : ‖R.copies⁻¹ • P.neg (ZMod T)‖ ≤ √(log T) := by
  refine le_sqrt_of_sq_le ?_
  grw [EuclideanCone.norm_smul, mul_pow, P.norm_neg_sq, NNReal.coe_inv, inv_le_one_of_one_le₀ R.one_le_copies]
  simp

theorem eventually_share (trivial : HasTrivial R) {m : ℕ} (ω : Module.Basis (Fin m) ℤ (𝓞 E)) {Cω : ℝ}
    (hω : ∀ z h, HouseLE z h → ∀ i, |(ω.repr z i : ℝ)| ≤ exp (Cω + h)) (pos : 0 < θ) (hθ : R.copies * θ ≤ 1 / 200)
    (C : ℝ) : ∀ᶠ x : ℝ in atTop, ∀ n, n = ⌈exp (3 * x)⌉₊ → ∀ {γ : ℝ} (M : R.Level (R.level n) γ) (T : ℕ) [NeZero T]
      {A : Type} [AddCommGroup A] [Finite A] (s : 𝓞 E →+ A) {σ : ∀ q, M.Place q → Equiv.Perm (Square R n × A)} {h},
      γ ≤ exp (C * x) → x ^ a₁ / 4 ≤ log T → log T ≤ x ^ a₁ / 2 →
      (∀ q v ω, σ q v ω = (matrixMod (regular R) n (M.φ q v) * ω.1, ω.2)) → ‖h‖ ≤ C * √(x ^ a₁) →
      IsFibreOver M.toModel σ (seeds (fun i => scalar ι n s (ω i)) (exp (x ^ a₁))) (C * x) (θ * √(x ^ a₁)) h →
      θ * x ^ a₁ ≤ ⟪M.sum h (R.copies⁻¹ • M.neg (ZMod T)),
        graph M.toPoints fun e => scalar ι n s ((R.ℓ ^ R.order.κ : ℕ) * e.val)⟫ := by
  obtain ⟨K₀, K0, ext⟩ := exists_extends ι
  have a0 : 0 < a₁ := by linarith
  have hc := R.one_le_copies
  filter_upwards [eventually_gt_atTop 0, eventually_fibre one lt ratio pos (abs_nonneg C),
    eventually_rpow_le_level a₁ (step_pos E R.ℓ), eventually_le_rpow (Cω + 1) a0 (c := 1 / 8) (by simp),
    eventually_le_rpow (log (R.ℓ ^ R.order.κ : ℕ) + log (Fintype.card R.Index)) a0 (c := 1 / 8) (by simp),
    ((tendsto_sqrt_atTop.comp (tendsto_rpow_atTop a0)).const_mul_atTop pos).eventually_ge_atTop
      ((C + √(R.dim * degree E + 8 * θ ^ 2) + 9) * (2 * K₀))] with x x0 fibres level l₁ l₂ l₃
  rintro n hn γ M T _ A _ _ s σ h hγ T₁ T₂ hσ norm ⟨mark, b, ν, hb, size, contains, F⟩
  rw [← hn] at level
  have D0 : 0 < x ^ a₁ := by positivity
  simp only [Function.comp] at l₃
  generalize x ^ a₁ = D at *
  obtain ⟨S, sub, fibres⟩ := fibres n hn
  obtain ⟨y, F', norm', line⟩ := fibres M T (by grw [hγ, ← le_abs_self]) hb F.pos (by grw [size, ← le_abs_self]) T₂
  have main := inner_graph_le_of_contains trivial ext s hσ (Y' := 7 / 8 * D) sub (by linarith) (by linarith) (by linarith)
    (fun z hz => by
      refine ⟨ω.repr z, fun i => (hω z _ hz i).trans (exp_le_exp.2 (by linarith)), ?_⟩
      simp only [← map_zsmul, ← map_sum, ω.sum_repr]) contains hb F F'
    (y := R.copies⁻¹ • M.neg (ZMod T)) (by simpa using M.height_smul (M.height_neg (ZMod T)) R.copies⁻¹)
  have root : √(log T) ≤ √D := sqrt_le_sqrt (by linarith)
  grw [Nat.card_zmod, norm, norm', norm_seed_le] at main
  repeat grw [root] at main
  grw [root] at line
  have θ1 : θ ≤ 1 / 200 := by nlinarith
  have sq := sq_sqrt D0.le
  have : 40 * θ * D ≤ _ := le_of_mul_le_mul_left (le_trans ?_ line) (by linarith)
  · linear_combination this + main + √D * l₃ + 9 * θ * sq + 30 * θ * D0.le
  linear_combination 40 * D * hθ + T₁ + (θ ^ 2 + 8 * θ) * sq + (θ + 1 / 200 + 8) * D * θ1 + (1 / 100 - 1 / 40000) * D0.le

end FontaineMazurTheory.DeRham.Integral
