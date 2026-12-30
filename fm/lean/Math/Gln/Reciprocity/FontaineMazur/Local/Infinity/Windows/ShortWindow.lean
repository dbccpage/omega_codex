import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.PrimeHeight

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

namespace Sparse

variable {δ : Λ}

def filling (n N Q : ℕ) (x : Ball N × ZMod Q) : ℤ := 2 ^ n * value N x.1 + x.2.val

def filled (n w N Q : ℕ) (x : (Ball n × Ball w) × Ball N × ZMod Q) : ℤ := spaced n w Q x.1 + filling n N Q x.2

theorem carries_filled (n w N Q : ℕ) [NeZero Q] : Carries 16 (filled n w N Q) := by
  classical
  obtain ⟨s, cs, hs⟩ := carries_spaced n w Q
  obtain ⟨t, ct, ht⟩ := carries_value N
  refine ⟨(s ×ˢ t ×ˢ ({0, -(Q : ℤ)} : Finset ℤ)).image fun x => x.1 + 2 ^ n * x.2.1 + x.2.2, Finset.card_image_le.trans ?_, fun x y =>
    Finset.mem_image.2 ⟨(_, _, ((x.2.2 + y.2.2).val - (x.2.2.val + y.2.2.val) : ℤ)),
      Finset.mk_mem_product (hs x.1 y.1) (Finset.mk_mem_product (ht x.2.1 y.2.1) ?_), ?_⟩⟩
  · grw [Finset.card_product, Finset.card_product, cs, ct, Finset.card_le_two]
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    obtain h | h := lt_or_ge (x.2.2.val + y.2.2.val) Q
    · have := ZMod.val_add_of_lt h; omega
    · have := ZMod.val_add_val_of_le h; omega
  · simp only [filled, filling, Prod.fst_add, Prod.snd_add]; ring

theorem abs_filled_le {n w N Q : ℕ} [NeZero Q] (le : 2 ^ N ≤ Q) (x) : |(filled n w N Q x : ℝ)| ≤ exp (log Q + (n + w + 2 : ℕ) * log 2) := by
  have := NeZero.pos Q
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos, Real.exp_log (by positivity)]
  simp only [filled, filling, spaced, value]
  norm_cast
  grw [x.1.1.val_lt, x.1.2.val_lt, x.2.1.val_lt, x.2.2.val_lt, le]
  calc _ = 1 * 2 ^ n * 1 + Q * 1 * 2 ^ w + Q * 2 ^ n * 1 + Q * 1 * 1 := by ring
    _ ≤ Q * 2 ^ n * 2 ^ w + Q * 2 ^ n * 2 ^ w + Q * 2 ^ n * 2 ^ w + Q * 2 ^ n * 2 ^ w := by
      gcongr <;> first | exact Nat.one_le_two_pow | exact this
    _ = _ := by ring

theorem exists_pair_filling_le (pos : 0 < δ) (apart : ∀ t : ℝ, 0 < t → ∀ p, t • δ ⊓ P p = 0) :
    ∃ C ≥ 2, ∀ᶠ k : ℕ in atTop, ∀ {n w N Q : ℕ} [Fact Q.Prime], k ≤ n → k ≤ w → n + w + 2 ≤ 2 ^ k → N = 2 * (2 ^ k) ^ C →
      2 ^ N ≤ Q → Q ≤ 2 * 2 ^ N → ∀ a, (G.pairingAt ((N * exp a) • δ)).pair (G.points.info Prod.snd)
        (legs W a (k * log 2) (filled n w N Q)) ≤ 2 + 10 / size δ := by
  obtain ⟨c, c0, rate⟩ := exists_rate W
  obtain ⟨s₀, rate⟩ := eventually_atTop.1 rate
  obtain ⟨C, hC⟩ := exists_nat_ge (max 2 (2 / c))
  rw [max_le_iff, div_le_iff₀ c0] at hC
  have C2 : 2 ≤ C := mod_cast hC.1
  refine ⟨C, C2, (tendsto_natCast_atTop_atTop.eventually_ge_atTop s₀).mono fun k large n w N Q prime kn kw few eN lower upper a => ?_⟩
  have := size_pos pos
  have := prime.out.pos
  have log1 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  obtain ⟨q, eq⟩ : ∃ q : ℝ, 2 ^ k = q := ⟨_, rfl⟩
  have kq : k + 1 ≤ q := eq ▸ mod_cast Nat.lt_two_pow_self
  have k0 := k.cast_nonneg (α := ℝ)
  have q1 : 1 ≤ q := by linarith
  have lk : k * log 2 ≤ k := mul_le_of_le_one_right k0 log1
  replace eN : N = 2 * q ^ C := eq ▸ mod_cast eN
  have qC := pow_le_pow_right₀ q1 C2
  have qq : q ≤ q ^ 2 := le_self_pow₀ q1 two_ne_zero
  have N0 : (0 : ℝ) < N := by linarith
  obtain ⟨s, es⟩ : ∃ s, log Q + (n + w + 2 : ℕ) * log 2 = s := ⟨_, rfl⟩
  have Qs : log Q ≤ s := es ▸ le_add_of_nonneg_right (by positivity)
  have sQ : s - log Q ≤ q := by grw [← es, few, log1]; simp [eq]
  have qs : q ^ C ≤ s := by
    grw [← Qs, ← lower, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, ← Real.log_two_gt_d9]
    linarith
  have sN : s ≤ 3 * N := by
    have : log Q ≤ N + 1 := by grw [upper, ← pow_succ', Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, log1]; simp
    linarith
  have s0 : 0 < s := by linarith
  have small : s ^ (-c) ≤ (q ^ 2)⁻¹ := by
    rw [Real.rpow_neg s0.le]
    gcongr
    grw [← qs, ← Real.rpow_natCast_mul (by positivity), ← hC.2, Real.rpow_two]
  obtain ⟨w', ew⟩ := Nat.exists_eq_add_of_le kw
  obtain ⟨d, hd⟩ := exists_digits ew.symm
  let e : Ball k × (Ball n × Ball w') × Ball N × ZMod Q ≃ (Ball n × Ball w) × Ball N × ZMod Q :=
    ⟨fun x => ((x.2.1.1, d (x.1, x.2.1.2)), x.2.2), fun x => ((d.symm x.1.2).1, (x.1.1, (d.symm x.1.2).2), x.2), fun _ => by simp, fun _ => by simp⟩
  have wide : Wide X (k * log 2) (filled n w N Q) := (wide_spaced_low (by positivity) (by gcongr) w Q).add_right (filling n N Q)
  obtain ⟨y₁, near, height⟩ := rate s (by linarith) (f := fun x => filled n w N Q (e x)) (wide.congr e.symm (by simp))
    (fun _ => es ▸ abs_filled_le lower _) a
  replace near : _ ≤ q⁻¹ := near.trans (by grw [small, lk, add_comm, kq]; exact le_of_eq (by field_simp))
  have t0 : 0 < N * exp a := by positivity
  have key := pair_filling_le W (a := a) ((smul_nonneg t0.le pos.le).lt_of_ne' (smul_ne_zero t0.ne' pos.ne')) (apart _ t0 Q)
    (lower.trans' (Nat.pow_le_pow_right two_pos (show k ≤ N by rify; linarith)))
    (fun (x : Ball n × Ball w') v => value n x.1 + Q * 2 ^ k * value w' x.2 + 2 ^ n * value N v)
    (congrArg _ (funext fun x => by simp only [filled, filling, spaced, e, Equiv.coe_fn_mk, hd]; push_cast; ring)) near height
  rw [← Points.Pairing.pair_relabel _ e, relabel_legs W e (g := filled n w N Q) fun _ => rfl,
    G.points.relabel_info_eq e (Z := fun x => x.2.2) (W := Prod.snd) fun _ _ => .rfl, size_smul, Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos, eq] at key
  have root : √(k * log 2) ≤ q := Real.sqrt_le_iff.2 ⟨by positivity, by linarith⟩
  grw [root, small] at key
  rw [← sub_le_iff_le_add', le_div_iff₀ (size_pos pos), ← mul_le_mul_iff_right₀ t0]
  have h₁ : q⁻¹ * q = 1 := inv_mul_cancel₀ (by positivity)
  have h₂ : q * (q ^ 2)⁻¹ ≤ 1 := div_le_one_of_le₀ qq (by positivity)
  linear_combination key + 2 * exp a * ((N : ℝ) * size δ + log Q) * h₁ + exp a * (s * h₂ + q * sQ + 3 * Qs + 3 * sN + qC + (N0.le - eN) / 2)

theorem subgroupPointNoise_inl (A B : Type) [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B] :
    G.points.subgroupPointNoise (AddMonoidHom.inl A B).range = negFirstVariableNoise G A B := by
  rw [show (AddMonoidHom.inl A B).range = .prod ⊤ ⊥ by ext ⟨_, _⟩; simp [AddSubgroup.mem_prod, eq_comm], G.points.subgroupPointNoise_prod,
    G.points.subgroupPointNoise_top, G.points.subgroupPointNoise_bot, negFirstVariableNoise]

theorem bounded_mul (m : ℕ) : levels.Bounded fun k => (m * k : ℕ) := Scale.bounded_of_le m fun _ => (Nat.cast_mul ..).le

theorem small_of_eventually {f g : ℕ → ℝ} (h : levels.Small g) (le : ∀ᶠ k in atTop, f k ≤ g k) : levels.Small f :=
  fun ε pos => (le.and (h ε pos)).mono fun _ h => h.1.trans h.2

theorem exists_spacing (pos : 0 < δ) (apart : ∀ t : ℝ, 0 < t → ∀ p, t • δ ⊓ P p = 0) (blind : IsBlindLowDigitIndependent W δ) :
    ∃ (C : ℝ) (R : ℕ → ℕ), (∀ k, R k ≠ 0) ∧ (∀ᶠ k : ℕ in atTop, log (log (R k)) ≤ C * k) ∧ ∀ m > 0, ∀ᶠ a : ℕ → ℝ in atTop,
      levels.Small fun k => -(G.pairingAt (exp (a k + k * log 2) • δ)).pair (negFirstVariableNoise G _ _)
        (legs W (a k) (k * log 2) (spaced (m * k) (17 * (m * k)) (R k))) := by
  obtain ⟨C, C2, sees⟩ := exists_pair_filling_le W pos apart
  obtain ⟨N, eN⟩ : ∃ N : ℕ → ℕ, ∀ k, N k = 2 * (2 ^ k) ^ C := ⟨_, fun _ => rfl⟩
  choose Q prime lower upper using fun k => Nat.exists_prime_lt_and_le_two_mul (2 ^ N k) (by positivity)
  have fact (k) := Fact.mk (prime k)
  have log1 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have large (k) : 2 ^ k ≤ N k := by linarith [eN k, Nat.le_self_pow (show C ≠ 0 by omega) (2 ^ k)]
  have N1 (k) : (1 : ℝ) ≤ N k := mod_cast Nat.one_le_two_pow.trans (large k)
  have N0 (k) := one_pos.trans_le (N1 k)
  have logN (k) : log (N k) ≤ 1 + C * k := by
    grw [eN, ← pow_mul, ← pow_succ', Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, log1]
    exact le_of_eq (by push_cast; ring)
  refine ⟨C + 2, Q, fun k => (prime k).ne_zero, (eventually_ge_atTop 1).mono fun k k1 => ?_, fun m m0 => ?_⟩
  · have := (prime k).pos
    have le : log (Q k) ≤ 2 * N k := by
      grw [upper, ← pow_succ', Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, log1, Nat.cast_succ]
      linarith [N1 k]
    linarith [Real.log_le_log (prime k).log_pos le, Real.log_mul two_ne_zero (N0 k).ne', logN k, (Nat.one_le_cast (α := ℝ)).2 k1]
  have km (k) : k ≤ m * k := Nat.le_mul_of_pos_left k m0
  have few : ∀ᶠ k in atTop, m * k + 17 * (m * k) + 2 ≤ 2 ^ k := by
    filter_upwards [((isLittleO_coe_const_pow_of_one_lt (R := ℝ) one_lt_two).const_mul_left (18 * m + 2)).eventuallyLE,
      eventually_ge_atTop 1] with k le k1
    replace le : (18 * m + 2) * k ≤ 2 ^ k := by exact_mod_cast (Real.le_norm_self _).trans (le.trans_eq (Real.norm_of_nonneg (by positivity)))
    linarith
  filter_upwards [blind (n := (m * ·)) (N := N) (l := (· * log 2)) ⟨bounded_mul m, ⟨C, levels.small_one.mono fun k => sub_le_iff_le_add.2 (logN k)⟩,
    few.mono fun k _ => by have := large k; have := km k; omega⟩ (Scale.bounded_of_le (log 2) fun _ => (mul_comm ..).le)
    (few.mono fun k _ => ⟨by positivity, by grw [log1]; norm_cast; have := large k; have := km k; omega⟩)] with a blind
  specialize blind (fun k => a k + log (N k)) (Scale.small_of_nonpos (by simp))
  simp only [Real.exp_add, Real.exp_log (N0 _), mul_comm (exp _)] at blind
  have wide (k w R : ℕ) : Wide X (k * log 2) (spaced (m * k) w R) := wide_spaced_low (by positivity) (by gcongr; exact km k) w R
  have wide' (k : ℕ) : Wide X (k * log 2) (filled (m * k) (17 * (m * k)) (N k) (Q k)) := (wide ..).add_right (filling _ _ _)
  have moderate := moderate_of_bounded (bounded_mul m)
  have grows := pair_le_of_arrow (S := levels) (fun k => G.pairingAt ((N k * exp (a k)) • δ)) (fun k => .inl (Ball (m * k)) (Ball (N k)))
    (fun k => .prodMap (.inl _ (Ball (17 * (m * k)))) (.inl _ (ZMod (Q k)))) (fun _ _ _ h => congrArg (·.1.1) h)
    (isSharp_ideal W (fun k => wide k (N k) (2 ^ (m * k))) (fun _ => carries_spaced ..) a).isCrudeSubgroup
    (isSharp_ideal W wide' (fun _ => carries_filled ..) a).isCrudeSubgroup
    (arrow_ideal W (fun _ => wide ..) wide' (fun _ => carries_filled ..) (fun _ => le_rfl) (fun _ => le_rfl)
      fun k => ⟨1, one_ne_zero, fun x => by simp [filled, filling, spaced, value]⟩)
  refine small_of_eventually ((blind.add grows).add (moderate.bounded.small_sqrt.const_mul (2 * √(2 + 10 / size δ)))) ?_
  filter_upwards [sees, few] with k sees few
  have h₁ := pair_le_drop W _ (wide k (17 * (m * k)) (Q k)) (filling (m * k) (N k) (Q k))
    (sees (km k) (by have := km k; omega) few (eN k) (lower k).le (upper k) (a k)) (negFirstVariableNoise G _ _)
  have h₂ := pairingAt_anti pos.le (Real.exp_pos (a k + k * log 2)) (t := N k * exp (a k))
    (by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log two_pos, mul_comm]; gcongr; exact_mod_cast large k) (negFirstVariableNoise G _ _)
    (legs W (a k) (k * log 2) (spaced (m * k) (17 * (m * k)) (Q k)))
  have range {A B C D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] :
      (((AddMonoidHom.inl A C).prodMap (.inl B D)).comp (.inl A B)).range = (AddMonoidHom.inl A C).range.prod ⊥ := by
    ext ⟨⟨_, _⟩, _, _⟩; simp [AddSubgroup.mem_prod, eq_comm, Prod.ext_iff]
  have mass (B : Type) [Finite B] [Nonempty B] : G.points.mass (negFirstVariableNoise G (Ball (m * k)) B) = -log (Nat.card (Ball (m * k))) := by
    rw [negFirstVariableNoise, G.points.mass_sum, G.points.mass_neg, G.points.mass_zero, add_zero]
  rw [show ‖negFirstVariableNoise G (Ball (m * k)) (Ball (17 * (m * k)))‖ = √(log (Nat.card (Ball (m * k)))) by
    rw [negFirstVariableNoise, G.points.norm_sum_zero, ← G.points.norm_neg_sq, Real.sqrt_sq (EuclideanCone.norm_nonneg _)]] at h₁
  rw [range, G.points.subgroupPointNoise_prod, subgroupPointNoise_inl, subgroupPointNoise_inl, G.points.subgroupPointNoise_bot, ideal, ideal, Points.Pairing.pair_coneAdd_neg,
    Points.Pairing.pair_coneAdd_neg, G.points.mass_sum, mass, mass, G.points.mass_zero]
  unfold filled
  linarith

end Sparse

end FontaineMazurTheory.Local.Infinity.Legs
