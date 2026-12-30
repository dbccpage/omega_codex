import Gln.GaussianModel.TensorProducts.CutsAndConvexity.ConvexSums
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.LineBeforeLattice

noncomputable section
namespace GaussianTensorProducts.Ages
open Grand Grand.𝔸 Grand.Limit Real Polynomial

theorem exists_nodes (m : ℕ) : ∃ f : ℝ[X], (X - 1) ^ (m + 1) ∣ f ∧ f - 1 ∈ Submodule.span ℝ (.range fun j : ℕ => (X : ℝ[X]) ^ 2 ^ j) := by
  induction m with
  | zero => exact ⟨1 - X, ⟨-1, by ring⟩, by rw [sub_sub_cancel_left]; exact neg_mem (Submodule.subset_span ⟨0, by simp⟩)⟩
  | succ m ih =>
    obtain ⟨f, ⟨g, e⟩, mem⟩ := ih
    have z : (2 : ℝ) ^ (m + 1) - 1 ≠ 0 := (sub_pos.2 (one_lt_pow₀ one_lt_two m.succ_ne_zero)).ne'
    obtain ⟨q, h⟩ := dvd_iff_isRoot.2 (show IsRoot (C (2 ^ (m + 1)) * g - (X + 1) ^ (m + 1) * expand ℝ 2 g) 1 by norm_num)
    have two : expand ℝ 2 (f - 1) ∈ Submodule.span ℝ (.range fun j : ℕ => (X : ℝ[X]) ^ 2 ^ j) := by
      refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (expand ℝ 2).toLinearMap mem)
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; exact ⟨j + 1, by simp; ring⟩
    refine ⟨((2 : ℝ) ^ (m + 1) - 1)⁻¹ • ((2 : ℝ) ^ (m + 1) • f - expand ℝ 2 f), dvd_smul_of_dvd _ ⟨q, ?_⟩, ?_⟩
    · rw [C_1] at h
      rw [smul_eq_C_mul, e, map_mul, map_pow (expand ℝ 2), map_sub, map_one, expand_X, show (X : ℝ[X]) ^ 2 - 1 = (X - 1) * (X + 1) by ring, mul_pow,
        pow_succ _ (m + 1), mul_assoc _ (X - 1), ← h]
      generalize (X - 1 : ℝ[X]) = a; ring
    convert Submodule.smul_mem _ ((2 : ℝ) ^ (m + 1) - 1)⁻¹ (sub_mem (Submodule.smul_mem _ ((2 : ℝ) ^ (m + 1)) mem) two) using 1
    rw [map_sub, map_one]; match_scalars <;> field_simp; ring

variable {n : ℕ}

def shift (e : Euc (Fin n)) : Module.End ℝ (Test (Fin n) ℝ) := Test.translate (vec e 0)

theorem shift_add (a b : Euc (Fin n)) : shift (a + b) = shift a * shift b := by ext; simp [shift, sub_sub, ← vec_add]

theorem shift_pow (a : Euc (Fin n)) (k : ℕ) : shift a ^ k = shift (k • a) := by
  induction k with
  | zero => ext; simp [shift]
  | succ k ih => rw [pow_succ, ih, succ_nsmul, shift_add]

theorem level_aeval (f : ℝ[X]) (e) (φ : Test (Fin n) ℝ) : (aeval (shift e) f φ).level ∣ φ.level := by
  induction f using Polynomial.induction_on' with
  | add f g a b => rw [map_add]; exact Test.level_add_dvd a b
  | monomial j a => rw [aeval_monomial, shift_pow]; exact (Test.level_smul_dvd a _).trans (Test.level_translate_dvd dvd_rfl (zero_mem _))

variable (n) in
theorem seminorm_aeval (f : ℝ[X]) (k) : ∃ D ≥ 0, ∀ e (φ : Test (Fin n) ℝ), (aeval (shift e) f φ).seminorm k ≤ D * ((1 + ‖e‖) ^ k * φ.seminorm k) := by
  induction f using Polynomial.induction_on' with
  | add f g a b =>
    obtain ⟨_, x, a⟩ := a; obtain ⟨_, y, b⟩ := b
    exact ⟨_, add_nonneg x y, fun e φ => by grw [map_add, LinearMap.add_apply, Test.seminorm_add_le, a, b, add_mul]⟩
  | monomial j a =>
    refine ⟨‖a‖ * (j + 1) ^ k, by positivity, fun e φ => ?_⟩
    have := φ.seminorm_nonneg k
    grw [aeval_monomial, shift_pow, ← Algebra.smul_def, LinearMap.smul_apply, Test.seminorm_smul, shift, Test.seminorm_translate_le, real_vec, norm_nsmul_le,
      show 1 + j * ‖e‖ ≤ (j + 1) * (1 + ‖e‖) by linarith [norm_nonneg e, j.cast_nonneg (α := ℝ)], mul_pow]; linarith

variable (n) in
theorem seminorm_diff (f : ℝ[X]) (m k) : ∃ D ≥ 0, ∀ e (φ : Test (Fin n) ℝ), ‖e‖ ≤ 1 →
    (aeval (shift e) ((X - 1) ^ m * f) φ).seminorm k ≤ D * (‖e‖ ^ m * φ.seminorm (k + m)) := by
  induction m generalizing k with
  | zero =>
    obtain ⟨D, z, h⟩ := seminorm_aeval n f k
    exact ⟨D * (1 + 1) ^ k, by positivity, fun e φ l => by have := φ.seminorm_nonneg k; grw [pow_zero, one_mul, h, l]; simp [mul_assoc]⟩
  | succ m ih =>
    obtain ⟨D, z, h⟩ := ih (k + 1)
    refine ⟨(1 + 1) ^ (k + 1) * D, by positivity, fun e φ l => ?_⟩
    rw [pow_succ', mul_assoc, map_mul, map_sub, aeval_X, map_one]
    refine (Entry.seminorm_translate_sub_le (aeval (shift e) ((X - 1) ^ m * f) φ) k e).trans ?_
    have := φ.seminorm_nonneg (k + 1 + m)
    grw [h e φ l, show 1 + ‖e‖ ≤ 1 + 1 by linarith]; exact le_of_eq (by ring_nf)

variable (n) in
def narrow (w : ℝ) : Test (Fin n) ℝ := Entry.bump (Entry.round _ w) 1 0

@[simp] theorem level_narrow (w) : (narrow n w).level = 1 := by simp [narrow, Entry.bump_zero]

variable (n) in
theorem seminorm_narrow (k) : ∃ D ≥ 0, ∀ K ≥ (1 : ℝ), (narrow n (K⁻¹ / 2)).seminorm k ≤ D * K ^ k := by
  have := Schwartz.size_nonneg k (Entry.round (Euc (Fin n)) 1)
  refine ⟨6 ^ k * Schwartz.size k (Entry.round (Euc (Fin n)) 1), by positivity, fun K one => ?_⟩
  have pos : 0 < K⁻¹ / 2 := by positivity
  grw [narrow, Entry.bump_zero, Test.seminorm_cell_le, Entry.size_stretch_le pos (a := 0) (f := Entry.round _ 1) (by simp [Entry.round_apply pos.ne']),
    mul_right_comm, ← mul_pow]
  gcongr ?_ ^ _ * _; rw [norm_zero]; field_simp; nlinarith

variable {c : Chain n} {w x : ℝ} {u e : Euc (Fin n)}

theorem G_node (o : Off c 2) (pos : 0 < w) (k : Clean c w x) (a : 0 < ageOf c x u) (j : ℕ) (l : ‖e‖ ≤ w / 2) :
    c.G (shift (2 ^ j • u + e) (narrow n (w / 2))) = c.G (shift e (narrow n (w / 2))) - shift e (narrow n (w / 2)) 0 * (x - ageOf c x u) := by
  obtain ⟨T, clean⟩ := k _ (sub_lt_self x a)
  obtain ⟨int, gr⟩ := located_mem_of_ageOf a
  have lives := (Entry.isBump_round (half_pos pos)).lives 1 (vec e 0 + 0)
  rw [Entry.bump_add, add_zero, ← narrow, ← shift] at lives
  have supp {v} (z : shift e (narrow n (w / 2)) v ≠ 0) : ‖real v‖ ≤ w := by
    linarith [show ‖real v - e‖ ≤ w / 2 by simpa only [real_vec] using lives.near z, norm_le_insert' (real v) e]
  rw [← FormsAsCovers.Tube.G_translate (x := vec (2 ^ j • u) 0) (φ := shift e (narrow n (w / 2))) o.sharp T (Test.level_translate_dvd (by simp) (zero_mem _))
    (fun v m => not_imp_comm.1 fun z => clean v m (by simpa only [real_vec] using supp z)) (nsmul_mem gr (2 ^ j))
    ⟨by simp only [map_sub, map_nsmul, real_vec, real_located, sub_self], by simpa only [map_sub, map_nsmul, finite_vec, zero_sub] using neg_mem (nsmul_mem int _)⟩
    fun t lt y m => by_contra fun z => ?_, map_sub, sub_sub_cancel, shift_add]
  · simp only [shift, Module.End.mul_apply]
  have mem : real y ∈ points c t := ⟨y, m, rfl, by simpa using lives.mem z⟩
  rw [sub_eq_zero.1 (clean _ (sub_mem (FormsAsCovers.Tube.points_mono c lt.le mem) (nsmul_mem (mem_points_of_ageOf a) (2 ^ j)))
    (by simpa only [map_sub, real_vec] using supp z))] at mem
  linarith [le_ageOf (x := x) (ne_zero_of_ageOf a) ((o.pow j).mem_points T (mem_points_of_ageOf a) mem)]

variable (n) in
theorem G_nodes {f} (m : f ∈ Submodule.span ℝ (.range fun j : ℕ => (X : ℝ[X]) ^ 2 ^ j)) : ∀ᶠ D : ℝ in .atTop, ∀ (c : Chain n) w x u e,
    Off c 2 ∧ 0 < w ∧ Clean c w x ∧ 0 < ageOf c x u ∧ D * ‖e‖ ≤ w → c.G (aeval (shift (u + e)) f (narrow n (w / 2))) =
      c.G (aeval (shift e) f (narrow n (w / 2))) - aeval (shift e) f (narrow n (w / 2)) 0 * (x - ageOf c x u) := by
  induction m using Submodule.span_induction with
  | zero => simp
  | add f g _ _ a b =>
    filter_upwards [a, b] with D a b c w x u e h
    simp only [map_add, LinearMap.add_apply, Test.add_apply, a c w x u e h, b c w x u e h]; ring
  | smul t f _ a =>
    filter_upwards [a] with D a c w x u e h
    simp only [map_smul, LinearMap.smul_apply, Test.smul_apply, a c w x u e h, smul_eq_mul]; ring
  | mem f m =>
    obtain ⟨j, rfl⟩ := m
    filter_upwards [Filter.eventually_ge_atTop (2 * 2 ^ j)] with D le c w x u e ⟨o, pos, k, a, l⟩
    simp only [aeval_X_pow, shift_pow, smul_add]
    exact G_node o pos k a j (by grw [norm_nsmul_le, ← l, ← le]; push_cast; linarith)

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R K : ι → ℝ} {𝒯 : Theory R P} {c : ι → P → Chain n} {x H : ι → P → ℝ}

theorem IsCleanCutAtScale.exists_unit (h : IsCleanCutAtScale 𝒯 c K x H) {e : ι → Euc (Fin n)} (b : Bounded R fun i => ‖e i‖) :
    ∃ F : ι → P → ℝ, (∀ i, F i ∈ units P) ∧ BoundedSize R F ∧ ∃ δ : ι → ℝ, Negligible R δ ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ u, 0 < ageOf (c i p) (x i p) u →
      K i * big (R i) * ‖u - e i‖ ≤ 1 → |F i p - (x i p - ageOf (c i p) (x i p) u)| ≤ δ i * majorant p := by
  obtain ⟨k, M, hM, M0, bd⟩ := h.chains.exists_pos
  obtain ⟨A, hA, A0, age⟩ := h.age_le (b.add (.const 1))
  obtain ⟨B, hB, one⟩ := h.anchor.exists_le
  obtain ⟨B', hB', two⟩ := h.cvx.exists_le
  have := h.bounded
  have near {i u} (l : K i * big (R i) * ‖u - e i‖ ≤ 1) : ‖e i - u‖ ≤ (K i * big (R i))⁻¹ ∧ ‖e i - u‖ ≤ 1 := by
    have := one_le_mul_of_one_le_of_one_le (h.one_le i) (one_le_big (R i))
    rw [norm_sub_rev, ← one_div, le_div_iff₀' (by positivity)]; exact ⟨l, (le_mul_of_one_le_left (norm_nonneg _) this).trans l⟩
  have time {i p u} (m : p ∈ 𝒯.good i) (l : ‖e i - u‖ ≤ 1) : |x i p - ageOf (c i p) (x i p) u| ≤ |B i + B' i + A i| * majorant p := by
    have := majorant_pos p
    grw [← le_abs_self (_ + A i), abs_le]
    constructor <;> linarith [age i p m u (by linarith [norm_le_insert (e i) u]), ageOf_nonneg (c i p) (x i p) u, abs_le.1 (one i p m), abs_le.1 (two i p m)]
  obtain ⟨a, pow⟩ := Bounded.exists_le (R := R) (b := fun i => K i ^ k * (M i + |B i + B' i + A i|)) (by bounded)
  obtain ⟨δ, d, -, main⟩ := exists_negligible (R := R) (Q := fun i δ => ∃ F ∈ units P, SizeLE F (big (R i) * ((1 + ‖e i‖) ^ k * K i ^ k * M i)) ∧
    ∀ p ∈ 𝒯.good i, ∀ u, 0 < ageOf (c i p) (x i p) u → K i * big (R i) * ‖u - e i‖ ≤ 1 → |F p - (x i p - ageOf (c i p) (x i p) u)| ≤ δ * majorant p)
    (fun i _ _ l => .imp fun _ h => ⟨h.1, h.2.1, fun p m u a b => (h.2.2 p m u a b).trans (mul_le_mul_of_nonneg_right l (majorant_pos p).le)⟩) fun j => by
      obtain ⟨f, ⟨g, eq⟩, mem⟩ := exists_nodes (a + j)
      obtain ⟨D₁, z₁, h₁⟩ := seminorm_aeval n f k
      obtain ⟨D₂, z₂, h₂⟩ := seminorm_diff n ((X - 1) * g) (a + j) k
      obtain ⟨D₃, z₃, h₃⟩ := seminorm_narrow n k
      obtain ⟨D₄, z₄, h₄⟩ := seminorm_narrow n (k + (a + j))
      rw [← mul_assoc, ← pow_succ, ← eq] at h₂
      obtain ⟨D, large⟩ := Filter.eventually_atTop.1 ((G_nodes n mem).and (Filter.eventually_ge_atTop (D₁ * D₃)))
      have gauge (e w) : (aeval (shift e) f (narrow n w)).gauge k = (aeval (shift e) f (narrow n w)).seminorm k := by
        simp [Test.gauge, Nat.dvd_one.1 ((level_aeval f e (narrow n w)).trans (by simp))]
      refine ⟨max (D ^ (a + j)) (D₂ * D₄), fun i => ?_⟩
      have := h.pos i
      have := M0 i
      have := big_pos (R i)
      obtain l | l := le_total (big (R i)) D
      · refine ⟨0, zero_mem _, .zero (by positivity), fun p m u _ s => ?_⟩
        have := majorant_pos p
        grw [Pi.zero_apply, zero_sub, abs_neg, time m (near s).2, ← le_max_left, ← l, pow_add, mul_div_cancel_right₀ _ (by positivity), ← pow, ← h.one_le]
        gcongr; simp [(M0 i).le]
      refine ⟨_, h.chains.unit i (aeval (shift (e i)) f (narrow n ((K i)⁻¹ / 2))), fun p => ?_, fun p m u pos s => ?_⟩ <;> have := majorant_pos p
      · grw [norm_eq_abs, bd, gauge, h₁, h₃ _ (h.one_le i), ← (large _ l).2]; linarith
      have key := (large _ l).1 (c i p) _ _ u (e i - u) ⟨(off (h.sharp.pos i p m).choose_spec ⟨by simp, h.sharp.six i p m⟩).of_dvd (by decide), inv_pos.2 (h.pos i),
        h.clean m, pos, by grw [(near s).1]; exact le_of_eq (by field_simp)⟩
      have zero : narrow n ((K i)⁻¹ / 2) 0 = 1 := Entry.bump_self.trans (Entry.isBump_round (by positivity)).zero
      simp only [add_sub_cancel, map_sub, map_one, LinearMap.sub_apply, Module.End.one_apply, Test.sub_apply, zero] at key
      set ψ := aeval (shift (e i - u)) f (narrow n ((K i)⁻¹ / 2))
      have small : ψ.seminorm k ≤ D₂ * D₄ * K i ^ k / big (R i) ^ (a + j) := by
        have := (narrow n ((K i)⁻¹ / 2)).seminorm_nonneg (k + (a + j))
        grw [h₂ _ _ (near s).2, (near s).1, h₄ _ (h.one_le i), inv_pow, mul_pow, pow_add _ k]; exact le_of_eq (by field_simp)
      calc _ = |(c i p).G ψ - ψ 0 * (x i p - ageOf (c i p) (x i p) u)| := congrArg abs (by linarith only [key])
        _ ≤ D₂ * D₄ / big (R i) ^ (a + j) * (K i ^ k * (M i + |B i + B' i + A i|)) * majorant p := by
          grw [abs_sub, abs_mul, time m (near s).2, bd, gauge, ← norm_eq_abs (ψ 0), ψ.norm_le_seminorm k, ← mul_add, small]; exact le_of_eq (by ring)
        _ ≤ _ := by grw [pow, ← le_max_right, pow_add]; exact le_of_eq (by field_simp)
  choose F mem size le using main
  exact ⟨F, mem, ⟨_, by bounded, size⟩, δ, d, le⟩

end GaussianTensorProducts.Ages
