import Gln.GaussianModel.Foundations.Laurent.Series.ValuationRank

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology
variable {F : Type} [OpField F] {γ : Type*} [MulAction Sym γ] {z : γ} {X Y E E' : Ser F} {a : ℝ}

theorem coeff_idem (i : E * E = E) (h : E ∈ Val 0) : coeff 0 E * coeff 0 E = coeff 0 E := by rw [← coeff_zero_mul h h, i]
theorem rank_coeff_idem (i : E * E = E) (h : E ∈ Val 0) : ‖coeff 0 E‖ = ‖E‖ := by rw [← rk_one h, rk_idem i one_pos]

theorem exists_conj (i : E * E = E) (h : E ∈ Val 0) :
    ∃ U V, U - 1 ∈ Val 1 ∧ U ∈ Val 0 ∧ V ∈ Val 0 ∧ U * V = 1 ∧ V * U = 1 ∧ U * C (coeff 0 E) * V = E := by
  simpa using (filtered F).exists_conj (f := C (coeff 0 E)) i (by rw [← map_mul, coeff_idem i h]) (by simpa) (by simpa using Val.sub_C h)

theorem rank_coeff_sub (i : E * E = E) (j : E' * E' = E') (h : E ∈ Val 0) (k : E' ∈ Val 0) (c : Commute E E') :
    ‖coeff 0 E - coeff 0 E'‖ = ‖E - E'‖ := by
  have m := sub_mem h k
  have e : (E - E') * (E - E') * (E - E') = E - E' := by
    linear_combination (norm := noncomm_ring) i * (E + 1) - j * (E' + 1) - 2 * i * E' - E' * i + E * j + 2 * j * E + (E + E' - 1) * c.eq
  rw [← map_sub, ← rk_one m]
  refine (rk_le_rank ..).antisymm ?_
  rw [← rank_mul_quasi e, ← rk_idem (by rw [← mul_assoc, e]) one_pos]; exact rk_mul_val m

structure Smith (a : ℝ) (X Y : Ser F) : Prop where
  outer : Y * X * Y = Y
  image : X * Y ∈ Val 0
  coimage : Y * X ∈ Val 0
  inverse : Y ∈ Val (1 - ⌈a⌉)
  rest : X - X * Y * X ∈ Val a

theorem smith_iff : Smith a X Y ↔ (filtered F).Smith ⌈a⌉ X Y := by constructor <;> rintro ⟨⟩ <;> constructor <;> simp_all

namespace Smith

theorem idem (s : Smith a X Y) : X * Y * (X * Y) = X * Y := by rw [mul_assoc, ← mul_assoc Y, s.outer]
theorem idem' (s : Smith a X Y) : Y * X * (Y * X) = Y * X := by rw [← mul_assoc, s.outer]
theorem inverse' (s : Smith a X Y) : Y ∈ Val (-a) := Val.mono s.inverse (by linarith [Int.ceil_lt_add_one a])

theorem rank_image (s : Smith a X Y) : ‖X * Y‖ = rk a X :=
  le_antisymm (by rw [← rk_idem s.idem one_pos, ← rk_ceil a]; exact rk_mul_val s.inverse) ((rk_le_of_sub s.rest).trans (rank_mul_le_left ..))

theorem rank_inverse (s : Smith a X Y) : ‖Y‖ = rk a X := by rw [← s.rank_image, rank_quasi_mul s.outer]
theorem rank_coimage (s : Smith a X Y) : ‖Y * X‖ = rk a X := by rw [← s.rank_inverse, rank_mul_quasi s.outer]
theorem rank_part (s : Smith a X Y) : ‖X * Y * X‖ = rk a X := ((rank_mul_le_left ..).trans_eq s.rank_image).antisymm (rk_le_of_sub s.rest)
theorem rank_rest (s : Smith a X Y) : ‖X - X * Y * X‖ = ‖X‖ - rk a X := by rw [← s.rank_image, ← rank_one_sub_mul s.idem rfl, sub_mul, one_mul]

theorem copy (s : Smith a X Y) (g : Sym) : Smith a (g • X) (g • Y) := by
  obtain ⟨⟩ := s; constructor <;> simp only [← smul_mul', ← smul_sub, copy_mem_val_iff, *]

end Smith

theorem exists_smith_of_series (a) (h : X ∈ series F) : ∃ Y, Smith a X Y := by
  obtain ⟨P, rfl⟩ := h
  obtain ⟨Q, ⟨⟩⟩ := Formal.exists_smith ⌈a⌉ P
  refine ⟨of Q, ?_⟩
  constructor <;> simp_all only [← map_mul, ← map_sub, of_mem_val, Int.ceil_zero, Int.ceil_sub_intCast, Int.ceil_one]

theorem exists_image (X : Ser F) : ∃ Y, X * Y * X = X ∧ X * Y ∈ Val 0 := by
  obtain ⟨Y, r⟩ := OpField.regular X
  have near {ε} (p : 0 < ε) : ∃ E : Ser F, (E ∈ Val 0 ∧ E * E = E) ∧ ‖(1 - E) * X‖ + ‖(1 - X * Y) * E‖ < ε := by
    obtain ⟨W, m, d⟩ := exists_series X (ε := ε / 3) (by positivity)
    obtain ⟨a, l⟩ := ((tendsto_rk_atTop W).eventually_const_lt (sub_lt_self _ (show 0 < ε / 3 by positivity))).exists
    obtain ⟨Z, s⟩ := exists_smith_of_series a m
    refine ⟨W * Z, ⟨s.image, s.idem⟩, ?_⟩
    rw [show (1 - W * Z) * X = W - W * Z * W + (1 - W * Z) * (X - W) * 1 by noncomm_ring,
      show (1 - X * Y) * (W * Z) = (X * Y - 1) * (X - W) * Z by linear_combination (norm := noncomm_ring) -r * Z]
    grw [norm_add_le, rank_mul_le_mid, rank_mul_le_mid, s.rank_rest]; linarith
  have k (E E' : Ser F) : ‖(1 - E) * E'‖ ≤ ‖(1 - E) * X‖ + ‖(1 - X * Y) * E'‖ := by
    convert norm_add_le_of_le (rank_mul_le_left ((1 - E) * X) (Y * E')) (rank_mul_le_right (1 - E) ((1 - X * Y) * E')) using 2; noncomm_ring
  obtain ⟨E, ⟨m, -⟩, l⟩ := exists_of_improvements (f := fun E => ‖(1 - E) * X‖ + ‖(1 - X * Y) * E‖) (S := {E | E ∈ Val 0 ∧ E * E = E}) 2
    ((isClosed_val 0).inter (isClosed_eq (by fun_prop) continuous_id)) (by fun_prop) ((near one_pos).imp fun _ h => h.1) fun E ⟨m, _⟩ ε p l => by
      obtain ⟨E', ⟨m', j⟩, l'⟩ := near (half_pos p)
      have e : E' * (1 + E * (1 - E')) * E' = E' := by linear_combination (norm := noncomm_ring) j - E' * E * j
      refine ⟨E' * (1 + E * (1 - E')), ⟨by val, by rw [← mul_assoc, e]⟩, lt_of_le_of_lt (add_le_add ?_ ?_) l', ?_⟩
      · convert rank_mul_le_right (1 - E' * E) ((1 - E') * X) using 2; noncomm_ring
      · rw [← mul_assoc]; exact rank_mul_le_left ..
      · rw [dist_eq_norm, show E - E' * (1 + E * (1 - E')) = (1 - E') * E - E' * ((1 - E) * E') by linear_combination (norm := noncomm_ring) j]
        grw [norm_sub_le, rank_mul_le_right E', k E' E, k E E']; linarith
  have p : (1 - E) * X = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg ((1 - X * Y) * E)])
  have q : (1 - X * Y) * E = 0 := norm_le_zero_iff.1 (by linarith [norm_nonneg ((1 - E) * X)])
  rw [sub_mul, one_mul, sub_eq_zero] at p q
  exact ⟨Y * E, by rw [← mul_assoc, ← q, ← p], by rwa [← mul_assoc, ← q]⟩

theorem exists_quasi_inverse (X : Ser F) : ∃ Y, X * Y * X = X ∧ Y * X * Y = Y ∧ X * Y ∈ Val 0 ∧ Y * X ∈ Val 0 := by
  obtain ⟨Y, r, m⟩ := exists_image X
  obtain ⟨Z, s, n⟩ := exists_image (1 - Y * X)
  have p : X * ((1 - (1 - Y * X) * Z) * Y) = X * Y := by linear_combination (norm := noncomm_ring) r * Z * Y
  have q : (1 - (1 - Y * X) * Z) * Y * X = 1 - (1 - Y * X) * Z := by linear_combination (norm := noncomm_ring) s
  replace n := sub_mem Val.one n
  rw [← q] at n; rw [← p] at m r
  generalize (1 - (1 - Y * X) * Z) * Y = W at m n r
  exact ⟨W * X * W, by simp [← mul_assoc, r], by linear_combination (norm := noncomm_ring) W * r * (W * X * W + W), by simpa [← mul_assoc, r],
    by rwa [mul_assoc W, mul_assoc W, r]⟩

theorem exists_quasi_inverse_apart (h : X ⫫ z) : ∃ Y, Y ⫫ z ∧ X * Y * X = X ∧ Y * X * Y = Y ∧ X * Y ∈ Val 0 ∧ Y * X ∈ Val 0 := by
  obtain ⟨Y, k⟩ := exists_quasi_inverse X
  obtain ⟨g, e, a⟩ := h.exists_copy Y
  exact ⟨g • Y, a, by rw [← e]; simpa only [← smul_mul', smul_left_cancel_iff, copy_mem_val_iff]⟩

theorem exists_rk_eq (a) (X : Ser F) : ∃ Y ∈ Val a, ‖X - Y‖ = rk a X := by
  obtain ⟨Y, m, l⟩ := exists_of_improvements (f := fun Y => ‖X - Y‖ - rk a X) 2 (isClosed_val a) (by fun_prop) ⟨0, zero_mem _⟩ fun Y m ε p l => by
    obtain ⟨W, h, d⟩ := exists_series (X - Y) (ε := ε / 4) (by positivity)
    obtain ⟨Z, s⟩ := exists_smith_of_series a h
    have e : rk a X = rk a (X - Y) := rk_congr (by simpa using m)
    have := abs_le.1 (abs_rk_sub_le a (X - Y) W)
    refine ⟨Y + (W - W * Z * W), add_mem m s.rest, ?_, ?_⟩
    · rw [← sub_sub, ← sub_add]; grw [norm_add_le, s.rank_part]; linarith
    · rw [dist_self_add_right, s.rank_rest]; linarith [norm_le_insert (X - Y) W]
  exact ⟨Y, m, (sub_nonpos.1 l).antisymm (rk_le m)⟩

theorem exists_smith (a) (X : Ser F) : ∃ Y, Smith a X Y := by
  obtain ⟨X', h, e⟩ := exists_rk_eq a X
  obtain ⟨D, rfl⟩ : ∃ D, X = D + X' := ⟨X - X', by simp⟩
  rw [add_sub_cancel_right, rk_congr (Y := D) (by simpa)] at e
  obtain ⟨Z, r, o, m, n⟩ := exists_quasi_inverse D
  suffices s : Smith a D Z by simpa only [smith_iff] using (smith_iff.1 s).perturb (d := X') (by simpa)
  refine ⟨o, m, n, Val.of_approx fun ε p => ?_, by simp [r]⟩
  obtain ⟨W, h, d⟩ := exists_series D (ε := ε / 5) (by positivity)
  obtain ⟨Y, s⟩ := exists_smith_of_series a h
  refine ⟨_, Val.mul_right (Val.mul_left n s.inverse) m, ?_⟩
  rw [show Z - Z * D * Y * (D * Z) = Z * (W - W * Y * W) * Z + Z * (D - W) * (Z - Y * D * Z) - Z * W * Y * (D - W) * Z by
    linear_combination (norm := noncomm_ring) -o]
  grw [norm_sub_le, norm_add_le, rank_mul_le_mid, rank_mul_le_mid, rank_mul_le_mid, s.rank_rest]
  linarith [rk_le_add_rank a D W, norm_le_insert D W]

theorem exists_smith_apart (a) (h : X ⫫ z) : ∃ Y, Y ⫫ z ∧ Smith a X Y :=
  let ⟨Y, s⟩ := exists_smith a X; let ⟨g, e, k⟩ := h.exists_copy Y; ⟨g • Y, k, e ▸ s.copy g⟩

theorem exists_compress_idem {n : ℕ} (i : E * E = E) (m : E ∈ Val 0) (h : E ⫫ z) (l : 1 ≤ n * ‖E‖) :
    ∃ A B : Fin n → Ser F, ∑ i, A i * E * B i = 1 ∧ A ⫫ z ∧ B ⫫ z ∧ (∀ i, A i ∈ Val 0) ∧ ∀ i, B i ∈ Val 0 := by
  obtain ⟨U, V, -, u, v, -, o, e⟩ := exists_conj i m
  obtain ⟨a, b, s⟩ := exists_compression (rank_coeff_idem i m ▸ l)
  generalize coeff 0 E = x at e s
  have k : ∑ i, C (a i) * V * E * (U * C (b i)) = 1 := by simpa [← e, mul_assoc, ← mul_assoc V, o] using congrArg C s
  obtain ⟨g, f, p⟩ := h.exists_copy (fun i => C (a i) * V, fun i => U * C (b i))
  exact ⟨_, _, by simpa [f, Finset.smul_sum] using congrArg (g • ·) k, (prod_apart.1 p).1, (prod_apart.1 p).2,
    fun _ => Val.copy (Val.mul_left Val.C v), fun _ => Val.copy (Val.mul_left u Val.C)⟩

theorem exists_compress_rk {n : ℕ} (h : X ⫫ z) (l : 1 ≤ n * rk a X) : ∃ A B : Fin n → Ser F, ∑ i, A i * X * B i = 1 ∧ (∀ i, A i ⫫ z) ∧ (∀ i, B i ⫫ z) ∧
    (∀ i, A i ∈ Val 0) ∧ (∀ i, X * B i ∈ Val 0) ∧ ∀ i, B i ∈ Val (1 - ⌈a⌉) := by
  obtain ⟨Y, k, s⟩ := exists_smith_apart a h
  obtain ⟨A, B, e, p, q, u, v⟩ := exists_compress_idem s.idem s.image (h.mul k) (s.rank_image ▸ l)
  exact ⟨A, (Y * B ·), by simpa only [mul_assoc] using e, p.apply, fun i => k.mul (q.apply i), u,
    fun i => mul_assoc X Y _ ▸ Val.mul_left s.image (v i), fun i => Val.mul_right s.inverse (v i)⟩

theorem exists_compress_rk' {n : ℕ} (h : X ⫫ z) (l : 1 ≤ n * rk a X) : ∃ A B : Fin n → Ser F, ∑ i, A i * X * B i = 1 ∧ (∀ i, A i ⫫ z) ∧ (∀ i, B i ⫫ z) ∧
    (∀ i, A i * X ∈ Val 0) ∧ (∀ i, B i ∈ Val 0) ∧ ∀ i, A i ∈ Val (1 - ⌈a⌉) := by
  obtain ⟨Y, k, s⟩ := exists_smith_apart a h
  obtain ⟨A, B, e, p, q, u, v⟩ := exists_compress_idem s.idem' s.coimage (k.mul h) (s.rank_coimage ▸ l)
  exact ⟨(A · * Y), B, by simpa only [mul_assoc] using e, fun i => (p.apply i).mul k, q.apply,
    fun i => (mul_assoc _ Y X).symm ▸ Val.mul_left (u i) s.coimage, v, fun i => Val.mul_left (u i) s.inverse⟩

theorem exists_compress {n : ℕ} (h : X ⫫ z) (l : 1 < n * ‖X‖) : ∃ A B : Fin n → Ser F, ∑ i, A i * X * B i = 1 ∧ (∀ i, A i ⫫ z) ∧ (∀ i, B i ⫫ z) ∧
    (∀ i, A i ∈ Val 0) ∧ (∀ i, X * B i ∈ Val 0) ∧ ∀ i, B i ∈ series F :=
  let ⟨_, l⟩ := (((tendsto_rk_atTop X).const_mul _).eventually_const_le l).exists
  let ⟨A, B, e, p, q, u, v, w⟩ := exists_compress_rk h l; ⟨A, B, e, p, q, u, v, fun i => Val.series (w i)⟩

theorem exists_compress' {n : ℕ} (h : X ⫫ z) (l : 1 < n * ‖X‖) : ∃ A B : Fin n → Ser F, ∑ i, A i * X * B i = 1 ∧ (∀ i, A i ⫫ z) ∧ (∀ i, B i ⫫ z) ∧
    (∀ i, A i * X ∈ Val 0) ∧ (∀ i, B i ∈ Val 0) ∧ ∀ i, A i ∈ series F :=
  let ⟨_, l⟩ := (((tendsto_rk_atTop X).const_mul _).eventually_const_le l).exists
  let ⟨A, B, e, p, q, u, v, w⟩ := exists_compress_rk' h l; ⟨A, B, e, p, q, u, v, fun i => Val.series (w i)⟩

theorem exists_mul_rk (h : X ∉ Val a) : ∃ n : ℕ, 1 ≤ n * rk a X := by simpa using Archimedean.arch 1 (rk_pos.2 h)

theorem exists_compress_integral (h : X ⫫ z) (k : X ∉ Val 1) : ∃ (n : ℕ) (A B : Fin n → Ser F), ∑ i, A i * X * B i = 1 ∧ (∀ i, A i ⫫ z) ∧ (∀ i, B i ⫫ z) ∧
    (∀ i, A i ∈ Val 0) ∧ (∀ i, X * B i ∈ Val 0) ∧ ∀ i, B i ∈ Val 0 :=
  (exists_mul_rk k).imp fun _ l => by simpa using exists_compress_rk h l

theorem rk_mul_rk_le (h : X ⫫ Y) (a b : ℝ) : rk a X * rk b Y ≤ rk (a + b) (X * Y) := by
  obtain ⟨A, p, s⟩ := exists_smith_apart a h
  obtain ⟨B, q, u⟩ := exists_smith_apart b (h.prod p).symm
  obtain ⟨q, r⟩ := apart_prod.1 q
  have k : X * A ⫫ Y * B := by apart
  rw [← s.rank_image, ← u.rank_image, ← k.rank_mul, ← rk_idem (IsIdempotentElem.mul_of_commute k.commute s.idem u.idem) (a := 1 - ⌈a⌉ + a)
    (by linarith [Int.ceil_lt_add_one a]), p.commute.mul_mul_mul_comm]
  exact rk_mul_val (Val.mul s.inverse u.inverse')

theorem mul_notMem_val {b} (h : X ⫫ Y) (p : X ∉ Val a) (q : Y ∉ Val b) : X * Y ∉ Val (a + b) :=
  rk_pos.1 ((mul_pos (rk_pos.2 p) (rk_pos.2 q)).trans_le (rk_mul_rk_le h a b))

theorem mul_notMem_val_of_le {n : ℤ} {b} (h : X ⫫ Y) (p : X ∉ Val (n + 1)) (q : Y ∉ Val b) : X * Y ∉ Val (n + b) := by
  have l := Int.ceil_lt_add_one b
  convert mul_notMem_val (a := n + (b + 1 - ⌈b⌉) / 2) (b := b - (b + 1 - ⌈b⌉) / 2) h (fun m => p (Val.succ_of_lt m (by linarith)))
    (fun m => q (by simpa using Val.succ_of_lt (n := ⌈b⌉ - 1) m (by push_cast; linarith))) using 3
  ring

end GaussianFoundations.Laurent.Ser
