import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Poles.BoxDenominators
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Poles.KroneckerSubstitution
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Ranks.Existence
import Gln.Reciprocity.FontaineMazur.DeRham.Algebraic.Roots.Main

noncomputable section

open Real Finset Filter FontaineMazurTheory.Traces FontaineMazurTheory.Traces.Size FontaineMazurTheory.DeRham.Algebraic.Register FontaineMazurTheory.DeRham.Algebraic.Poles
open scoped Polynomial Pointwise

namespace FontaineMazurTheory.DeRham.Algebraic

namespace Register

variable {R : Rep} {d ω C H : ℕ} {s : Stage R d ω} (r : Register s C H s.L)

def bits : ℕ := r.W / 8 * (r.W + 1) ^ d

theorem le_bits : H ≤ r.bits := (Nat.le_mul_of_pos_right _ (by positivity)).trans' (by have := r.sizes; omega)

theorem bits_lt : 8 * r.bits < (r.W + 1) ^ (d + 1) := by rw [bits, pow_succ', ← mul_assoc]; gcongr; omega

theorem pow_le_bits : (r.W + 1) ^ (d + 1) ≤ 16 * r.bits := by
  have := r.sizes
  rw [bits, pow_succ', ← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

theorem bits_le : r.bits ≤ r.n := by
  have := r.sizes
  calc _ ≤ (r.W + 1) ^ (d + 1) := by have := r.bits_lt; omega
    _ ≤ (s.S * r.W) ^ (d + 1) := Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ s.two_le_S).trans' (by omega)) _
    _ ≤ _ := r.le_n.trans' (by rw [mul_pow]; exact Nat.mul_le_mul_right _ ((s.pow_mono (by omega)).trans s.pow_le))

theorem exists_areRanks (R : Rep) (d k : ℕ) : ∃ C, ∀ {ω H D h x} {s : Stage R d ω} (r : Register s (C + k) H s.L)
    {b : ℕ → ℤ_[R.ℓ]} {F : ℕ → Ideal ℤ[X]}, 48 * (d + 3) ^ (d + 1) ≤ s.S → s.S ≤ x → x ≤ H → C * s.S ^ 3 * x ≤ D →
    2 * D + 2 * s.S + h ≤ H → (∀ p ∈ window 1 (2 ^ x), s.IsFraction (b p) h ∧ (R.ℓ : ℤ_[R.ℓ]) ^ s.L ^ 2 ∣ R.trace p 1 - b p ∧
      ∀ f, s.θ f * b p ∈ s.order.val.range → kronecker d r.W f ∈ F p) →
    ∃ Big, AreRanks Big (window 1 (2 ^ x)) F D r.bits (r.n ^ k) (2 ^ x / r.n ^ k) (C * s.S ^ 3) := by
  obtain ⟨C, ranks⟩ := exists_ranks R k
  refine ⟨C, fun {ω H D h x s} r b F large ge le hD hH traces => ?_⟩
  have := r.sizes; have := r.le_bits; have := r.bits_lt; have := s.L_pos
  have : 0 < r.bits := by omega
  set W' := r.W + (d + 2) * r.W with hW'
  have room : W' + r.W ≤ H * r.W := (Nat.mul_le_mul_right _ (show d + 4 ≤ H by omega)).trans' (le_of_eq (by ring))
  have stable {D w} (hD : D + 2 * s.S ≤ H) (ge : r.W ≤ w) (le : w ≤ W') :=
    r.isStable (C' := C) (J := s.S ^ 3 * (s.L * r.bits)) (by omega) s.inverse hD ge (by omega) (by
      grw [unit, show log 2 ≤ 1 by linarith [log_two_lt_d9]]
      norm_cast
      grw [show w + 1 ≤ (d + 3) * (r.W + 1) by linarith [d.zero_le], mul_pow, r.pow_le_bits]
      linear_combination s.S ^ 2 * s.L * r.bits * large)
  have doubling {D w} (hD : D ≤ H) (hw : w ≤ H * r.W) :
      Doubling (r.n / r.Λ ^ C) (Set.univ.pi fun _ : Fin s.L => box d D w) := by
    refine doubling_mono (doubling_pi fun _ => doubling_box) (((r.slack_le hD hw).trans (r.error_le (by omega))).trans' ?_)
    rw [Fintype.card_fin]; gcongr
    exact le_add_of_le_of_nonneg (Nat.cast_le.2 (Nat.le_mul_of_pos_left _ Fintype.card_pos)) (by positivity)
  have line {D w f} (h : f ∈ box d D w) : s.θ f ∈ part s.toFreeOrder .univ D w :=
    part_mono le_rfl le_rfl (part_one.superset ⟨f, h, rfl⟩)
  have carries : D ≤ H * (H + 1) * (H * r.W + 2) ^ d * (10 * H ^ 2) := by
    have : 0 < H := by omega
    rw [mul_assoc, mul_assoc]; exact (Nat.le_mul_of_pos_right _ (by positivity)).trans' (by omega)
  have logQ := log_le_of_le_two_pow (Q := 2 ^ x) (by positivity) le_rfl
  rw [show (C * s.S ^ 3 : ℝ) = C * (s.S ^ 3 * (s.L * r.bits)) / (s.L * r.bits) by field_simp]
  refine ranks (fun g => PadicInt.toZModPow r.n (s.θ g)) (kronecker d r.W)
    ((residue r.n r.ξ).comp (s.θ.toAddMonoidHom.compLeft _))
    (stable (D := D) (by omega) le_rfl (by omega)) (stable (D := D + D) (by omega) (by omega) le_rfl)
    (mod_cast (r.n_pow_le (by omega)).trans (s.le_two_pow ge)) (logQ.trans (by norm_cast; omega)) (by norm_cast; omega)
    ((r.n_pow_le (by omega)).trans (s.le_two_pow (by omega))) ?_ ?_
    ((r.le_error carries).trans (r.error_le (by omega)))
    (doubling (D := D) (w := r.W) (by omega) (by omega)) (doubling (D := D + D) (w := W') (by omega) (by omega))
    (fun f hf g hg e => ?_) (fun f hf => ⟨_, fun j hj => line (hf j hj), rfl⟩) ⟨{0}, by simp; positivity, ?_⟩
    (fun g f => ?_) (fun f hf => ?_) (fun f hf => ?_) ?_
  · have h := r.n_le
    grw [(Nat.pow_le_pow_left r.W.le_succ _).trans r.pow_le_bits] at h
    norm_cast; linarith [r.n.zero_le]
  · grw [logQ, ← hD]; push_cast; linarith
  · have := (r.fits (by omega) (by omega)).injOn (fun j hj => line (hf j hj)) (fun j hj => line (hg j hj)) e
    exact funext fun j => sub_eq_zero.1 (not_imp_not.1 s.order.θ_ne_zero ((map_sub ..).trans (sub_eq_zero.2 (congrFun this j))))
  · rintro _ ⟨f, hf, g, hg, rfl⟩ e
    exact mem_singleton.2 (sub_eq_zero.2 (funext fun j =>
      kronecker_injOn (hf j trivial) (hg j trivial) (by simpa [sub_eq_zero] using e j)))
  · exact (congrArg _ (funext fun j => map_mul s.θ g (f j))).trans (residue_smul r.ξ (s.θ g) fun j => s.θ (f j))
  · choose v hv e using fun j => exists_kronecker_eq (d := d) (W := r.W) (by omega) (hf j)
    exact ⟨v, fun j _ => hv j, e⟩
  · obtain ⟨g, hg, e⟩ := exists_kronecker_eq r.bits_lt hf
    have bounded := bounded_of_mem_box hg (by omega)
    refine ⟨g, e, ?_, ?_⟩
    · rintro _ ⟨v, hv, rfl⟩ j hj; exact mul_mem_box bounded hg.1 (hv j hj)
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨s.θ g • v, fun j hj => θ_mul_mem_part bounded hg.1 (hv j hj), residue_smul ..⟩
  · rintro p mem _ ⟨f, hf, g, hg, rfl⟩ relation j
    obtain ⟨fraction, near, den⟩ := traces p mem
    obtain ⟨y, hy, e⟩ := r.exists_of_mem_sub relation
    obtain rfl := r.smul_eq (r.near_of_sq near) fraction (fun j => line (sub_mem_box (hf j trivial) (hg j trivial))) hy
      ((residue_smul ..).trans e) (by omega) (by omega) (by omega)
    obtain ⟨v, -, e⟩ := hy j
    exact den _ ⟨v, e.trans (mul_comm ..)⟩

end Register

variable (R : Rep) (d : ℕ) {T : ℕ → ℕ}

theorem common_poles_dyadicHeightMeasure (mT : IsModerate T) : ∃ B, IsModerate B ∧ ∀ᶠ ω in atTop, ∀ (s : Stage R d ω) x, s.S ≤ x →
    x ≤ T s.S → ∃ Δ, Δ ≠ 0 ∧ Bounded Δ (B s.S) (B s.S) ∧ s.Typical Δ (B s.S) (s.S ^ 6) (2 ^ x) := by
  obtain ⟨k, common⟩ := exists_common_poles
  obtain ⟨C, ranks⟩ := exists_areRanks R d (k + 2)
  obtain ⟨h, mh, large⟩ := large_traces R d mT
  obtain ⟨D, mD, hD⟩ : ∃ D, IsModerate D ∧ ∀ S, D S = C * S ^ 3 * T S + h S + k + 1 := ⟨_, by moderate, fun _ => rfl⟩
  obtain ⟨E, mE, hE⟩ : ∃ E, IsModerate E ∧ ∀ S, E S = D S * ((D S * S) ^ k * h S) := ⟨_, by moderate, fun _ => rfl⟩
  obtain ⟨_, register⟩ := exists_register R d (C + (k + 2))
    (H := fun S => 2 * D S + 2 * S + h S + T S + D S ^ k + 2 * (3 * (S ^ 5 + 2 * (E S + h S) + 1)) ^ 2) (by moderate)
  refine ⟨fun S => E S + h S, by moderate, ?_⟩
  filter_upwards [register, large, eventually_ge_atTop (48 * (d + 3) ^ (d + 1))] with ω register large big s x ge le
  obtain ⟨r, -⟩ := register s s.L 0 (by omega) le_rfl (Nat.le_self_pow (by omega) _)
  have := r.sizes; have := r.le_bits; have bits := r.bits_le; have := hD s.S
  have n0 : 0 < r.n := by omega
  choose! b fraction near using fun p (mem : p ∈ window 1 (2 ^ x)) =>
    large s (good_of_mem_window_two_pow mem (by omega)) (le_two_pow_of_mem_window mem (pow_le_pow_right₀ one_le_two le))
  choose! y y0 hy v e hv using id fraction
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Ideal ℤ[X], ∀ {p f}, f ∈ F p ↔ ∀ i, kronecker d r.W (y p) ∣ f * kronecker d r.W (v p i) :=
    ⟨fun p => ⨅ i, Submodule.comap (.mulRight ℤ[X] (kronecker d r.W (v p i))) (Ideal.span {kronecker d r.W (y p)}),
      by simp [Ideal.mem_span_singleton]⟩
  obtain ⟨Big, ranks⟩ := ranks r (D := D s.S) (h := h s.S) (b := b) (F := F) (by omega) ge (by omega) (by grw [le]; omega) (by omega)
    fun p mem => ⟨fraction p mem, near p mem, fun f den => hF.2 fun i => by
      rw [← map_mul]; exact map_dvd _ ((FreeOrder.mem_range_iff (y0 p mem) (e p mem)).1 den i)⟩
  obtain ⟨t, sub, card, exceptions, few, rest⟩ := common (y := fun p => kronecker d r.W (y p)) ranks (by omega) (by omega)
    (by gcongr <;> omega) (by positivity) fun p mem => ⟨kronecker_ne_zero ((hy p mem).mono (by omega) (by omega)) (y0 p mem),
      kronecker_mem_polyBox (by omega) (hy p mem) (by omega) (Nat.mul_le_mul_right _ (by omega)), hF.2 fun _ => dvd_mul_right ..⟩
  have size : D s.S * (#t * h s.S) ≤ E s.S := by
    grw [hE, card, Nat.log_mono_right (bits.trans (r.n_le_pow.trans s.le_pow)), Nat.log_pow one_lt_two]
  have hΔ := ((Bounded.prod fun p hp => hy p (sub hp)).pow (D s.S)).mono size size
  refine ⟨_, pow_ne_zero _ (prod_ne_zero_iff.2 fun p hp => y0 p (sub hp)), hΔ.mono (by omega) (by omega), exceptions, ?_,
    fun p mem out => ⟨_, (fraction p mem).poly_mul hΔ, ?_, by rw [← mul_sub]; exact (near p mem).mul_left _⟩⟩
  · calc _ ≤ (r.n : ℝ) ^ k * (2 ^ x / r.n ^ (k + 2)) * r.n ^ 2 := by grw [few]; gcongr; omega
      _ = _ := by field_simp; ring
  obtain ⟨g, g0, deg, dvd⟩ := rest p mem out
  replace deg : g.natDegree ≤ s.S ^ 5 := by
    norm_cast at deg
    rw [pow_succ' _ 4, pow_succ' _ 3]; exact deg.trans (by gcongr <;> omega)
  refine (FreeOrder.hasDenominator_of_dvd (y0 p mem) (e p mem) fun i => exists_dvd_of_kronecker (W := r.W)
    ((hy p mem).mono (by omega) (by omega)) (hΔ.mul (hv p mem i)) (y0 p mem) g0 deg (by omega) ?_).mono
    (by grw [s.card_le, ← pow_succ'])
  rw [map_mul, map_pow, map_prod, ← mul_assoc]
  exact hF.1 dvd i

theorem common_poles (mT : IsModerate T) : ∃ B, IsModerate B ∧ ∀ᶠ ω in atTop, ∀ s : Stage R d ω,
    ∃ Δ, Δ ≠ 0 ∧ Bounded Δ (B s.S) (B s.S) ∧ ∀ x, s.S ≤ x → x ≤ T s.S → s.Typical Δ (B s.S) (s.S ^ 6) (2 ^ x) := by
  obtain ⟨B, mB, h⟩ := common_poles_dyadicHeightMeasure R d mT
  refine ⟨fun S => (T S + 1) * B S + B S, by moderate, h.mono fun ω h s => ?_⟩
  choose! Δ ne bounded typical using fun x (mem : x ∈ Icc s.S (T s.S)) => h s x (mem_Icc.1 mem).1 (mem_Icc.1 mem).2
  have prod {t} (sub : t ⊆ Icc s.S (T s.S)) : Bounded (∏ x ∈ t, Δ x) ((T s.S + 1) * B s.S) ((T s.S + 1) * B s.S) := by
    have : #t ≤ T s.S + 1 := (card_le_card sub).trans (by simp)
    exact (Bounded.prod fun x hx => bounded x (sub hx)).mono (by gcongr) (by gcongr)
  refine ⟨_, prod_ne_zero_iff.2 ne, (prod subset_rfl).mono (by simp) (by simp), fun x ge le => ?_⟩
  rw [← prod_erase_mul _ _ (mem_Icc.2 ⟨ge, le⟩)]
  exact (typical x (mem_Icc.2 ⟨ge, le⟩)).mul (prod (erase_subset ..))

end FontaineMazurTheory.DeRham.Algebraic
