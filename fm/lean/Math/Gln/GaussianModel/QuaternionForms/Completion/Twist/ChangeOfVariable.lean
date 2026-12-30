import Gln.GaussianModel.QuaternionForms.Completion.Twist.Coranks

noncomputable section
namespace QuaternionForms.Twist
open GaussianFoundations.Laurent Set Function Filter Topology Global PowerSeries MulOpposite
open scoped ENNReal PowerSeries.WithPiTopology
variable {k M : Type} [OpField k] [AddCommGroup M] [Module kᵐᵒᵖ M] {f : k⟦X⟧}

theorem op_smul_series (c : k) (f : k⟦X⟧) : op c • f = f * C c := by ext; rw [coeff_mul_C]; rfl

def down (I : RIdeal k⟦X⟧) : Submodule kᵐᵒᵖ k⟦X⟧ := ⟨I.toAddSubmonoid, fun c f m => (op_smul_series c.unop f).symm ▸ RIdeal.mul_mem m _⟩

@[simp] theorem mem_down {I} : f ∈ down I ↔ f ∈ I := .rfl

theorem seriesRank_eq_rankGauge_down (J : RIdeal k⟦X⟧) : SRk ⊤ J = Rk ⊤ (down J) :=
  Rk.comap_apply (φ := RingHom.op (C (R := k))) ⟨AddHom.id k⟦X⟧, fun c => op_smul_series c.unop⟩ (by simp) fun y _ => ⟨y, trivial, show y - y ∈ J by simp⟩

theorem exists_tendsto {f : ℕ → k⟦X⟧} {ε : ℕ → ℝ} (t : Tendsto ε atTop (𝓝 0)) (h : ∀ m n, m ≤ n → ∃ e : k, 1 - ε m ≤ ‖e‖ ∧ (f m - f n) * C e = 0) :
    ∃ g, Tendsto f atTop (𝓝 g) := by
  have (d : ℕ) : CauchySeq fun n => coeff d (f n) := cauchySeq_of_le_tendsto_0' ε (fun m n l => by
    obtain ⟨e, r, z⟩ := h m n l
    have := rank_sylvester (coeff d (f m - f n)) e
    rw [← coeff_mul_C, z] at this
    simp only [map_sub, map_zero, norm_zero, ← dist_eq_norm] at this; linarith) t
  choose x h using fun d => cauchySeq_tendsto_of_complete (this d)
  exact ⟨.mk x, (WithPiTopology.tendsto_iff_coeff_tendsto ..).2 (by simpa)⟩

theorem saturated_down (fin : SRk ⊤ (img f) ≠ ∞) : Saturated (down (img f)) := fun X z x m => by
  have (n : ℕ) : ∃ (e : k) (g : _), e * e = e ∧ 1 - 1 / (n + 1) ≤ ‖e‖ ∧ x * C e = f * g := by
    have := ((Rk.mono_left ((Submodule.span_singleton_le_iff_mem ..).2 m)).trans_eq z).trans_lt
      (ENNReal.ofReal_pos.2 (Nat.one_div_pos_of_nat (n := n)))
    simp only [Rk_span, iInf_lt_iff, op_smul_series, mem_down, mem_img, rkOf_field] at this
    obtain ⟨a, ⟨g, e⟩, l⟩ := this
    obtain ⟨b, q⟩ := OpField.regular a
    refine ⟨a * b, g * C b, by rw [← mul_assoc, q], ?_, by simp [← mul_assoc, e]⟩
    linarith [(ENNReal.ofReal_lt_ofReal_iff'.1 l).1, (congrArg norm q).ge.trans (rank_mul_le_left ..)]
  choose e g i l h using this
  have small (n : ℕ) : ‖1 - e n‖ ≤ 1 / (n + 1) := by linarith [rank_one_sub (i n), l n]
  obtain ⟨y, t⟩ := exists_tendsto (f := g) (ε := fun n => 2 * (1 / (n + 1))) (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    fun m n r => by
      obtain ⟨b, q⟩ := OpField.regular (e m - e n)
      refine ⟨1 - b * (e m - e n), ?_, regular fin ?_⟩
      · linarith [norm_sub_norm_le 1 (b * (e m - e n)), norm_one (α := k), rank_mul_le_right b (e m - e n), small m, small n, norm_sub_rev (e m) 1,
          norm_sub_le_norm_sub_add_norm_sub (e m) 1 (e n), Nat.one_div_le_one_div (α := ℝ) r]
      · rw [← mul_assoc, mul_sub f, ← h, ← h, ← mul_sub, ← map_sub, mul_assoc, ← map_mul, mul_one_sub, ← mul_assoc, q]; simp
  have : Tendsto e atTop (𝓝 1) := tendsto_iff_norm_sub_tendsto_zero.2 <|
    squeeze_zero (by simp) (fun n => (norm_sub_rev ..).trans_le (small n)) tendsto_one_div_add_atTop_nhds_zero_nat
  exact mem_img.2 ⟨y, tendsto_nhds_unique (by simpa [h] using ((WithPiTopology.continuous_C.tendsto _).comp this).const_mul x) (t.const_mul f)⟩

theorem exists_vector {Y : Submodule kᵐᵒᵖ M} (s : Saturated Y) {d : k} (i : d * d = d) (l : .ofReal ‖d‖ < Rk ⊤ Y) :
    ∃ x : M, Rk (kᵐᵒᵖ ∙ op d • x) Y = .ofReal ‖d‖ := by
  obtain ⟨Z, -, g, l⟩ := Rk.exists_fg_of_lt (l.trans_eq (Rk.top_bot_quotient Y).symm)
  have : Saturated (⊥ : Submodule kᵐᵒᵖ (M ⧸ Y)) := fun X z => (Submodule.comap_le_comap_iff_of_surjective Y.mkQ_surjective).1 <| by
    rw [← Rk.comap_eq Y.mkQ_surjective] at z
    rw [Submodule.comap_bot, Y.ker_mkQ] at z ⊢; exact s z
  have := this.isLat_of_fg g
  have : IsLat k (img d) := .of_fg (Submodule.fg_span_singleton d)
  obtain ⟨j, p, e⟩ := IsLat.exists_split (A := k) (M := img d) (N := Z) (by simpa using l.le)
  let u : img d := ⟨d, by simp⟩
  obtain ⟨x, h⟩ := Y.mkQ_surjective (j u)
  have fixed : op d • u = u := Subtype.ext i
  have a := Rk.map_eq (f := Z.subtype ∘ₗ j) (Z.subtype_injective.comp (LeftInverse.injective e)) (kᵐᵒᵖ ∙ u) ⊥
  have b := Rk.map_eq (img d).subtype_injective (kᵐᵒᵖ ∙ u) ⊥
  have c := Rk.map_bot Y.mkQ (kᵐᵒᵖ ∙ op d • x)
  simp only [Submodule.map_span, image_singleton, Submodule.map_bot, Y.ker_mkQ] at a b c
  rw [map_smul, h, ← Submodule.coe_smul, ← map_smul, fixed] at c
  exact ⟨x, c.symm.trans (a.trans (b.symm.trans (Rk_img d)))⟩

theorem exists_generator {Y : Submodule kᵐᵒᵖ k⟦X⟧} (s : Saturated Y) (h : Rk ⊤ Y = 1) : ∃ ι, kᵐᵒᵖ ∙ ι ⊔ Y = ⊤ := by
  let P (n : ℕ) (p : k⟦X⟧ × k) := p.2 * p.2 = p.2 ∧ ‖p.2‖ = 2⁻¹ ^ n ∧ p.1 * C p.2 = 0 ∧ Rk ⊤ (kᵐᵒᵖ ∙ p.1 ⊔ Y) = .ofReal (2⁻¹ ^ n)
  have mem {x y : k⟦X⟧} (c) (e : y * C c = x) : kᵐᵒᵖ ∙ x ≤ kᵐᵒᵖ ∙ y := by
    rw [← e, ← op_smul_series]; exact Submodule.span_singleton_smul_le ..
  have step (n p) : P n p → ∃ q, P (n + 1) q ∧ q.2 * p.2 = q.2 ∧ q.1 * C (1 - p.2) = p.1 := by
    obtain ⟨ι, e⟩ := p
    rintro ⟨i, r, z, c⟩
    have lt : (2⁻¹ : ℝ) ^ (n + 1) < 2⁻¹ ^ n := pow_lt_pow_right_of_lt_one₀ (by simp) (by norm_num) n.lt_succ_self
    obtain ⟨d, j, ed, de, r⟩ := exists_part i (by positivity) (lt.le.trans r.ge)
    obtain ⟨x, l⟩ := exists_vector (s.sup_of_field (Submodule.fg_span_singleton ι)) j (by rwa [c, r, ENNReal.ofReal_lt_ofReal_iff (by positivity)])
    dsimp only at *
    have a : (ι + x * C d) * C (1 - e) = ι := by rw [map_sub, map_one, mul_one_sub, add_mul, z, mul_assoc, ← map_mul, de]; simp
    have b : (ι + x * C d) * C d = x * C d := by nth_rw 2 [← ed]; rw [map_mul, ← mul_assoc, add_mul, z]; simp [mul_assoc, ← map_mul, de, j]
    refine ⟨(ι + x * C d, e - d), ⟨by simp [mul_sub, sub_mul, *], ?_, ?_, ?_⟩, by simp [sub_mul, *], a⟩
    · have := rank_add j (by simp [mul_sub, sub_mul, *] : (e - d) * (e - d) = e - d) (by simp [mul_sub, *]) (by simp [sub_mul, *])
      rw [add_sub_cancel] at this; dsimp only; rw [pow_succ] at *; linarith
    · rw [map_sub, mul_sub, b, add_mul, z, mul_assoc, ← map_mul, de]; simp
    · have : kᵐᵒᵖ ∙ (ι + x * C d) = kᵐᵒᵖ ∙ (x * C d) ⊔ kᵐᵒᵖ ∙ ι := (sup_le (mem _ b) (mem _ a)).antisymm' <|
        (Submodule.span_singleton_le_iff_mem ..).2 (add_comm ι _ ▸ Submodule.add_mem_sup (by simp) (by simp))
      have sum := Rk.add_of_le (le_top (a := kᵐᵒᵖ ∙ op d • x ⊔ (kᵐᵒᵖ ∙ ι ⊔ Y))) le_sup_right
      rw [Rk.sup_self, l, c, op_smul_series, ← sup_assoc, ← this] at sum
      rw [ENNReal.eq_sub_of_add_eq (by finiteness) sum, ← ENNReal.ofReal_sub _ (by positivity)]; rw [r]; congr 1; ring
  choose! next good le keep using step
  let p (n : ℕ) : k⟦X⟧ × k := n.rec (0, 1) next
  have good (n) : P n (p n) := n.rec (by simp [P, p, h]) fun n => good n _
  have chain (m n) (l : m ≤ n) : (p n).2 * (p m).2 = (p n).2 ∧ (p n).1 * C (1 - (p m).2) = (p m).1 := by
    induction n, l using Nat.le_induction with
    | base => simp [mul_sub, (good m).1, (good m).2.2.1]
    | succ n _ i =>
      have a : (p (n + 1)).2 * _ = (p (n + 1)).2 := le n _ (good n)
      have b : (p (n + 1)).1 * _ = _ := keep n _ (good n)
      exact ⟨by rw [← a, mul_assoc, i.1], by rw [← i.2, ← b, mul_assoc, ← map_mul, one_sub_mul, mul_one_sub (p n).2, i.1, sub_self, sub_zero]⟩
  have zero : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num)
  obtain ⟨ι, t⟩ := exists_tendsto (f := fun n => (p n).1) zero fun m n l =>
    ⟨1 - (p m).2, by rw [rank_one_sub (good m).1, (good m).2.1], by rw [sub_mul, (chain m n l).2, (chain m m le_rfl).2, sub_self]⟩
  refine ⟨ι, top_unique (s.sup_of_field (Submodule.fg_span_singleton ι) (le_zero_iff.1 ?_))⟩
  refine ge_of_tendsto' (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal zero) fun m => ?_
  grw [← (good m).2.2.2, mem _ (tendsto_nhds_unique (t.mul_const _) (tendsto_atTop_of_eventually_const fun n l => (chain m n l).2))]

structure Expansion (f : k⟦X⟧) where
  ι : k⟦X⟧
  Φ : k⟦X⟧ →+ k⟦X⟧
  divide (m) : ∃ c h, m = ι * C c + f * h
  step (c h) : Φ (ι * C c + f * h) = C c + X * Φ h

theorem nonempty_expansion (h : SRk ⊤ (img f) = 1) : Nonempty (Expansion f) := by
  have fin : SRk ⊤ (img f) ≠ ∞ := by simp [h]
  rw [seriesRank_eq_rankGauge_down] at h
  obtain ⟨ι, top⟩ := exists_generator (saturated_down fin) h
  let j : k × k⟦X⟧ →+ k⟦X⟧ := .mk' (fun p => ι * C p.1 + f * p.2) (by simp [mul_add, add_add_add_comm])
  have : Bijective j := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun ⟨c, g⟩ e => ?_, fun m => ?_⟩
    · change ι * C c + f * g = 0 at e
      obtain rfl : c = 0 := by
        rw [← top, Rk.sup_self, Rk_span] at h
        simpa using h.ge.trans (iInf₂_le c (mem_down.2 <| mem_img.2 ⟨-g, by rwa [op_smul_series, mul_neg, eq_neg_iff_add_eq_zero]⟩))
      simp [regular fin (by simpa using e : f * g = 0)]
    · obtain ⟨_, a, _, b, rfl⟩ := Submodule.mem_sup.1 (top.ge (Submodule.mem_top (x := m)))
      obtain ⟨⟨c, rfl⟩, g, rfl⟩ := Submodule.mem_span_singleton.1 a, mem_img.1 b
      exact ⟨(c.unop, g), congrArg (· + f * g) (op_smul_series c.unop ι).symm⟩
  obtain ⟨π, Q, i⟩ : ∃ (π : k⟦X⟧ →+ k) (Q : k⟦X⟧ →+ k⟦X⟧), ∀ c g, π (ι * C c + f * g) = c ∧ Q (ι * C c + f * g) = g :=
    let e := AddEquiv.ofBijective j this
    ⟨(AddMonoidHom.fst ..).comp e.symm.toAddMonoidHom, (AddMonoidHom.snd ..).comp e.symm.toAddMonoidHom, fun c g =>
      by exact Prod.ext_iff.1 (show e.symm (ι * C c + f * g) = (c, g) from e.symm_apply_apply (c, g))⟩
  refine ⟨⟨ι, .mk' (fun m => .mk fun n => π (Q^[n] m)) fun _ _ => by ext; simp, fun m => let ⟨p, e⟩ := this.2 m; ⟨p.1, p.2, e.symm⟩, fun c g => ?_⟩⟩
  ext (_ | n) <;> rw [AddMonoidHom.mk'_apply, coeff_mk]
  · exact (i c g).1.trans (by simp)
  · rw [iterate_succ_apply, (i c g).2]; simp

namespace Expansion
variable (E : Expansion f) {a m : k⟦X⟧}

theorem base : E.Φ E.ι = 1 := by simpa using E.step 1 0
theorem shift (m) : E.Φ (f * m) = X * E.Φ m := by simpa using E.step 0 m
theorem shift_pow (n : ℕ) (m) : E.Φ (f ^ n * m) = X ^ n * E.Φ m := by induction n <;> simp [pow_succ', mul_assoc, shift, *]

theorem ext {F G : k⟦X⟧ → k⟦X⟧} (h : ∀ c m, F (E.ι * C c + f * m) - G (E.ι * C c + f * m) = X * (F m - G m)) (m) : F m = G m := eq_of_dvd fun n => by
  induction n generalizing m with
  | zero => simp
  | succ n i => obtain ⟨c, m, rfl⟩ := E.divide m; rw [h, pow_succ']; exact mul_dvd_mul_left _ (i m)

theorem linear (q : k) : ∀ m, E.Φ (m * C q) = E.Φ m * C q := E.ext fun c m => by
  rw [add_mul, mul_assoc, mul_assoc, ← map_mul, step, step, map_mul]; noncomm_ring

theorem mul (h : Commute a f) : ∀ m, E.Φ (a * m) = E.Φ (a * E.ι) * E.Φ m := E.ext fun c m => by
  rw [step, mul_add, map_add, ← mul_assoc, linear, h.left_comm, shift, mul_add, (commute_X _).left_comm]; noncomm_ring

theorem approx (n : ℕ) (g) : ∃ m, X ^ n ∣ g - E.Φ m := by
  induction n with
  | zero => simp
  | succ n i =>
    obtain ⟨m, r, e⟩ := i
    refine ⟨m + f ^ n * (E.ι * C (constantCoeff r)), ?_⟩
    rw [map_add, ← sub_sub, e, shift_pow, linear, base, ← mul_sub, pow_succ]
    exact mul_dvd_mul_left _ (X_dvd_iff.2 (by simp))

theorem pow_dvd {n : ℕ} (h : X ^ n ∣ E.Φ m) : f ^ n ∣ m := by
  induction n generalizing m with
  | zero => simp
  | succ n i =>
    obtain ⟨c, m, rfl⟩ := E.divide m
    rw [step, X_pow_dvd_iff] at h
    obtain rfl : c = 0 := by simpa using h 0
    simpa [pow_succ'] using mul_dvd_mul_left f (i (m := m) (X_pow_dvd_iff.2 fun j => by simpa using h (j + 1)))

theorem dvd (h : Commute a f) : a ∣ m → E.Φ (a * E.ι) ∣ E.Φ m := fun ⟨x, e⟩ => ⟨_, e ▸ E.mul h x⟩
theorem dvd_pow (h : Commute a f) {n : ℕ} (d : a ∣ f ^ n) : E.Φ (a * E.ι) ∣ X ^ n := by simpa [shift_pow, base] using E.dvd h (d.mul_right E.ι)

theorem seriesRank_changeOfVariable (h : Commute a f) {n : ℕ} (d : a ∣ f ^ n) : SRk ⊤ (img (E.Φ (a * E.ι))) = SRk ⊤ (img a) := by
  rw [seriesRank_eq_rankGauge_down (img a)]
  refine (Rk.comap_apply (φ := RingHom.op (C (R := k))) ⟨E.Φ.toAddHom, fun c m => (congrArg _ (op_smul_series c.unop m)).trans (E.linear ..)⟩ (X := ⊤) (by simp)
    fun g _ => (E.approx n g).imp fun m x => ⟨trivial, mem_img.2 ((E.dvd_pow h d).trans x)⟩).trans (congrArg _ ?_)
  refine Submodule.ext fun m => mem_img.trans (.trans ⟨fun ⟨g, (e : E.Φ m = _)⟩ => ?_, E.dvd h⟩ mem_img.symm)
  obtain ⟨x, r, q⟩ := E.approx n g
  simpa using (d.trans (E.pow_dvd (m := m - a * x) ⟨_, by rw [map_sub, e, E.mul h x, ← mul_sub, q, (commute_X_pow ..).left_comm]⟩)).add (dvd_mul_right a x)

end Expansion
end QuaternionForms.Twist
