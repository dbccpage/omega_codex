import Gln.GaussianModel.QuaternionForms.Spectral.SpectralParts.Basic
import Gln.GaussianModel.QuaternionForms.Spectral.SpectralParts.Growth

noncomputable section
namespace QuaternionForms.Parts
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E R : Type} [VField E] [NRing R] {ρ : Act R (𝒪 E)} {a b : R} {f : Frame} {g : 𝔖}

theorem exists_shift {α : Type*} [MulAction 𝔖 α] [Nominal α] (f : Frame) (x : α) :
    ∃ g : 𝔖, g • f = f ∧ ∀ n, g • fresh f n x = fresh f (n + 1) x := by
  choose g e using fun n => exists_fresh_eq f n x
  have s (k) : Separate fun n => fresh f (n + k) x := ⟨_, fun _ _ h => disjoint_copySites f (by omega), fun n => lies_fresh f (n + k) x⟩
  obtain ⟨h, k⟩ := (s 0).exists_glue (g := fun n => g (n + 1) * (g n)⁻¹) (by simpa [e, mul_smul] using s 1)
  replace k (n) : h • fresh f n x = fresh f (n + 1) x := by simpa [e, mul_smul] using k n
  obtain ⟨j, p, q⟩ := (pi_apart_frame.2 (fresh_apart f · x)).exists_glue (g := h) (h := 1) (by simp [pi_apart_frame, k])
  exact ⟨j, by simpa using q, fun n => (congrFun p n).trans (k n)⟩

theorem tensorPower_succ_eq_fresh_mul_smul (h : ∀ n, g • fresh f n a = fresh f (n + 1) a) (n) :
    standardTensorPower f (n + 1) a = fresh f 0 a * g • standardTensorPower f n a ∧ g • standardTensorPower f n a ⫫ fresh f 0 b := by
  induction n with
  | zero => simp [standardTensorPower_succ]
  | succ n i => exact ⟨by rw [standardTensorPower_succ]; nth_rw 1 [i.1]; simp [standardTensorPower_succ, h, mul_assoc], by rw [standardTensorPower_succ, smul_mul', h]; have := i.2; apart⟩

theorem len_le_of_divides {x y m : E} (o : 0 ≤ v x) (d : x * m ∣ᵥ y) : len x ≤ len y + pole m := by
  have := len_mul_add_pole x m
  rw [pole_eq_zero.2 o, add_zero] at this
  grw [← d.len_le, this]
  exact le_add_right le_add_self

theorem commute_pad (ρ : Act R (𝒪 E)) (p : a ⫫ b) : Commute (ρ.pad a : E) (ρ.pad b) := by
  rw [commute_iff_eq, ← 𝒪.coe_mul, ← Act.pad_mul, p.comm, Act.pad_mul]; rfl

theorem exists_filled {c : E} {m} (l : Lies (range f) ρ) (G : g • ρ = ρ) (A : ∀ n, g • fresh f n a = fresh f (n + 1) a)
    (B : ∀ n, g • fresh f n b = fresh f (n + 1) b) (U : IsUnit (ρ.pad (fresh f 0 b) : E)) (C : ρ.pad (fresh f 0 b) * c = ρ.pad (fresh f 0 a))
    (H : IsSums c g m) : ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ ρ' ⫫ fresh f 0 (a, b) ∧ img (ρ' 1 : E) = filled m ∧ c ∈ (filled m).stab := by
  have I := (Ring.inverse_mul_eq_iff_eq_mul _ _ _ U).2 C.symm
  have K (k : ℕ) : g ^ k • c = Ring.inverse (ρ.pad (fresh f k b) : E) * ρ.pad (fresh f k a) := by
    induction k with
    | zero => simp [I]
    | succ k i => rw [pow_succ', mul_smul, i]; simp [← A, ← B, Act.pad_smul G]
  obtain ⟨e, X, Z⟩ : ∃ e, img e = filled m ∧ e ⫫ fresh f 0 (a, b) := by
    obtain ⟨e, X : _ = filled m⟩ := exists_escape H.shrinks.int
    obtain ⟨j, p, q⟩ := exists_img_apart (a := e) <| X ▸ H.filled_apart (.symm ⟨_, lies_fresh f 0 (a, b), lies_pi.2 fun k =>
      (lies_prod.2 ⟨l.mono (subset_compl_comm.1 (range_subset_iff.2 fun _ => (exists_sites_embedding (countable_range f)).choose_spec _)),
        (lies_fresh f (k + 1) (a, b)).mono (disjoint_copySites f k.succ_ne_zero).subset_compl_right⟩).of fun j q => by
          obtain ⟨p, q⟩ := by simpa using q
          simp [K, ← 𝒪.coe_smul, ← Act.pad_smul p, q]⟩)
    exact ⟨_, p.trans X, q⟩
  have T {y : R} (p : ∀ k, y ⫫ fresh f (k + 1) (a, b)) : (ρ.pad y : E) ∈ (img e).stab := X ▸ H.mem_stab (by simp) fun k => by
    obtain ⟨p, q⟩ := by simpa using p k
    refine K _ ▸ Commute.mul_right ?_ (commute_pad ρ p)
    unfold Ring.inverse; split
    exacts [.units_inv_right (commute_pad ρ q), .zero_right _]
  have T₀ (y) := T (y := fresh f 0 y) fun k => fresh_apart_fresh f k.succ_ne_zero.symm _ _
  have O : ρ 1 * e = e := by
    have (y : R) : (1 - ρ 1 : E) * ρ.pad y = 1 - ρ 1 := by simp [Act.coe_pad, sub_mul, mul_add, mul_sub]
    have := H.mul_eq_zero_of_fixed (r := (1 - ρ 1 : E)) (1 - ρ 1).v_nonneg (by simp [smul_sub, ← 𝒪.coe_smul, ← Act.smul_eq_iff.1 G])
      (by nth_rw 1 [← this (fresh f 0 b)]; rw [mul_assoc, C, this]) (x := e) (X ▸ self_mem_img e)
    rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at this
  obtain ⟨ρ', ρ'', d, u, w, Z, -⟩ := Act.exists_isSummandQuotient (z := fun k => fresh f (k + 1) (a, b)) O
    (fun y p => by simpa [Act.coe_pad, add_mul, sub_mul, O] using RIdeal.mem_stab_img.1 (T fun k => (p.symm.apply k).symm))
    (l.of_frame (fresh_apart ..)).symm Z
  obtain ⟨x, q⟩ := dvd_of_rank (RIdeal.mem_stab_img.1 (T₀ b)) (rank_unit_mul U e).ge
  refine ⟨ρ', ρ'', d, Z, (img_eq_img.2 ⟨w, u⟩).trans X, ?_⟩
  rw [← X, ← I]
  exact mul_mem (RIdeal.mem_stab_img.2 ⟨x, by rw [Ring.inverse_mul_eq_iff_eq_mul _ _ _ U, ← mul_assoc, ← q]⟩) (T₀ a)

variable [VComplete E]

theorem exists_escaping (l : Lies (range f) ρ) (a : R) (h : ∫⁻ x, x.len b ∂ρ.measure ≠ ∞) :
    ∃ ρ' ρ'' t, ρ.IsSummandQuotient ρ' ρ'' ∧ 0 ≤ t ∧ ∫⁻ x, x.len a ∂ρ'.measure + ∫⁻ x, x.len b ∂ρ''.measure = .ofReal t ∧ ∀ r < t, ∀ᶠ n : ℕ in atTop,
      ∀ x y, .ofReal (n * r) ≤ len ((ρ.pad (standardTensorPower f n a) * x + ρ.pad (standardTensorPower f n b) * y : 𝒪 E) : E) := by
  obtain ⟨g, G, S⟩ := exists_shift f (a, b)
  replace G : g • ρ = ρ := l.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 G))
  obtain ⟨A, B⟩ := by simpa [forall_and] using S
  have P (n) (y : R) : fresh f n y ⫫ ρ := l.of_frame (by simp)
  have L {τ : Act R (𝒪 E)} {y} (p : fresh f 0 y ⫫ τ) : len (τ.pad (fresh f 0 y) : E) = ∫⁻ x, x.len y ∂τ.measure := by
    obtain ⟨g, e⟩ := exists_fresh_eq f 0 y
    rw [Act.len_pad p]; simp [e]
  have U := isUnit_of_len (L (P 0 b) ▸ h)
  set c := Ring.inverse (ρ.pad (fresh f 0 b) : E) * ρ.pad (fresh f 0 a)
  have C : (ρ.pad (fresh f 0 b) : E) * c = ρ.pad (fresh f 0 a) := Ring.mul_inverse_cancel_left _ _ U
  have F : pole c ≠ ∞ := pole_mul_ne_top (by rwa [← len_eq_pole (Ring.mul_inverse_cancel _ U), L (P 0 b)]) (by simp)
  clear_value c
  obtain ⟨m, H⟩ := exists_sums c g
  obtain ⟨ρ', ρ'', d, Z, X', s⟩ := exists_filled l G A B U C H
  obtain ⟨M, N⟩ := H.eventually_pole_le X' Act.coe_unit_mul (by simp) F s
  obtain ⟨Za, Zb⟩ := by simpa using Z.symm
  have C' : (ρ'.pad (fresh f 0 b) : E) * (c * ρ' 1 + (1 - ρ' 1)) = ρ'.pad (fresh f 0 a) := by
    have q {y} (p : fresh f 0 y ⫫ ρ') : (ρ'.pad (fresh f 0 y) : E) = ρ.pad (fresh f 0 y) * ρ' 1 + (1 - ρ' 1) := by
      simp [Act.coe_pad, add_mul, sub_mul, sub_apply d (P ..) p, maps_left d.sub.gen]
    have i : (ρ' 1 : E) * ρ' 1 = ρ' 1 := Act.coe_unit_mul
    rw [q Za, q Zb]
    linear_combination (norm := noncomm_ring) C * (ρ' 1 : E) +
      (ρ.pad (fresh f 0 b) - 1 : E) * (unit_dvd.1 (RIdeal.mem_stab_img.1 (X' ▸ s)) - i)
  have D : ∫⁻ x, x.len b ∂ρ.measure = _ := d.measure ▸ lintegral_add_measure _ ρ'.measure ρ''.measure
  obtain ⟨h', h''⟩ := ENNReal.add_ne_top.1 (D ▸ h)
  have M' : HasMean (ρ'.pad (fresh f 0 b) : E) := ⟨L Zb ▸ h', by simp⟩
  have k := L Za ▸ C' ▸ (M'.mul M).len
  have Q := C' ▸ mean_mul M' M
  rw [mean_eq_len (𝒪.v_nonneg _), mean_eq_len (𝒪.v_nonneg _), L Za, L Zb] at Q
  refine ⟨ρ', ρ'', _, d, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (by finiteness)).symm, fun r q => (N _ (sub_pos.2 q)).mono fun n t x y => ?_⟩
  have V : (ρ.pad (standardTensorPower f n b) : E) * g⁻¹ • m n ∣ᵥ ρ.pad (standardTensorPower f n a) := by
    clear t
    induction n with
    | zero => simp [H.zero]
    | succ n i =>
      refine (((H.succ n).right.smul g⁻¹).mul_left _).trans ?_
      convert (i.smul g).mul_left (ρ.pad (fresh f 0 a) : E) using 1
      · rw [(tensorPower_succ_eq_fresh_mul_smul (b := b) B n).1, ← (tensorPower_succ_eq_fresh_mul_smul B n).2.comm, Act.pad_mul, 𝒪.coe_mul, inv_smul_smul, mul_assoc, ← mul_assoc _ c, C,
          (commute_pad ρ (tensorPower_succ_eq_fresh_mul_smul B n).2).left_comm]
        simp [Act.pad_smul G]
      · simp [(tensorPower_succ_eq_fresh_mul_smul (b := b) A n).1, Act.pad_mul, Act.pad_smul G]
  have := len_le_of_divides (𝒪.v_nonneg _) ((V.mul_right x.v_nonneg).add ((((H.divides_one n).smul g⁻¹).mul_left _).mul_right y.v_nonneg))
  simp_rw [Act.len_pad (l.of_frame (tensorPower_apart f n b)), Pt.len_isPow _ (isPow_tensorPower f n b), smul_one, mul_one, pole_smul] at this
  rw [lintegral_const_mul _ (by fun_prop), ← tsub_le_iff_right] at this
  refine (ENNReal.ofReal_le_of_le_toReal ((ENNReal.le_toReal_sub (H.hasMean F n).pole).trans' ?_)).trans this
  rw [ENNReal.toReal_add k h'', Q] at t
  rw [ENNReal.toReal_mul, D, ENNReal.toReal_add h' h'', ENNReal.toReal_natCast]
  linarith

theorem exists_expanding [HasConst R] (a : R) (h : ∫⁻ x, x.len b ∂ρ.measure ≠ ∞) :
    ∃ ρ' ρ'', ρ.IsSummandQuotient ρ' ρ'' ∧ (∀ᵐ x ∂ρ'.measure, x.len a ≤ x.len b) ∧ ∀ᵐ x ∂ρ''.measure, x.len b ≤ x.len a := by
  obtain ⟨f, l⟩ := exists_frame ρ
  obtain ⟨ρ', ρ'', t, d, -, e, N⟩ := exists_escaping l a h
  have F : ∫⁻ x, min (x.len a) (x.len b) ∂ρ.measure ≠ ∞ := ne_top_of_le_ne_top h (lintegral_mono fun _ => min_le_right ..)
  have : .ofReal t ≤ ∫⁻ x, min (x.len a) (x.len b) ∂ρ.measure := ENNReal.ofReal_le_of_le_toReal <| le_of_forall_lt_imp_le_of_dense fun r q => by
    obtain ⟨n, N, p⟩ := ((N r q).and (eventually_ne_atTop 0)).exists
    obtain ⟨k, _, c, s⟩ := HasConst.out (R := R)
    have A := l.of_frame (tensorPower_apart f n a)
    have B := l.of_frame (tensorPower_apart f n b)
    obtain ⟨γ, -, G, w⟩ := s.exists_row A B
    have e : ρ.pad (standardTensorPower f n a) * 1 + ρ.pad (standardTensorPower f n b) * ρ (c γ) = ρ.pad (standardTensorPower f n a + standardTensorPower f n b * c γ) := by
      simp [Act.pad, add_mul, sub_mul]; abel
    specialize N 1 (ρ (c γ))
    rw [e, Act.len_pad (by apart), ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast] at N
    rw [← ENNReal.ofReal_le_iff_le_toReal F, ← ENNReal.mul_le_mul_iff_right (a := n) (by simpa) (by simp), ← lintegral_const_mul _ (by fun_prop)]
    refine N.trans (lintegral_mono fun x => ?_)
    rw [mul_min, ← x.len_isPow (isPow_tensorPower f n a), ← x.len_isPow (isPow_tensorPower f n b)]
    simpa only [Pt.len_hom] using le_min (w _ x.hom).left.len_le (w _ x.hom).right.len_le
  rw [d.measure, lintegral_add_measure] at this F
  obtain ⟨F', F''⟩ := ENNReal.add_ne_top.1 F
  rw [← e] at this
  refine ⟨ρ', ρ'', d, (ae_eq_of_ae_le_of_lintegral_le (.of_forall fun _ => min_le_left ..) F' (by fun_prop) ?_).mono fun _ => min_eq_left_iff.1,
    (ae_eq_of_ae_le_of_lintegral_le (.of_forall fun _ => min_le_right ..) F'' (by fun_prop) ?_).mono fun _ => min_eq_right_iff.1⟩
  · exact ENNReal.le_of_add_le_add_right F'' (this.trans' (by gcongr; simp))
  · exact ENNReal.le_of_add_le_add_left F' (this.trans' (by gcongr; simp))

end QuaternionForms.Parts
