import Gln.GaussianModel.QuaternionForms.Spectral.Lattice.Measure

namespace QuaternionForms.Act
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory
open scoped ENNReal

variable {E R : Type} [VField E] [NRing R] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} {ρ ρ' ρ'' τ : Act R (𝒪 E)} {a b : R} {s : ℝ} {f h u : E}

theorem IsSummandQuotient.measure (d : ρ.IsSummandQuotient ρ' ρ'') : ρ.measure = ρ'.measure + ρ''.measure := by
  have H := ρ.envelope
  obtain ⟨χ', χ'', k, o⟩ := H.exists_isSummandQuotient d
  rw [H.agrees.measure_eq_map, measure_eq_map (τ := ρ') (ρ := χ') (φ := H.φ) (z := (H.χ, χ', ρ, ρ')) fun a p => ?_,
    measure_eq_map (τ := ρ'') (ρ := χ'') (φ := H.φ) (z := (H.χ, χ'', ρ, ρ'')) fun a p => ?_, ← Measure.map_add _ _ (by fun_prop)]
  · congr 1
    refine measure_eq_of_len regular_add (ae_mem_above H.base) (ae_add_measure_iff.2
      ⟨ae_mem_above (z := (H.χ, χ')) fun c p => ?_, ae_mem_above (z := (H.χ, χ'')) fun c p => ?_⟩) (H.χ, χ', χ'') fun a p => ?_ <;>
      simp only [apart_prod] at p
    · rw [k.sub_apply (by apart!) (by apart!), H.base c p.1, mul_assoc, k.sub.left]
    · rw [k.quot_apply (by apart!) (by apart!), H.base c p.1, (show χ'' 1 ⫫ c by apart!).comm.left_comm, k.quot.right]
    · rw [k.len_eq p.1 p.2.1 p.2.2, len_pad p.2.1, len_pad p.2.2, lintegral_add_measure]
  all_goals first
    | rw [d.sub_apply (by apart!) (by apart!), k.sub_apply (by apart!) (by apart!), o, H.apply a (by apart!)]
    | rw [d.quot_apply' (by apart!) (by apart!), k.quot_apply' (by apart!) (by apart!), o, H.apply a (by apart!)]

theorem mul_lenTo_le_lenTo_tensorPower {w : Frame} (l : Lies (range w) ρ) (p : a ⫫ ρ) (q : 0 ≤ s) (n : ℕ) :
    n * lenTo s (ρ.pad a : E) ≤ lenTo (n * s) (ρ.pad (standardTensorPower w n a) : E) := by
  induction n with
  | zero => simp
  | succ n i =>
    obtain ⟨g, e⟩ := exists_fresh_eq w n a
    obtain ⟨k, x, y⟩ := p.exists_glue (g := g) (h := 1) (by simpa [e] using l.of_frame (fresh_apart w n a))
    rw [Nat.cast_succ, add_one_mul, add_one_mul, standardTensorPower_succ, pad_mul, e, ← x, pad_smul (by simpa using y)]
    grw [𝒪.coe_mul, ← add_le_lenTo_mul (𝒪.v_nonneg _) (𝒪.v_nonneg _) (by positivity) q, 𝒪.coe_smul, lenTo_smul, i]

theorem len_pad_le_of_conj (i : IsUnit u) (e : ∀ a, a ⫫ z → τ a * u = u * ρ a) (p : a ⫫ ρ) (q : a ⫫ τ) : len (ρ.pad a : E) ≤ len (τ.pad a : E) := by
  obtain ⟨c, uc, c₁, c₂, -⟩ := exists_fraction_left u
  obtain ⟨d, ud, d₁, d₂, -⟩ := exists_fraction_right u
  have key (b) (p : b ⫫ z) (s) : lenTo s (ρ.pad b : E) ≤ lenTo s c + lenTo s (τ.pad b : E) + lenTo s (u * d) := by
    have : c * u * ρ.pad b * d = c * τ.pad b * (u * d) := by
      rw [← mul_assoc, mul_assoc c u, mul_assoc c _ u]; congr 2; simp [coe_pad, mul_add, add_mul, mul_sub, sub_mul, e b p, e 1 one_apart]
    grw [← lenTo_mul_le c₁ (𝒪.v_nonneg _), ← lenTo_mul_le (v_mul_nonneg c₁ (𝒪.v_nonneg _)) d₂, ← this]
    exact lenTo_le_of_rks fun r _ _ => (rks_mul_int_le d₁ ..).trans (rks_int_mul_le c₂ ..)
  obtain t | t := eq_or_ne (len (τ.pad a : E)) ∞
  · simp [t]
  refine le_of_tendsto (tendsto_lenTo _) ((eventually_gt_atTop 0).mono fun s o => (ENNReal.ofReal_le_iff_le_toReal t).2 ?_)
  have small {x : E} (i : IsUnit x) : Tendsto (fun n : ℕ => lenTo (n * s) x / n) atTop (𝓝 0) := by
    simpa [isUnit_iff_rank.1 i, ← div_div, o.ne'] using
      ((tendsto_lenTo_div_atTop x).comp (tendsto_natCast_atTop_atTop.atTop_mul_const o)).mul_const s
  refine (ge_of_tendsto (((small uc).add_const (len (τ.pad a : E)).toReal).add (small (i.mul ud)))
    ((eventually_gt_atTop 0).mono fun n k => ?_)).trans_eq (by simp)
  obtain ⟨w, l⟩ := exists_frame (z, ρ, τ)
  simp only [lies_prod] at l
  have := lenTo_le_len (n * s) (τ.pad (standardTensorPower w n a) : E)
  simp only [len_pad (l.2.2.of_frame (tensorPower_apart w n a)), Pt.len_isPow _ (isPow_tensorPower w n a)] at this
  rw [lintegral_const_mul _ (by fun_prop), ← len_pad q, ENNReal.ofReal_le_iff_le_toReal (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
  have := (mul_lenTo_le_lenTo_tensorPower l.2.1 p o.le n).trans (key _ (l.1.of_frame (tensorPower_apart w n a)) _)
  generalize n * s = r at *
  field_simp; linarith

theorem measure_eq_of_conj (i : IsUnit u) (e : ∀ a, a ⫫ z → τ a * u = u * ρ a) : τ.measure = ρ.measure := by
  have H := ρ.envelope
  obtain ⟨u', r, l⟩ := isUnit_iff_exists.1 i
  replace e (a) (p : a ⫫ z) : τ a = u * ρ a * u' := by rw [← e a p, mul_assoc, r, mul_one]
  obtain ⟨χ, w, k⟩ := H.exists_conj l e
  rw [H.agrees.measure_eq_map, measure_eq_map (ρ := χ) (φ := H.φ) (z := (z, w, H.χ, ρ)) fun a p => 𝒪.ext (by
    rw [e a (by apart!), k _ (by apart!), H.apply a (by apart!)])]
  congr 1
  refine measure_eq_of_len inferInstance (ae_mem_above (z := (w, u, H.χ)) fun c p => 𝒪.ext ?_) (ae_mem_above H.base) (χ, H.χ) fun a p => ?_
  · rw [𝒪.coe_mul, k _ (by apart!), k 1 one_apart, H.base c (by apart!), 𝒪.coe_mul, (show u ⫫ (c : E) by apart!).comm.left_comm, mul_assoc]
  · have ⟨p, q⟩ := apart_prod.1 p
    exact len_pad q ▸ le_antisymm (len_pad_le_of_conj (z := w) (isUnit_iff_exists.2 ⟨u, l, r⟩) (fun a p => by simp [k a p, ← mul_assoc, l]) p q)
      (len_pad_le_of_conj (z := w) i (fun a p => by simp [k a p, mul_assoc, l]) q p)

namespace Maps

theorem measure_eq (m : ρ.gen.Maps τ.gen f) (r : ‖(ρ 1 : E)‖ ≤ ‖f‖) (r' : ‖(τ 1 : E)‖ ≤ ‖f‖) : ρ.measure = τ.measure := by
  have x : f * ρ 1 = f := m.right
  have y : τ 1 * f = f := m.left
  replace r := r.antisymm (by simpa [x] using rank_mul_le_right f (ρ 1))
  replace r' := r'.antisymm (by simpa [y] using rank_mul_le_left (τ 1 : E) f)
  obtain ⟨c, d, e, -, p, q, -⟩ := exists_equivalent (e := (1 - τ 1 : E)) (f := 1 - ρ 1) (by simp [mul_sub, sub_mul]) (by simp [mul_sub, sub_mul])
    (by simp [rank_one_sub, r, r'])
  have p' (a) : τ a * c = 0 := by rw [← p, ← mul_assoc]; simp [mul_sub]
  have q' (a) : c * ρ a = 0 := by rw [← q, mul_assoc]; simp [sub_mul]
  obtain ⟨z, k⟩ := m.exists_frame
  refine (measure_eq_of_conj (u := f + c) (z := z) (isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm ?_))
    fun a p => by simpa [mul_add, add_mul, p', q'] using k a p).symm
  grw [rank_add_of_blocks y (p' 1) x (q' 1), ← rank_mul_le_left c d]; simp [e, rank_one_sub, r']

theorem exists_image (m : ρ.gen.Maps τ.gen f) : ∃ τ' τ'', τ.IsSummandQuotient τ' τ'' ∧ ρ.gen.Maps τ'.gen f ∧ f ∣ τ' 1 ∧ ‖(τ' 1 : E)‖ = ‖f‖ := by
  obtain ⟨z, k⟩ := m.exists_frame
  obtain ⟨τ', τ'', d, p, q, -⟩ := exists_isSummandQuotient (ρ := τ) m.left (fun a p => ⟨_, k a p⟩) apart_unit apart_unit
  have l {a b : E} : a ∣ b → ‖b‖ ≤ ‖a‖ := fun ⟨_, e⟩ => e ▸ rank_mul_le_left ..
  exact ⟨τ', τ'', d, d.gen.maps_sub m p, q, (l q).antisymm (l p)⟩

theorem measure_le_of_surjective (m : ρ.gen.Maps τ.gen f) (r : ‖(τ 1 : E)‖ ≤ ‖f‖) : τ.measure ≤ ρ.measure := by
  obtain ⟨z, k⟩ := m.exists_frame
  have x : f * ρ 1 = f := m.right
  obtain ⟨b, e, l⟩ : ∃ b, f * b * f = f ∧ ρ 1 * b = b := let ⟨b, e⟩ := OpField.regular f; ⟨ρ 1 * b, by simp [← mul_assoc, x, e]⟩
  have o : f * (ρ 1 - b * f) = 0 := by simp [mul_sub, ← mul_assoc, x, e]
  obtain ⟨ρ', ρ'', d, ⟨c, p⟩, ⟨c', q⟩, -⟩ := exists_isSummandQuotient (ρ := ρ) (z := z) (f := ρ 1 - b * f) (by simp [mul_sub, ← mul_assoc, l])
    (fun a p => ⟨ρ a * (ρ 1 - b * f), by
      rw [sub_mul, mul_assoc, ← mul_assoc f, ← gen_apply (a := a), ← k a p, mul_assoc, o]; simp [← mul_assoc]⟩) apart_unit apart_unit
  rw [d.measure, measure_eq (d.gen.maps_quot m (by simp [q, ← mul_assoc, o])) ?_ r]
  · exact Measure.le_add_left le_rfl
  have t : (ρ'' 1 : E) * (ρ 1 - b * f) = 0 := by rw [p, ← mul_assoc, ← 𝒪.coe_mul, d.quot_mul_sub]; simp
  rw [mul_sub, ← 𝒪.coe_mul, d.quot.right, sub_eq_zero, ← mul_assoc] at t
  exact t ▸ rank_mul_le_right ..

theorem exists_measure (m : ρ.gen.Maps τ.gen f) : ∃ ν ≤ ρ.measure, ν ≤ τ.measure ∧ ν univ = .ofReal ‖f‖ :=
  let ⟨τ', _, d, n, _, r⟩ := m.exists_image
  ⟨_, n.measure_le_of_surjective r.le, d.measure ▸ Measure.le_add_right le_rfl, r ▸ τ'.measure_univ⟩

theorem measure_le_of_injective (m : ρ.gen.Maps τ.gen f) (r : ‖(ρ 1 : E)‖ ≤ ‖f‖) : ρ.measure ≤ τ.measure :=
  let ⟨_, _, d, n, _, e⟩ := m.exists_image; d.measure ▸ Measure.le_add_right (n.measure_eq r e.le).le

theorem eq_zero (m : ρ.gen.Maps τ.gen f) (d : ρ.measure ⟂ₘ τ.measure) : f = 0 := by
  obtain ⟨ν, p, q, e⟩ := m.exists_measure
  simpa [(Measure.MutuallySingular.self_iff ν).1 (d.mono p q)] using e.symm

theorem measure_exact (m : ρ'.gen.Maps ρ.gen f) (n : ρ.gen.Maps ρ''.gen h) (e : h * f = 0) (r : ‖(ρ' 1 : E)‖ ≤ ‖f‖) (r' : ‖(ρ'' 1 : E)‖ ≤ ‖h‖)
    (t : ‖(ρ 1 : E)‖ ≤ ‖f‖ + ‖h‖) : ρ.measure = ρ'.measure + ρ''.measure := by
  obtain ⟨τ', τ'', d, k, ⟨c, p⟩, q⟩ := m.exists_image
  rw [d.measure, k.measure_eq r q.le, measure_eq (d.gen.maps_quot n (by simp [p, ← mul_assoc, e])) (by linarith [d.rank_unit]) r']

end Maps
end QuaternionForms.Act
