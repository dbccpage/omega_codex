import Gln.GaussianModel.SteinbergForms.Local.Kummer.Defs

noncomputable section

namespace SteinbergForms.Local.Kummer

open SteinbergRankThree.Half Filter Topology SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Roots (log unity)

variable [SteinbergRankThree.Datum] {n a : ℕ} {S : Type} {y z : Shtuka Cl n} {𝕜 : Coef}

theorem sq_lt : (ℓ : ℝ)⁻¹ ^ 2 < (ℓ : ℝ)⁻¹ := pow_lt_self_of_lt_one₀ (inv_pos.2 ell_gt_zero) ell_inv_lt one_lt_two

theorem norm_log_sub {x y : Roots Cl} (h : ‖x 1 - y 1‖ < (ℓ : ℝ)⁻¹) : ‖log x - log y‖ = ‖x 1 - y 1‖ := by
  rw [← Roots.norm_sub_apply] at h ⊢; rw [← map_sub, Roots.norm_log h]

theorem continuous_log : Continuous (log (K := Cl)) := continuous_iff_continuousAt.2 fun x => by
  have t := tendsto_iff_norm_sub_tendsto_zero.1 ((Roots.uniformContinuous_apply 1).continuous.tendsto x)
  exact tendsto_iff_norm_sub_tendsto_zero.2 (t.congr' ((t.eventually_lt_const (inv_pos.2 ell_gt_zero)).mono fun _ h => (norm_log_sub h).symm))

theorem eventually_log (x : Roots Cl) {ε : ℝ} (p : 0 < ε) : ∀ᶠ c in 𝓝 (log x), ∃ y, dist y x < ε ∧ log y = c := by
  obtain ⟨m, l⟩ := exists_pow_lt_of_lt_one p ell_inv_lt
  have z : (ℓ ^ m : ℚ_[ℓ]) ≠ 0 := by simp
  have : Tendsto (fun c => ‖(ℓ ^ m : ℚ_[ℓ])⁻¹ • (c - log x)‖) (𝓝 (log x)) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [this.eventually_lt_const (inv_pos.2 ell_gt_zero)] with c h
  obtain ⟨y, e, n⟩ := Roots.exists_log h
  refine ⟨x + (ℓ ^ m : ℚ_[ℓ]) • y, lt_of_le_of_lt ?_ l, by simp [e]⟩
  have : ‖y‖ ≤ (ℓ : ℝ)⁻¹ := max_eq_right_iff.1 (y.max_norm.symm.trans (max_eq_right (n ▸ h.le)))
  rw [dist_self_add_left, Roots.norm_smul z, show ‖(ℓ ^ m : ℚ_[ℓ])‖⁻¹ = (ℓ ^ m : ℕ) by simp, Real.rpow_natCast]
  grw [pow_le_pow_of_le_one (norm_nonneg y) y.norm_lt_one.le (m.lt_pow_self ell_prime.one_lt).le, this]

theorem apply_mem {x : Roots Cl} (h : ‖x 1 - 1‖ < (ℓ : ℝ)⁻¹) (m : log x ∈ 𝕜) : x 1 ∈ 𝕜 := by
  have : FiniteDimensional ℚ_[ℓ] 𝕜.field.toSubalgebra.toSubmodule := 𝕜.finite
  obtain ⟨y, e, n, k⟩ := Roots.exists_log_mem ((Roots.norm_log h).trans_lt h) (S := 𝕜.field.toSubalgebra) m
    (Submodule.complete_of_finiteDimensional 𝕜.field.toSubalgebra.toSubmodule)
  have := norm_log_sub (x := x) (y := y) (by simpa using (norm_sub_le' le_rfl (n.trans (Roots.norm_log h)).le).trans_lt h)
  rwa [show x 1 = y 1 by simpa [e, sub_eq_zero] using this.symm]

theorem tendsto_near {f : S → Shtuka Cl n} {l} : Tendsto f l (near z) ↔ ∀ i j, Tendsto (fun s => (f s).entry i j) l (𝓝 (z.entry i j)) := by
  simp [near, tendsto_pi_nhds]

theorem pure_le_near (z : Shtuka Cl n) : pure z ≤ near z := tendsto_near (f := id).2 fun _ _ => tendsto_pure_nhds ..

theorem tendsto_entry (z : Shtuka Cl n) (i j t) : Tendsto (·.entry i j t) (near z) (𝓝 (z.entry i j t)) :=
  ((Roots.uniformContinuous_apply t).continuous.tendsto _).comp (tendsto_near.1 tendsto_id i j)

theorem tendsto_poly {f} (h : f ∈ Shtuka.Poly n 𝕜) : Tendsto f (near z) (𝓝 (f z)) := by
  induction h using Algebra.adjoin_induction with
  | algebraMap => exact tendsto_const_nhds
  | add _ _ _ _ a b => exact a.add b
  | mul _ _ _ _ a b => exact a.mul b
  | mem f h =>
    obtain ⟨t, rfl⟩ | ⟨p, rfl⟩ := h
    exacts [tendsto_finsetProd _ fun _ _ => tendsto_finsetProd _ fun _ _ => tendsto_entry .., (continuous_log.tendsto _).comp (tendsto_near.1 tendsto_id ..)]

theorem eventually_field {f} (h : f ∈ Shtuka.Poly n 𝕜) (z) : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ y in near z, (∀ i j, y.log i j ∈ 𝕜) → f y ∈ 𝕜 := by
  induction h using Algebra.adjoin_induction with
  | algebraMap c => exact (Coef.eventually_mem c).mono fun _ h => .of_forall fun _ _ => h
  | add _ _ _ _ a b => filter_upwards [a, b] with _ a b; filter_upwards [a, b] with _ a b h using add_mem (a h) (b h)
  | mul _ _ _ _ a b => filter_upwards [a, b] with _ a b; filter_upwards [a, b] with _ a b h using mul_mem (a h) (b h)
  | mem f h =>
    obtain ⟨t, rfl⟩ | ⟨p, rfl⟩ := h
    swap; · exact .of_forall fun _ => .of_forall fun _ h => h ..
    filter_upwards [eventually_all.2 fun p : Fin n × Fin n => Coef.eventually_mem (z.entry p.1 p.2 (t p.2 p.1)),
      eventually_all.2 fun p : Fin n × Fin n => Coef.eventually_mem (z.log p.1 p.2)] with 𝕜 a b
    filter_upwards [eventually_all.2 fun p : Fin n × Fin n => Metric.tendsto_nhds.1 (tendsto_entry z p.1 p.2 (t p.2 p.1)) _ (inv_pos.2 ell_gt_zero)] with y d h
    refine prod_mem fun j _ => prod_mem fun i _ => ?_
    have := apply_mem (𝕜 := 𝕜) (x := t j i • (y.entry i j - z.entry i j))
      (by rw [Roots.smul_apply, mul_one, Roots.norm_sub_apply, ← dist_eq_norm]; exact d (i, j))
      (by rw [map_smul, map_sub, Algebra.smul_def]; exact mul_mem (𝕜.algebraMap_mem _) (sub_mem (h i j) (b (i, j))))
    rw [Roots.smul_apply, mul_one, Roots.sub_apply] at this
    simpa only [div_mul_cancel₀ _ ((z.entry i j).apply_ne_zero (t j i))] using mul_mem this (a (i, j))

theorem box_mem_near (h : z ∈ box n a) : box n a ∈ near z :=
  eventually_all.2 fun i => eventually_all.2 fun j => (Metric.tendsto_nhds.1 (tendsto_entry z i j (ℓ ^ a)) _ (pow_pos (inv_pos.2 ell_gt_zero) 2)).mono fun y l => by
    rw [dist_eq_norm] at l; simpa only [sub_add_sub_cancel] using norm_add_le' l.le (h i j)

@[simp] theorem log_shift (b) : (shift a z b).log = z.log := by ext; simp [Shtuka.log, shift]

@[simp] theorem shift_zero : shift a z 0 = z := by simp [shift]

@[simp] theorem shift_shift (b c) : shift a (shift a z b) c = shift a z (b + c) := by
  ext i j : 3; simp only [shift, Pi.add_apply, PadicInt.coe_add, add_div]; rw [add_smul, add_assoc]

theorem shift_mem (h : z ∈ box n a) (b) : shift a z b ∈ box n a := fun i j => by simpa [shift, Roots.unity_eq_one.2 (b i j).2] using h i j

theorem tendsto_shift {f : S → Shtuka Cl n} {g : S → Deck n} {l b} (h : Tendsto f l (near z)) (k : Tendsto g l (𝓝 b)) :
    Tendsto (fun s => shift a (f s) (g s)) l (near (shift a z b)) := tendsto_near.2 fun i j => by
  have c : Continuous fun b : Deck n => (b i j : ℚ_[ℓ]) := continuous_subtype_val.comp (continuous_apply_apply i j)
  simpa only [shift, Function.comp_def] using
    (tendsto_near.1 h i j).add ((((Roots.continuous_smul (unity : Roots Cl)).comp (c.div_const (ℓ ^ a))).tendsto b).comp k)

variable (a) in
structure Over (w : Fin n ⊕ Fin n → Cl) (z : Shtuka Cl n) : Prop where
  mem : z ∈ box n a
  log (i j) : z.log i j = ℓ ^ 2 / ℓ ^ a * (w (.inl i) * w (.inr j))

variable {w : Fin n ⊕ Fin n → Cl}

theorem Over.shift (h : Over a w z) (b) : Over a w (shift a z b) := ⟨shift_mem h.mem b, by simpa using h.log⟩

theorem Over.eq_shift (h : Over a w z) (k : Over a w y) : ∃ b, Kummer.shift a z b = y := by
  have e (i j) : Roots.log (y.entry i j) = Roots.log (z.entry i j) := (k.log i j).trans (h.log i j).symm
  choose c x using fun i j => (Roots.log_eq_zero (x := y.entry i j - z.entry i j)).1 (by simp [e])
  refine ⟨fun i j => ⟨c i j * ℓ ^ a, (Roots.unity_eq_one (K := Cl)).1 ?_⟩, by ext i j : 3; simp [Kummer.shift, ← x]⟩
  have := norm_log_sub (x := (ℓ ^ a : ℚ_[ℓ]) • y.entry i j) (y := (ℓ ^ a : ℚ_[ℓ]) • z.entry i j) (by simpa using (norm_sub_le' (k.mem i j) (h.mem i j)).trans_lt sq_lt)
  rw [← Roots.smul_apply, ← x]
  simpa [e, sub_eq_zero, div_eq_one_iff_eq] using this.symm

variable (a) in
theorem exists_over (h : ∀ v, ‖w v‖ ≤ 1) : ∃ z, Over a w z := by
  have l (i j) : ‖ℓ ^ 2 * (w (.inl i) * w (.inr j))‖ ≤ (ℓ : ℝ)⁻¹ ^ 2 := by grw [norm_mul, norm_mul, h, h]; simp
  choose x e k using fun i j => Roots.exists_log ((l i j).trans_lt sq_lt)
  exact ⟨⟨fun i j => (ℓ ^ a : ℚ_[ℓ])⁻¹ • x i j, by intros; simp only [map_smul, e, Algebra.smul_def]; ring⟩,
    fun i j => by simpa using (k i j).trans_le (l i j), fun i j => by simp [Shtuka.log, e, Algebra.smul_def]; ring⟩

theorem Over.eventually (h : Over a w z) {U} (m : U ∈ near z) : ∀ᶠ w' in 𝓝 w, ∃ y ∈ U, Over a w' y := by
  obtain ⟨ε, p, u⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 (inter_mem m (box_mem_near h.mem))
  have t (i j : Fin n) := (Continuous.tendsto' (f := fun w : Fin n ⊕ Fin n → Cl => ℓ ^ 2 / ℓ ^ a * (w (Sum.inl i) * w (.inr j))) (by fun_prop) w _ (h.log i j).symm).eventually
    (eventually_log _ p)
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (t i)] with w' h
  choose y d e using h
  have := @u ⟨y, by intros; simp only [e]; ring⟩ (by simpa [dist_pi_lt_iff p])
  exact ⟨_, this.1, this.2, e⟩

theorem exists_factors {α π : Fin n → Cl} (h : ∀ i j, ‖α i * π j‖ < 1) :
    ∃ w : Fin n ⊕ Fin n → Cl, (∀ v, ‖w v‖ < 1) ∧ ∀ i j, w (.inl i) * w (.inr j) = α i * π j := by
  by_cases! z : ∀ i j, α i * π j = 0
  · exact ⟨0, by simp [z]⟩
  obtain ⟨i, j, z⟩ := z
  have key (α : Fin n → Cl) {i} (z : α i ≠ 0) : ∃ k, α k ≠ 0 ∧ ∀ i, ‖α i / α k‖ ≤ 1 :=
    (Finset.univ.exists_max_image (‖α ·‖) ⟨i, by simp⟩).imp fun k h =>
      ⟨norm_pos_iff.1 ((norm_pos_iff.2 z).trans_le (h.2 i (by simp))), fun i => by simpa using div_le_one_of_le₀ (h.2 i (by simp))⟩
  obtain ⟨i, x, a⟩ := key α (left_ne_zero_of_mul z)
  obtain ⟨j, y, b⟩ := key π (right_ne_zero_of_mul z)
  obtain ⟨s, e⟩ := IsAlgClosed.exists_eq_mul_self (α i * π j)
  have l : ‖s‖ < 1 := by have := h i j; rw [e, norm_mul] at this; nlinarith
  refine ⟨Sum.elim (α · / α i * s) (π · / π j * s), ?_, fun _ _ => by rw [Sum.elim_inl, Sum.elim_inr, mul_mul_mul_comm, ← e]; field_simp⟩
  rintro (_ | _) <;> refine (norm_mul ..).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt l)
  exacts [a _, b _]

theorem exists_under (h : z ∈ core n a) : ∃ w, (∀ v, ‖w v‖ < 1) ∧ Over a w z := by
  obtain ⟨α, π, e⟩ := z.exists_log
  obtain ⟨w, l, k⟩ := exists_factors (α := fun i => ℓ ^ a / ℓ ^ 2 * α i) (π := π) fun i j => by
    have := Roots.norm_log (x := (ℓ ^ a : ℚ_[ℓ]) • z.entry i j) (by simpa using (h i j).trans sq_lt)
    rw [Roots.smul_apply, mul_one, map_smul, e, Algebra.smul_def, map_pow, map_natCast] at this
    rw [mul_assoc, div_mul_eq_mul_div, norm_div, this, div_lt_one (norm_pos_iff.2 (by simp))]
    simpa using h i j
  exact ⟨w, l, fun i j => (h i j).le, fun i j => by have : (ℓ : Cl) ≠ 0 := by {simp}; rw [k, Shtuka.log, e]; field_simp⟩

theorem eventually_core (z : Shtuka Cl n) : ∀ᶠ a in atTop, z ∈ core n a :=
  eventually_all.2 fun i => eventually_all.2 fun j => by simpa using ((z.entry i j).tendsto_apply 1).eventually_lt_const (pow_pos (inv_pos.2 ell_gt_zero) 2)

end SteinbergForms.Local.Kummer
