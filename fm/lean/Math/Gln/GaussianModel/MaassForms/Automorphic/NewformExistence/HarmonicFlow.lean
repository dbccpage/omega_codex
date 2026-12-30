import Gln.GaussianModel.MaassForms.Automorphic.AdelicLift.SelbergKernel
import Gln.GaussianModel.MaassForms.Automorphic.SpectralGap.Main

noncomputable section
namespace Maass.Automorphic.Exists
open Adelic Lift UpperHalfPlane Filter Topology MeasureTheory Set
open scoped MatrixGroups RealInnerProductSpace

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Bool → E →L[ℝ] E} {L : ℝ} {δ : E}

def shell (P : Bool → E →L[ℝ] E) (L : ℝ) (δ : E) : ℕ → Bool → E
  | 0, _ => δ
  | n + 1, p => (L + 1) • P p (shell P L δ n !p) - shell P L δ n !p

theorem exists_flow (s : ∀ p v w, ⟪P p v, w⟫ = ⟪v, P p w⟫) (i : ∀ p v, P p (P p v) = P p v) (l : 0 < L) {N : ℕ}
    (h : ∀ n ≤ 2 * N, ∀ p, ⟪δ, shell P L δ (n + 1) p⟫ = 0) : ∃ F, ⟪δ, F⟫ = ‖δ‖ ^ 2 ∧ ∀ p f, P p f = f → ⟪f, F⟫ ≤ (√L)⁻¹ ^ N * ‖δ‖ * ‖f‖ := by
  have a m n p (k : m + n ≤ 2 * N) : ⟪shell P L δ m !p, shell P L δ (n + 1) p⟫ = 0 := by
    induction m generalizing n p with
    | zero => exact h n (by omega) p
    | succ m j =>
      rw [← j (n + 1) (!p) (by omega), shell, shell.eq_2 (n := n + 1)]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, s, Bool.not_not]
  have b n (k : n ≤ N) : (∀ p, ‖shell P L δ n p‖ = √L ^ n * ‖δ‖) ∧ ∃ F, ⟪δ, F⟫ = ‖δ‖ ^ 2 ∧ ∀ p f, P p f = f → ⟪f, F⟫ = (-L⁻¹) ^ n * ⟪f, shell P L δ n !p⟫ := by
    induction n with
    | zero => exact ⟨by simp [shell], δ, by simp [shell]⟩
    | succ n j =>
      obtain ⟨j, F, x, y⟩ := j (by omega)
      refine ⟨fun p => ?_, F + (-L⁻¹) ^ (n + 1) • (shell P L δ (n + 1) false + shell P L δ (n + 1) true),
        by simp [inner_add_right, real_inner_smul_right, h n (by omega), x], fun p f e => ?_⟩
      · have z := a n n p (by omega)
        rw [pow_succ', mul_assoc, ← j !p, ← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt l.le]
        simp only [← real_inner_self_eq_norm_sq, shell, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, s, i] at z ⊢
        linear_combination (L - 1) * z
      · have z : ⟪f, shell P L δ (n + 1) p⟫ = L * ⟪f, shell P L δ n !p⟫ := by rw [shell, inner_sub_right, real_inner_smul_right, ← s, e]; ring
        rw [inner_add_right, real_inner_smul_right, inner_add_right, y p f e, pow_succ]
        cases p <;> simp only [z, Bool.not_true, Bool.not_false] <;> field_simp <;> ring
  obtain ⟨j, F, x, y⟩ := b N le_rfl
  refine ⟨F, x, fun p f e => (le_abs_self _).trans ?_⟩
  grw [y p f e, abs_mul, abs_real_inner_le_norm, j, abs_pow, abs_neg, abs_inv, abs_of_pos l, ← Real.sqrt_div_self]
  exact le_of_eq (by ring)

end

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem exists_split : ∃ C ≥ 0, ∀ x ∈ Submodule.span ℝ {f : L2 ℓ | ∃ odd, FromVertex odd f},
    ∃ f g : L2 ℓ, FromVertex false f ∧ FromVertex true g ∧ f + g = x ∧ ‖f‖ + ‖g‖ ≤ C * ‖x‖ := by
  have q {f g : Edges ℓ → ℝ} (e : f =ᵐ[volume] g) {p} (h : FromVertex p g) : FromVertex p f := fun γ m => by
    replace e := (ae_quotient _).1 e
    filter_upwards [h γ m, e, (measurePreserving_mul_right volume γ).quasiMeasurePreserving.ae e] with g a b c
    rw [b, c, a]
  let V p : Submodule ℝ (L2 ℓ) := {
    carrier := {f | FromVertex p f}
    zero_mem' := q (Lp.coeFn_zero ..) fun _ _ => .of_forall fun _ => rfl
    add_mem' := fun a b => q (Lp.coeFn_add ..) fun γ m => EventuallyEq.add (a γ m) (b γ m)
    smul_mem' := fun c _ a => q (Lp.coeFn_smul ..) fun γ m => EventuallyEq.const_smul (a γ m) c }
  obtain ⟨θ, l, h⟩ := Adelic.Gap.gap (ℓ := ℓ)
  obtain ⟨t, a, b⟩ := exists_between (max_lt l one_pos)
  rw [max_lt_iff] at a
  have p := sub_pos.2 b
  refine ⟨√(2 / (1 - t)), by positivity, fun x m => ?_⟩
  obtain ⟨f, u, g, v, rfl⟩ := Submodule.mem_sup.1 ((Submodule.span_le (p := V false ⊔ V true)).2
    (by rintro f ⟨_ | _, h⟩; exacts [Submodule.mem_sup_left h, Submodule.mem_sup_right h]) m)
  obtain ⟨e, k⟩ := Gap.exists_ae (ℓ := ℓ) (continuous_const (y := ⨍ x, f x)) fun _ => le_rfl
  have c p : e ∈ V p := q k fun _ _ => .of_forall fun _ => rfl
  replace u := sub_mem u (c _)
  replace v := add_mem v (c _)
  refine ⟨_, _, u, v, sub_add_add_cancel .., le_of_sq_le_sq ?_ (by positivity)⟩
  specialize h _ _ u v ((integral_congr_ae ((Lp.coeFn_sub f e).trans (.sub .rfl k))).trans (integral_sub_average _ _))
  grw [a.1.le] at h
  rw [← sub_add_add_cancel f g e, mul_pow, Real.sq_sqrt (by positivity), norm_add_sq_real, div_mul_eq_mul_div, le_div_iff₀ p]
  nlinarith [(abs_le.1 h).1, mul_nonneg a.2.le (sq_nonneg (‖f - e‖ - ‖g + e‖)), sq_nonneg (‖f - e‖ - ‖g + e‖)]

def Word : ℕ → Bool → G ℓ → Prop
  | 0, _, g => g ∈ Γe ℓ
  | n + 1, p, g => ∃ i, rat (slToRationalGL (adjacentEdgeMatrix ℓ p i)) ∉ Γe ℓ ∧ Word n (!p) ((rat (slToRationalGL (adjacentEdgeMatrix ℓ p i)))⁻¹ * g)

theorem isClosed_word (n p) : IsClosed {g : G ℓ | Word n p g} := by
  induction n generalizing p with
  | zero => exact Subgroup.isClosed_of_discreteTopology (U := Γe ℓ)
  | succ n h => simp only [Word, ofPred_exists]; exact isClosed_iUnion_of_finite fun i => isClosed_const.and ((h _).preimage (continuous_const_mul _))

theorem Word.mul {n p} {g u v : G ℓ} (h : Word n p g) (a : u ∈ Γe ℓ) (b : v ∈ Γe ℓ) : Word n p (u * g * v) := by
  induction n generalizing p g u with
  | zero => exact mul_mem (mul_mem a h) b
  | succ n k =>
    obtain ⟨i, z, h⟩ := h
    obtain ⟨j, m, -⟩ := existsUnique_adjacentEdgeMatrix (mul_mem (Γe_le p a) (Operators.rat_adjacentEdgeMatrix_mem p i))
    exact ⟨j, fun c => z ((mul_mem_cancel_left a).1 ((mul_mem_cancel_left (inv_mem c)).1 m)), by simpa [mul_assoc] using k h m⟩

theorem Word.grows {n p} {g : G ℓ} (h : Word n p g) : ∃ (γ : SL(2, ℚ)) (j : Fin 2), (rat (slToRationalGL γ))⁻¹ * g ∈ Γe ℓ ∧
    let x := ‖(γ 0 j : ℚ_[ℓ])‖; let y := ‖(γ 1 j : ℚ_[ℓ])‖
    if p then y < x ∧ 1 ≤ x ∧ (1 ≤ n → 1 < x) else x ≤ y ∧ 1 ≤ y ∧ (2 ≤ n → 1 < y) := by
  induction n generalizing p g with
  | zero => exact ⟨1, if p then 0 else 1, by simpa [Word] using h, by cases p <;> simp⟩
  | succ n k =>
    obtain ⟨i, z, h⟩ := h
    obtain ⟨γ, j, m, k⟩ := k h
    refine ⟨adjacentEdgeMatrix ℓ p i * γ, j, by simpa [mul_assoc] using m, ?_⟩
    have s := adjacentEdgeMatrix_mem (ℓ := ℓ) p i
    have u {a x : ℚ_[ℓ]} (l : ‖a‖ ≤ 1) : ‖a * x‖ ≤ ‖x‖ := by grw [norm_mul, l, one_mul]
    have o : 1 < (ℓ : ℝ) := mod_cast Nat.Prime.one_lt Fact.out
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, Rat.cast_add, Rat.cast_mul]
    generalize adjacentEdgeMatrix ℓ p i = σ, (γ 0 j : ℚ_[ℓ]) = x, (γ 1 j : ℚ_[ℓ]) = y at *
    cases p <;> [rw [rat_mem_Γe_even s] at z; rw [rat_mem_Γe_odd s] at z] <;> obtain ⟨a, b, c, d⟩ := s <;> simp [-Padic.eq_padicNorm] at a b c d z k ⊢
    · have e : ‖σ 1 0 * x‖ = ‖x‖ := by rw [norm_mul, c.antisymm z, one_mul]
      have l := (u (x := y) d).trans_lt k.1
      rw [Padic.add_eq_max_of_ne (q := (σ 1 0 : ℚ_[ℓ]) * x) (e ▸ l.ne'), e, max_eq_left l.le]
      exact ⟨(Padic.nonarchimedean _ _).trans (max_le (u a) ((u b).trans k.1.le)), k.2⟩
    · have e : ‖y‖ < ‖σ 0 1 * y‖ := by rw [norm_mul]; exact lt_mul_left (by linarith) (o.trans_le ((one_le_inv_mul₀ (by positivity)).1 z))
      have l := ((u a).trans k.1).trans_lt e
      rw [Padic.add_eq_max_of_ne l.ne, max_eq_right l.le]
      exact ⟨((Padic.nonarchimedean _ _).trans (max_le ((u (by nlinarith)).trans k.1) (u d))).trans_lt e, by linarith, by linarith⟩

theorem Word.ne_one {n p} {g : G ℓ} (h : Word (n + 1) p g) : g ∈ Γ ℓ ∧ g ≠ 1 := by
  obtain ⟨γ, j, m, k⟩ := h.grows
  refine ⟨(mul_mem_cancel_left (inv_mem (show rat (slToRationalGL γ) ∈ Γ ℓ from ⟨_, rfl⟩))).1 (Subgroup.map_le_range _ _ m), ?_⟩
  rintro rfl
  obtain _ | n := n
  · simp [Word] at h
  obtain ⟨a, b, c, d⟩ := rat_mem_Γv.1 (Γe_le false (by simpa using m))
  cases p <;> fin_cases j <;> simp [-Padic.eq_padicNorm] at a b c d k <;> linarith

theorem exists_generic : ∃ z : ℍ, ∀ g ∈ part ℓ 1, g ∈ Γ ℓ → g • z = z → g = 1 := by
  refine ⟨⟨√(√2) * .I, by simp⟩, ?_⟩
  rintro _ ⟨r, _, ⟨u, -, rfl⟩, e⟩ ⟨γ, rfl⟩ h
  obtain ⟨δ, q⟩ := rat_mem_range.1 ⟨_, (real_mul_fin r u).symm.trans e⟩
  rw [q, rat_slToRationalGL, mul_smul, fin_smul, Lift.real_smul, UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply] at h
  rw [div_eq_iff fun z => by rw [z] at h; simp at h] at h
  simp [Complex.ext_iff] at h
  have b : δ 1 0 * √2 = (-δ 0 1 : ℚ) := by push_cast; linear_combination h.1 - δ 1 0 * Real.mul_self_sqrt (Real.sqrt_nonneg 2)
  have c : δ 1 0 = 0 := by_contra fun z => (irrational_sqrt_two.ratCast_mul z).ne_rat _ b
  have a : (δ 0 0 : ℝ) = δ 1 1 := mul_right_cancel₀ (by positivity) (h.2.trans (mul_comm ..))
  simp [c] at a b
  exact q.trans (rat_eq_one.2 ⟨δ 0 0, Matrix.ext (by simp [a, b, c])⟩)

theorem exists_bump (N : ℕ) : ∃ f : Edges ℓ → ℝ, Continuous f ∧ (∀ x, ‖f x‖ ≤ 1) ∧ f ≠ 0 ∧ (∀ u ∈ part ℓ 1, u • I = I → ∀ x, f (u • x) = f x) ∧
    ∀ n ≤ N, ∀ p (g γ : G ℓ), Word (n + 1) p γ → f ↑(g * γ) ≠ 0 → f g = 0 := by
  let C := MulAction.stabilizer (G ℓ) I ⊓ part ℓ 1
  have c : IsCompact (C : Set (G ℓ)) := isCompact_part (Nat.Prime.not_dvd_one Fact.out) isCompact_singleton
  obtain ⟨z, h⟩ := exists_generic (ℓ := ℓ)
  have k := c.image (continuous_mul_const (real z.toSL2R⁻¹))
  obtain ⟨A, B, a, b, x, y, l⟩ := generalized_tube_lemma k k (((finite_le_nat N).isClosed_biUnion fun n _ =>
    isClosed_iUnion_of_finite (isClosed_word (n + 1))).isOpen_compl.preimage (continuous_fst.inv.mul continuous_snd)) (by
      rintro ⟨_, _⟩ ⟨⟨u, a, rfl⟩, v, b, rfl⟩ m
      simp only [mem_iUnion] at m
      obtain ⟨n, -, p, m⟩ := m
      refine (Word.ne_one m).2 (h _ (mul_mem (inv_mem (mul_mem a.2 (real_mem _))) (mul_mem b.2 (real_mem _))) (Word.ne_one m).1 ?_)
      simp only [Pi.mul_apply, Pi.inv_apply, mul_smul, inv_smul_eq_iff, Lift.real_smul, inv_smul_eq_iff.2 z.toSL2R_smul_I.symm]
      exact Eq.trans b.1 (Eq.symm a.1))
  obtain ⟨χ, s, t, r⟩ := exists_continuous_zero_one_of_isCompact' (X := Edges ℓ) (k.image QuotientGroup.continuous_mk)
    (QuotientGroup.isOpenMap_coe _ (a.inter b)).isClosed_compl (disjoint_compl_right_iff_subset.2 (image_mono (subset_inter x y)))
  have m x : 0 ≤ ⨅ u : C, χ (u.1 • x) ∧ ⨅ u : C, χ (u.1 • x) ≤ χ x :=
    ⟨le_ciInf fun _ => (r _).1, ciInf_le_of_le ⟨0, forall_mem_range.2 fun _ => (r _).1⟩ 1 (by simp)⟩
  have o x (n : ⨅ u : C, χ (u.1 • x) ≠ 0) : x ∈ (↑) '' (A ∩ B) := by_contra fun k => n (((m x).2.trans (s k).le).antisymm (m x).1)
  refine ⟨fun x => ⨅ u : C, χ (u.1 • x), ?_, fun x => (abs_of_nonneg (m x).1).trans_le ((m x).2.trans (r x).2), fun e => ?_,
    fun u a b x => ?_, fun n d p g γ w e => by_contra fun z => ?_⟩
  · simpa only [sInf_image'] using! c.continuous_sInf (f := fun x u => χ (u • x)) (χ.continuous.comp (continuous_snd.smul continuous_fst))
  · have j (u : C) : χ ↑(u * real (ℓ := ℓ) z.toSL2R⁻¹) = 1 := t ⟨_, ⟨u, u.2, rfl⟩, rfl⟩
    simpa [-map_inv, j] using congrFun e (real (ℓ := ℓ) z.toSL2R⁻¹)
  · simp only [← mul_smul]; exact (Equiv.mulRight (⟨u, b, a⟩ : C)).iInf_comp (g := fun u : C => χ (u.1 • x))
  obtain ⟨u, a, i⟩ := o _ z
  obtain ⟨v, b, j⟩ := o _ e
  refine l (a := (u, v)) ⟨a.1, b.2⟩ (mem_iUnion₂.2 ⟨n, d, mem_iUnion.2 ⟨p, ?_⟩⟩)
  simpa [mul_assoc] using w.mul (QuotientGroup.eq.1 i) (QuotientGroup.eq.1 j.symm)

theorem exists_spherical : ∃ v : H ℓ, v ≠ 0 ∧ ∀ u ∈ part ℓ 1, u • I = I → rep u v = v := by
  obtain ⟨C, p, h⟩ := exists_split (ℓ := ℓ)
  have o : 1 < (ℓ : ℝ) := mod_cast Nat.Prime.one_lt Fact.out
  obtain ⟨N, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (√ℓ)⁻¹) (by positivity) (inv_lt_one_of_one_lt₀ (Real.lt_sqrt_of_sq_lt (by linarith)))).mul_const C).eventually_lt_const
    (u := 1) (by simp)).exists
  obtain ⟨f, c, b, z, i, s⟩ := exists_bump (ℓ := ℓ) (2 * N)
  obtain ⟨δ, e⟩ := Gap.exists_ae c b
  have k n p : ∃ F, Gap.Represents 1 (shell Gap.proj ℓ δ n p) F ∧ ∀ g : G ℓ, (∀ γ : G ℓ, Word n p γ → f ↑(g * γ) = 0) → F g = 0 := by
    induction n generalizing p with
    | zero => exact ⟨f, ⟨e, c, ⟨1, b⟩, fun u m g => i u (level_le (V_le_U m)) (level_smul (V_le_U m) _) g⟩, fun g h => by simpa using h 1 (Γe ℓ).one_mem⟩
    | succ n k =>
      obtain ⟨F, r, k⟩ := k !p
      have t := r.step p
      refine ⟨(ℓ + 1 : ℝ) • Gap.step p F - F, ⟨(Lp.coeFn_sub ..).trans (((Lp.coeFn_smul ..).trans (t.1.const_smul _)).sub r.1), (t.2.const_smul _).sub r.2,
        ⟨_, fun x => norm_sub_le_of_le (norm_mul_le_of_le le_rfl (t.3.choose_spec x)) (r.3.choose_spec x)⟩, fun u m g => by simp [r.4 u m, t.4 u m]⟩, fun g h => ?_⟩
      obtain ⟨j, a, u⟩ := existsUnique_adjacentEdgeMatrix (ℓ := ℓ) (odd := p) (one_mem _)
      simp only [mul_one, inv_mem_iff] at a u
      rw [Pi.sub_apply, Pi.smul_apply, Gap.step_mk, smul_eq_mul, mul_inv_cancel_left₀ (by positivity), Operators.around,
        Fintype.sum_eq_single j fun i n => k _ fun γ w => mul_assoc g _ γ ▸ h _ ⟨i, mt (u i) n, by simpa⟩, QuotientGroup.mk_mul_of_mem _ a, sub_self]
  obtain ⟨F, x, y⟩ := exists_flow (δ := δ) (N := N) Gap.inner_proj (by simp) (one_pos.trans o) fun n d p => by
    obtain ⟨F, r, k⟩ := k (n + 1) p
    refine integral_eq_zero_of_ae ((e.and r.1).mono (QuotientGroup.mk_surjective.forall.2 fun g a => ?_))
    simpa [a] using or_iff_not_imp_right.2 fun z => k g fun γ w => not_imp_comm.1 (s n d p g γ w) z
  let J := (H.toLp (ℓ := ℓ)).toContinuousLinearMap
  refine ⟨J.adjoint δ, fun n => z ((c.ae_eq_iff_eq volume continuous_const).1 (e.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 ?_))), fun u a b => ext_inner_right ℝ fun w => ?_⟩
  · have m : δ ∈ (Adelic.harmonic ℓ)ᗮ := fun v m => by
      obtain ⟨v, rfl⟩ := H.range_toLp.ge m
      exact (J.adjoint_inner_right v δ).symm.trans (by rw [n, inner_zero_right])
    rw [Adelic.harmonic, Submodule.orthogonal_orthogonal_eq_closure] at m
    have q : ⟪δ, F⟫ ≤ (√ℓ)⁻¹ ^ N * ‖δ‖ * (C * ‖δ‖) := closure_minimal (t := {v | ⟪v, F⟫ ≤ (√ℓ)⁻¹ ^ N * ‖δ‖ * (C * ‖v‖)}) (fun v m => by
      obtain ⟨f, g, a, b, rfl, l⟩ := h v m
      grw [mem_ofPred_eq, ← l, inner_add_left, y _ _ (Gap.proj_eq a), y _ _ (Gap.proj_eq b), mul_add]) (isClosed_le (by fun_prop) (by fun_prop)) m
    by_contra z
    nlinarith [mul_pos (sub_pos.2 l) (pow_pos (norm_pos_iff.2 z) 2)]
  · rw [← (rep u).adjoint_inner_right, adjoint_rep, J.adjoint_inner_left, J.adjoint_inner_left]
    exact (integral_congr_ae ((rep_ae u⁻¹ w).and (e.and ((measurePreserving_smul u volume).quasiMeasurePreserving.ae e)) |>.mono fun x h => by
      simp [J, h, i u a b])).trans (integral_smul_eq_self (g := u) _)

end Maass.Automorphic.Exists
