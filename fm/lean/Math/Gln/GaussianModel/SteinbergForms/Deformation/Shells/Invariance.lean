import Gln.GaussianModel.SteinbergForms.Deformation.Shells.TubeEquations

noncomputable section

namespace SteinbergForms.Deform.Shell.Dieudonne

open Abelian SteinbergRankThree.Half Filter IsUltrametricDist Topology Matrix
open scoped NNReal Matrix.Norms.Elementwise

variable [Datum] {ι : Type} [Fintype ι] (S : Dieudonne ι) {ε : ℝ≥0} {R : ℕ} {h : LocalGL₂}

theorem rest_lift (γ : Γ) (j : ℕ) : ∀ᶠ k in atTop, ∀ ψ, S.Acts (S.elt ^ j • γ.1.1) ψ → ∀ x, ‖x‖₊ < 1 → S.Rest (k + j) x → S.Rest k (ψ.ev x) := by
  filter_upwards [eventually_ge_atTop 3, S.mat_ev (S.elt ^ j • γ.1.1) (lev_pos (v := cyclo))] with k t h ψ a _
  refine S.rest_ev (S.acts_int a) t fun x l r b e => ?_
  rw [← sub_add_cancel (S.emb b) (S.col b), S.val_rest ((S.acts_int a).ev_lt l) e, le_congr (h ψ a x l ..), act_smul, Matrix.mul_apply]
  refine nnnorm_sum_le_of_forall_le fun c _ => ?_
  obtain ⟨d, u, v, w⟩ := S.exists_eq (p := S.pr b) (j := S.emb b - S.col b + c) c (by simp [show S.kind _ = _ from e, InType, stair])
  have := r.val_le l (by omega) (b := d) ((congrArg S.kind u).trans e)
  rw [u, v, w, S.val_rest l e] at this
  refine le_trans (le_of_eq ?_) (mul_le_of_le_of_le_one this (S.act_le e (S.emb b - S.col b) γ c (S.col b)))
  simp only [← nnnorm_mul, mat, of_apply, Matrix.smul_apply, smul_eq_mul, map_pow, ← S.π_eq]; ring_nf

theorem rest_iff (γ : Γ) (j : ℕ) : ∀ᶠ k in atTop, ∀ ψ, S.Acts (S.elt ^ j • γ.1.1) ψ → ∀ x, ‖x‖₊ < 1 → (S.Rest k (ψ.ev x) ↔ S.Rest (k + j) x) := by
  obtain ⟨i, χ, b⟩ := S.exists_lift γ⁻¹
  obtain ⟨r, o, N⟩ := S.acts_near
  filter_upwards [eventually_ge_atTop i, S.rest_lift γ j, (tendsto_sub_atTop_nat i).eventually ((S.rest_lift γ⁻¹ i).and (S.eventually_rest_iff o))]
    with k t h ⟨u, v⟩ ψ a x l
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' t
  rw [Nat.add_sub_cancel] at u v
  have c : S.Acts (S.elt ^ (i + j) • 1) (χ.comp ψ) := by simpa [smul_smul, pow_add] using S.acts_mul a b
  refine ⟨fun y => add_assoc k i j ▸ (v _ x _ fun d => ?_).1 (u χ b _ ((S.acts_int a).ev_lt l) y), h ψ a x l⟩
  rw [← (S.acts_int a).ev_comp (S.acts_int b) l, ← ev_sub_pow (S.acts_int c) l]; exact (N _ _ c d).ev_le l.le

def mix (γ : Γ) : Matrix ι ι Cl := S.blocks fun p r => if S.kind p = none then S.act p r γ.1.1 else 1

theorem eventually_mix : ∀ᶠ 𝕜 : Coef in atTop, ∀ γ b c, S.mix γ b c ∈ 𝕜.int := by
  have : FiniteDimensional ℚ D' := .trans ℚ F D'
  let e := Module.finBasis ℚ D'
  have : ∀ᶠ 𝕜 : Coef in atTop, ∀ p r i j k, S.act p r (e i) j k ∈ 𝕜 := by simp only [eventually_all, Coef.eventually_mem, implies_true]
  filter_upwards [this] with 𝕜 h γ b c
  rw [mix, S.blocks_apply]; split_ifs with _ o
  · refine ⟨?_, S.act_le o ..⟩
    rw [← e.sum_repr γ.1.1, map_sum, Matrix.sum_apply]; exact sum_mem fun i _ => by rw [map_rat_smul]; exact SubfieldClass.qsmul_mem _ _ (h ..)
  · exact (filt_int 𝕜 none ..).1
  · simp

variable [DecidableEq ι]

theorem mix_lam (γ) {b} (h : S.block b ≠ none) (c) : S.mix γ b c = (1 : Matrix ι ι Cl) b c := S.blocks_scalar 1 (fun _ _ => by rw [ite_eq_right h]; rfl) c

@[simp] theorem mix_one : S.mix 1 = 1 := by ext; exact S.blocks_scalar 1 (by simp [Matrix.one_apply]) _

theorem mix_inv_mul (γ) : S.mix γ⁻¹ * S.mix γ = 1 := by
  ext b c; rw [Matrix.mul_apply]
  by_cases o : S.kind (S.pr b) = none
  swap; · simp [S.mix_lam _ o, Matrix.one_apply]
  rw [← S.mix_one]; simp only [mix, S.blocks_apply]
  by_cases e : S.pr c = S.pr b ∧ S.col c = S.col b
  · rw [ite_eq_left e, ite_eq_left o, ite_eq_left o, ← mul_inv_cancel γ, Subgroup.coe_mul, Units.val_mul, map_mul, Matrix.mul_apply]
    exact S.sum_eq (p := S.pr b) (r := S.col b) (fun d => by by_cases f : S.pr d = S.pr b ∧ S.col d = S.col b <;> simp [f, e, o, mul_comm]) (by simp [o, InType, stair])
  · rw [ite_eq_right e]; exact Finset.sum_eq_zero fun d _ => by by_cases f : S.pr d = S.pr b ∧ S.col d = S.col b <;> simp [f, e]

omit [DecidableEq ι] in
theorem mix_le (γ) {v : ι → Cl} {ρ : Option (Fin 2) → ℝ≥0} (h : ∀ b, ‖v b‖₊ ≤ ρ (S.block b)) (b) : ‖(S.mix γ *ᵥ v) b‖₊ ≤ ρ (S.block b) := by
  obtain ⟨𝕜, m⟩ := S.eventually_mix.exists
  rw [mulVec, dotProduct]; refine nnnorm_sum_le_of_forall_le fun c _ => ?_
  by_cases e : S.block b = S.block c
  · rw [nnnorm_mul, e]; exact mul_le_of_le_one_of_le (m γ b c).2 (h c)
  · simp [mix, S.blocks_eq_zero _ e]

theorem carries (γ : Γ) (j) (f : IsFrame R h) (p : 0 < ε) : ∀ᶠ k in atTop, ∀ ψ, S.Acts (S.elt ^ j • γ.1.1) ψ → ∀ z ∈ region (Fin 2 → Hs m) R,
    S.equations.Carries ψ (S.mix γ) (unitMat γ.1 * h) h z R j k ε := by
  obtain ⟨C, c⟩ := S.pull_Y (S.elt ^ j • γ.1.1)
  obtain ⟨K, l⟩ := Finite.exists_le (‖frame · h‖₊)
  filter_upwards [S.rest_iff γ j, S.eventually_π_le (K * ℓ ^ R * C) p, S.mat_ev (S.elt ^ j • γ.1.1) (B := lev (3 * R + 5) / (K + 1)) (by simp)]
    with k rest s near ψ a z r
  have r' := mem_region_pi.1 r
  have I := S.acts_int a
  have E (b) : GaussLe 1 ε (ψ.pull (S.equations.eqn k h z b) - ∑ c, S.mix γ b c • S.equations.eqn (k + j) (unitMat γ.1 * h) z c) := by
    have : frame (S.block b) (unitMat γ.1 * h) * filt z (S.block b) * (if S.kind (S.pr b) = none then S.act (S.pr b) (S.col b) γ.1.1 else 1) =
        S.act (S.pr b) (S.col b) γ.1.1 * (frame (S.block b) h * filt z (S.block b)) := by
      obtain o | ⟨i, o⟩ := (S.kind (S.pr b)).eq_none_or_eq_some
      · simp [Formal.block, o, frame, filt]
      · simp [Formal.block, S.kind_eq.1 o, frame, twist_unitMat, mul_assoc]
    rw [mix, sum_blocks, this, eqn_eq]
    convert ((comb_near (c ψ a (S.pr b) (S.col b)) (frame (S.block b) h * filt z (S.block b)) (S.emb b)).smul (S.π (S.pr b) ^ k)).mono le_rfl
      (le_trans ?_ (s (S.pr b))) using 1
    · rw [smul_sub, comb_comb, ← map_smul, ← ser_apply, ← ser_apply, act_smul, smul_mul_assoc, map_smul]
      simp only [ser_apply, map_pow, ← S.π_eq, smul_smul, pow_add, mul_comm]
    gcongr; refine nnnorm_mul_le (l _) ?_
    obtain _ | i := S.block b
    exacts [nnnorm_le_iff.2 fun _ _ => (filt_int ⊥ none ..).1.2.trans (one_le_pow₀ one_lt_ell.le), (hodge_le ..).trans (mem_region_iff_height.1 (r' i))]
  refine ⟨E, fun {ρ} m x o => Iff.and ?_ ?_⟩
  · rw [mem_inner, mem_inner]; refine .and (iff_of_true (I.ev_lt o) o) (.and (rest ψ a x o) (forall_congr' fun i => ?_))
    obtain ⟨g, b, A⟩ := exists_adapted (z i) (h i)
    rw [Pi.mul_apply, map_mul (twist i), twist_unitMat, ← Γ.toGL_toSL, Units.val_mul, det_mul, SpecialLinearGroup.coe_GL_coe_matrix, (Γ.toSL γ i).2,
      one_mul, A.inBall_iff, A.inBall_iff]
    refine A.box_congr (r' i) (f i) ?_
    rw [← mul_assoc, ← sub_mul, ← div_mul_cancel₀ (lev _) (b := K + 1) (by simp)]
    refine nnnorm_mul_le (nnnorm_le_iff.2 fun u v => le_trans (le_of_eq ?_) (near ψ a x o (S.lam i) u v)) (le_add_right (l (some i)))
    rw [act_smul, act_lam, mul_smul_comm, ← smul_mul_assoc, Matrix.sub_apply]
    refine congrArg (fun Y : Mat Cl => ‖_ - (Y * baseChangeMatrixHom i γ.1.1) u v‖₊) ?_
    ext; simp only [mat, of_apply, Matrix.smul_apply, smul_eq_mul, map_pow, ← S.π_eq]; ring
  have A (k h b) : S.equations.eqn k h z b ∈ analytic ι := S.eqn_eq .. ▸ S.ser_mem ..
  refine .trans (forall_congr' fun b => le_congr (le_trans (le_of_eq ?_) (((E b).ev_le o.le).trans (m _).1)))
    ⟨fun l => by simpa only [mulVec_mulVec, mix_inv_mul, one_mulVec] using S.mix_le γ⁻¹ l, S.mix_le γ⟩
  rw [ev_sub (I.pull_mem (A ..)) (sum_mem fun _ _ => Subalgebra.smul_mem _ (A ..) _) o, ev_sum (fun _ _ => Subalgebra.smul_mem _ (A ..) _) o, I.ev_pull (A ..) o]
  simp only [ev_smul, mulVec, dotProduct]

theorem carries_iterate (f : IsFrame R h) (p : 0 < ε) : ∀ᶠ k in atTop, ∀ j, ∀ z ∈ region (Fin 2 → Hs m) R, S.equations.Carries (S.φ.iterate j) 1 h h z R j k ε := by
  obtain ⟨K, c⟩ := eventually_atTop.1 (S.carries 1 1 f p)
  filter_upwards [eventually_ge_atTop K] with k l j z r
  have e (b) (v : ι → MvPowerSeries ι Cl) : ∑ c, (1 : Matrix ι ι Cl) b c • v c = v b := by simp [Matrix.one_apply]
  induction j generalizing k with
  | zero => exact ⟨fun b => by simpa [e, Germ.iterate] using .zero, fun _ x o => by rw [S.isInt.ev_iterate o]; rfl⟩
  | succ j a =>
    replace c : S.equations.Carries S.φ 1 h h z R 1 k ε := by simpa [Germ.iterate] using c k l _ (S.acts_iterate 1) z r
    specialize a (k + 1) (by omega)
    have I := S.isInt.iterate j
    rw [show S.φ.iterate (j + 1) = S.φ.comp (S.φ.iterate j) from Function.iterate_succ_apply' ..]
    refine ⟨fun b => ?_, fun m x o => by rw [I.ev_comp S.isInt o, c.tube m _ (I.ev_lt o), a.tube m x o, add_right_comm, add_assoc]⟩
    simpa only [e, map_sub, sub_add_sub_cancel, Germ.comp_pull, add_assoc k, add_comm 1 j] using (I.gaussLe_pull le_rfl (c.eqn b)).add (a.eqn b)

end SteinbergForms.Deform.Shell.Dieudonne
