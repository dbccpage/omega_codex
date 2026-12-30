import Gln.GaussianModel.SteinbergForms.Deformation.Shells.FormalGroupTubes
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Deformation.NormUnits

noncomputable section

namespace SteinbergForms.Deform.Shell.Dieudonne
open Abelian SteinbergRankThree.Half Filter IsUltrametricDist Topology Matrix
open scoped NNReal Matrix.Norms.Elementwise

variable [Datum] {ι : Type} [Fintype ι] (S : Dieudonne ι) {ε : ℝ≥0} {R : ℕ} {h : LocalGL₂}

def HasLifts : Prop := ∀ d : ellUnits, ∃ (j : ℕ) (ψ : _), S.Acts (S.elt ^ j • d.1.1) ψ

theorem ρ_le' {p} (h : S.kind p = none) (k) (γ : ellUnits) (j c) : ‖S.ρ p k γ.1.1 j c‖₊ ≤ 1 := by
  have r (i) : (chr (S.base p) (idx k)).comp (algebraMap F M) ≠ (algebraMap ℚ_[ℓ] Cl).comp (embL i) := fun e => by
    simp [S.base_eq.1 fun a => (chr_algebraMap ..).symm.trans (RingHom.congr_fun e a)] at h
  obtain ⟨e, -, E, N⟩ := S.exists_scaling p k 0 (σ := (chr (S.base p) (idx k)).mapMatrix.comp matM.toRingHom) (by simp [matM_ofM, chr_apply (chr _ _)]) Cyclic.gen 1
    fun c => by
      have := norm_param_rest r
      rw [← coe_nnnorm, ← coe_nnnorm, NNReal.coe_inj] at this
      have e : c + 1 = 0 ↔ c = .last m := by rw [← Fin.last_add_one, add_left_inj]
      by_cases l : c = .last m <;> simp_all [wrap, Cyclic.matM_gen, dim]
  have := congr(‖$(E γ.1.1 j c)‖₊)
  simp only [nnnorm_mul, N, h, stair] at this
  refine le_trans (b := ‖chr (S.base p) (idx k) (matM γ.1.1 j c)‖₊) ?_ (ellUnits.norm_matM r γ j c); simpa using this.le

theorem act_le' {p} (h : S.kind p = none) (k) (γ : ellUnits) (j c) : ‖S.act p k γ.1.1 j c‖₊ ≤ 1 := by
  rw [act_apply, P, (S.exists_rows p k).choose_spec.1 h]; simpa using S.ρ_le' h _ γ j c

theorem rest_lift' (γ : ellUnits) (j : ℕ) : ∀ᶠ k in atTop, ∀ ψ, S.Acts (S.elt ^ j • γ.1.1) ψ → ∀ x, ‖x‖₊ < 1 → S.Rest (k + j) x → S.Rest k (ψ.ev x) := by
  filter_upwards [eventually_ge_atTop 3, S.mat_ev (S.elt ^ j • γ.1.1) (lev_pos (v := cyclo))] with k t h ψ a _
  refine S.rest_ev (S.acts_int a) t fun x l r b e => ?_
  rw [← sub_add_cancel (S.emb b) (S.col b), S.val_rest ((S.acts_int a).ev_lt l) e, le_congr (h ψ a x l ..), act_smul, Matrix.mul_apply]
  refine nnnorm_sum_le_of_forall_le fun c _ => ?_
  obtain ⟨d, u, v, w⟩ := S.exists_eq (p := S.pr b) (j := S.emb b - S.col b + c) c (by simp [show S.kind _ = _ from e, InType, stair])
  have := r.val_le l (by omega) (b := d) ((congrArg S.kind u).trans e)
  rw [u, v, w, S.val_rest l e] at this
  refine le_trans (le_of_eq ?_) (mul_le_of_le_of_le_one this (S.act_le' e (S.emb b - S.col b) γ c (S.col b)))
  simp only [← nnnorm_mul, mat, of_apply, Matrix.smul_apply, smul_eq_mul, map_pow, ← S.π_eq]; ring_nf

theorem rest_iff' (H : S.HasLifts) (γ : ellUnits) (j : ℕ) : ∀ᶠ k in atTop, ∀ ψ, S.Acts (S.elt ^ j • γ.1.1) ψ → ∀ x, ‖x‖₊ < 1 → (S.Rest k (ψ.ev x) ↔ S.Rest (k + j) x) := by
  obtain ⟨i, χ, b⟩ := H γ⁻¹
  obtain ⟨r, o, N⟩ := S.acts_near
  filter_upwards [eventually_ge_atTop i, S.rest_lift' γ j, (tendsto_sub_atTop_nat i).eventually ((S.rest_lift' γ⁻¹ i).and (S.eventually_rest_iff o))]
    with k t h ⟨u, v⟩ ψ a x l
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' t
  rw [Nat.add_sub_cancel] at u v
  have c : S.Acts (S.elt ^ (i + j) • 1) (χ.comp ψ) := by simpa [smul_smul, pow_add] using S.acts_mul a b
  refine ⟨fun y => add_assoc k i j ▸ (v _ x _ fun d => ?_).1 (u χ b _ ((S.acts_int a).ev_lt l) y), h ψ a x l⟩
  rw [← (S.acts_int a).ev_comp (S.acts_int b) l, ← ev_sub_pow (S.acts_int c) l]; exact (N _ _ c d).ev_le l.le

def mix' (γ : ellUnits) : Matrix ι ι Cl := S.blocks fun p r => if S.kind p = none then S.act p r γ.1.1 else 1

theorem eventually_mix' : ∀ᶠ 𝕜 : Coef in atTop, ∀ γ b c, S.mix' γ b c ∈ 𝕜.int := by
  have : FiniteDimensional ℚ D' := .trans ℚ F D'
  let e := Module.finBasis ℚ D'
  have : ∀ᶠ 𝕜 : Coef in atTop, ∀ p r i j k, S.act p r (e i) j k ∈ 𝕜 := by simp only [eventually_all, Coef.eventually_mem, implies_true]
  filter_upwards [this] with 𝕜 h γ b c
  rw [mix', S.blocks_apply]; split_ifs with _ o
  · refine ⟨?_, S.act_le' o ..⟩
    rw [← e.sum_repr γ.1.1, map_sum, Matrix.sum_apply]; exact sum_mem fun i _ => by rw [map_rat_smul]; exact SubfieldClass.qsmul_mem _ _ (h ..)
  · exact (filt_int 𝕜 none ..).1
  · simp

theorem mix_le' (γ) {v : ι → Cl} {ρ : Option (Fin 2) → ℝ≥0} (h : ∀ b, ‖v b‖₊ ≤ ρ (S.block b)) (b) : ‖(S.mix' γ *ᵥ v) b‖₊ ≤ ρ (S.block b) := by
  obtain ⟨𝕜, m⟩ := S.eventually_mix'.exists
  rw [mulVec, dotProduct]; refine nnnorm_sum_le_of_forall_le fun c _ => ?_
  by_cases e : S.block b = S.block c
  · rw [nnnorm_mul, e]; exact mul_le_of_le_one_of_le (m γ b c).2 (h c)
  · simp [mix', S.blocks_eq_zero _ e]

variable [DecidableEq ι]

theorem mix_lam' (γ) {b} (h : S.block b ≠ none) (c) : S.mix' γ b c = (1 : Matrix ι ι Cl) b c := S.blocks_scalar 1 (fun _ _ => by rw [ite_eq_right h]; rfl) c

@[simp] theorem mix_one' : S.mix' 1 = 1 := by ext; exact S.blocks_scalar 1 (by simp [Matrix.one_apply]) _

theorem mix_inv_mul' (γ) : S.mix' γ⁻¹ * S.mix' γ = 1 := by
  ext b c; rw [Matrix.mul_apply]
  by_cases o : S.kind (S.pr b) = none
  swap; · simp [S.mix_lam' _ o, Matrix.one_apply]
  rw [← S.mix_one']; simp only [mix', S.blocks_apply]
  by_cases e : S.pr c = S.pr b ∧ S.col c = S.col b
  · rw [ite_eq_left e, ite_eq_left o, ite_eq_left o, ← mul_inv_cancel γ, Subgroup.coe_mul, Units.val_mul, map_mul, Matrix.mul_apply]
    exact S.sum_eq (p := S.pr b) (r := S.col b) (fun d => by by_cases f : S.pr d = S.pr b ∧ S.col d = S.col b <;> simp [f, e, o, mul_comm]) (by simp [o, InType, stair])
  · rw [ite_eq_right e]; exact Finset.sum_eq_zero fun d _ => by by_cases f : S.pr d = S.pr b ∧ S.col d = S.col b <;> simp [f, e]

theorem carries' (H : S.HasLifts) (γ : ellUnits) (j) (f : IsFrame R h) (p : 0 < ε) : ∀ᶠ k in atTop, ∀ ψ, S.Acts (S.elt ^ j • γ.1.1) ψ → ∀ z ∈ region (Fin 2 → Hs m) R,
    S.equations.Carries ψ (S.mix' γ) (unitMat γ.1 * h) h z R j k ε := by
  obtain ⟨C, c⟩ := S.pull_Y (S.elt ^ j • γ.1.1)
  obtain ⟨K, l⟩ := Finite.exists_le (‖frame · h‖₊)
  filter_upwards [S.rest_iff' H γ j, S.eventually_π_le (K * ℓ ^ R * C) p, S.mat_ev (S.elt ^ j • γ.1.1) (B := lev (3 * R + 5) / (K + 1)) (by simp)]
    with k rest s near ψ a z r
  have r' := mem_region_pi.1 r
  have I := S.acts_int a
  have E (b) : GaussLe 1 ε (ψ.pull (S.equations.eqn k h z b) - ∑ c, S.mix' γ b c • S.equations.eqn (k + j) (unitMat γ.1 * h) z c) := by
    have : frame (S.block b) (unitMat γ.1 * h) * filt z (S.block b) * (if S.kind (S.pr b) = none then S.act (S.pr b) (S.col b) γ.1.1 else 1) =
        S.act (S.pr b) (S.col b) γ.1.1 * (frame (S.block b) h * filt z (S.block b)) := by
      obtain o | ⟨i, o⟩ := (S.kind (S.pr b)).eq_none_or_eq_some
      · simp [Formal.block, o, frame, filt]
      · simp [Formal.block, S.kind_eq.1 o, frame, twist_unitMat, mul_assoc]
    rw [mix', sum_blocks, this, eqn_eq]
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
    rw [Pi.mul_apply, map_mul (twist i), twist_unitMat, Units.val_mul, det_mul, nnnorm_mul, ellUnits.norm_det,
      one_mul, A.inBall_iff, A.inBall_iff]
    refine A.box_congr (r' i) (f i) ?_
    rw [← mul_assoc, ← sub_mul, ← div_mul_cancel₀ (lev _) (b := K + 1) (by simp)]
    refine nnnorm_mul_le (nnnorm_le_iff.2 fun u v => le_trans (le_of_eq ?_) (near ψ a x o (S.lam i) u v)) (le_add_right (l (some i)))
    rw [act_smul, act_lam, mul_smul_comm, ← smul_mul_assoc, Matrix.sub_apply]
    refine congrArg (fun Y : Mat Cl => ‖_ - (Y * baseChangeMatrixHom i γ.1.1) u v‖₊) ?_
    ext; simp only [mat, of_apply, Matrix.smul_apply, smul_eq_mul, map_pow, ← S.π_eq]; ring
  have A (k h b) : S.equations.eqn k h z b ∈ analytic ι := S.eqn_eq .. ▸ S.ser_mem ..
  refine .trans (forall_congr' fun b => le_congr (le_trans (le_of_eq ?_) (((E b).ev_le o.le).trans (m _).1)))
    ⟨fun l => by simpa only [mulVec_mulVec, mix_inv_mul', one_mulVec] using S.mix_le' γ⁻¹ l, S.mix_le' γ⟩
  rw [ev_sub (I.pull_mem (A ..)) (sum_mem fun _ _ => Subalgebra.smul_mem _ (A ..) _) o, ev_sum (fun _ _ => Subalgebra.smul_mem _ (A ..) _) o, I.ev_pull (A ..) o]
  simp only [ev_smul, mulVec, dotProduct]

theorem exists_admits (H : S.HasLifts) {log : Germ ι ι Cl} (I : LinearIndependent Cl log) (h : ∀ b, log b ∈ Submodule.span Cl (S.lg '' {c | S.pr c = S.pr b}))
    {Lifts : Γ → ℕ → Germ ι ι Cl → Prop} (L : ∀ γ j ψ, Lifts γ j ψ → S.Acts (S.elt ^ j • γ.1.1) ψ)
    {Lifts' : ellUnits → ℕ → Germ ι ι Cl → Prop} (L' : ∀ γ j ψ, Lifts' γ j ψ → S.Acts (S.elt ^ j • γ.1.1) ψ) : ∃ E : Tubes S.block S.q S.φ log Lifts, E.Admits Lifts' := by
  obtain ⟨𝕜, O, l, A, A'⟩ := (S.eventually_ser.and (S.locally.and (S.eventually_mix.and S.eventually_mix'))).exists
  have F (o h) {A : Mat Cl} (m : ∀ j k, A j k ∈ 𝕜) (j k) : (frame o h * A) j k ∈ 𝕜 := by
    rw [Matrix.mul_apply]; refine sum_mem fun l _ => mul_mem ?_ (m ..)
    obtain _ | i := o; exacts [(filt_int 𝕜 none j l).1.1, 𝕜.algebraMap_mem (flipMat i (h i) j l)]
  exact ⟨{
    toEquations := S.equations
    field := 𝕜
    const_mem _ _ _ := O _ _ _ _ _ (F _ _ fun _ _ => (filt_int ..).1.1)
    slope_mem _ _ _ _ := O _ _ _ _ _ (F _ _ fun _ _ => ((filt_int ..).2 ..).1)
    slope_eq_zero k h b v n := by simp [equations, filtSlope, n]
    const_analytic _ _ _ := S.ser_mem ..
    slope_analytic _ _ _ _ := S.ser_mem ..
    const_zero _ _ _ := S.constantCoeff_ser ..
    slope_zero _ _ _ _ := S.constantCoeff_ser ..
    zero_mem := S.zero_mem
    lt_one _ _ _ h := h.1
    radius_pos _ := lev_pos
    locally := by
      obtain ⟨δ, p, e⟩ := exists_pos_add_of_lt' (lev_zero ▸ lev_lt.2 (by linarith [room_pos]) : 1 < lev (-(room / 8)))
      exact ⟨δ, p, fun R => ⟨_, e ▸ l R⟩⟩
    change := S.change
    eqn_mul := S.eqn_mul
    change_inv := S.change_inv
    change_mem a z b c _ := S.change_mem a z b c
    change_eq_zero _ _ _ _ := S.blocks_eq_zero _
    change_scalar := S.change_scalar
    change_le a z b c _ _ := S.change_le a z b c
    carries γ j := ⟨⟨S.mix γ, S.mix γ⁻¹, by simpa using S.mix_inv_mul γ⁻¹, S.mix_inv_mul γ⟩, fun _ _ => ⟨A .., A ..⟩, fun b c h => by
      by_cases e : S.block b = S.block c
      exacts [S.mix_lam γ (by simpa [e] using h) c, (show S.mix γ b c = 0 by rw [mix, S.blocks_eq_zero _ e]).trans (Matrix.one_apply_ne (ne_of_apply_ne S.block e)).symm],
      fun R h f ε p => (S.carries γ j f p).mono fun k a ψ l => a ψ (L _ _ _ l)⟩
    carries_iterate _ _ f _ := S.carries_iterate f
    special := S.special
    special_mem := mem_region_pi.2 S.special_mem
    smul_special γ x e := funext fun i => (S.exists_special i).choose_spec.2.1 γ x e
    eqn_special := S.eqn_special I h
    iterate_le := ⟨_, (eventually_ge_atTop 3).mono fun _ t _ r _ => S.iterate_le t r⟩
    mem_inner := ⟨_, lev_pos, (eventually_ge_atTop 3).mono fun _ t _ => S.mem_inner_special t⟩ },
    fun γ j => ⟨⟨S.mix' γ, S.mix' γ⁻¹, by simpa using S.mix_inv_mul' γ⁻¹, S.mix_inv_mul' γ⟩, fun _ _ => ⟨A' .., A' ..⟩, fun b c h => by
      by_cases e : S.block b = S.block c
      exacts [S.mix_lam' γ (by simpa [e] using h) c, (show S.mix' γ b c = 0 by rw [mix', S.blocks_eq_zero _ e]).trans (Matrix.one_apply_ne (ne_of_apply_ne S.block e)).symm],
      fun R h f ε p => (S.carries' H γ j f p).mono fun k a ψ l => a ψ (L' _ _ _ l)⟩⟩

end SteinbergForms.Deform.Shell.Dieudonne
