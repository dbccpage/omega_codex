import Gln.GaussianModel.SteinbergForms.Deformation.Shells.SpecialTube
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.InnerShells
import Gln.GaussianModel.SteinbergForms.Deformation.Shells.Invariance

namespace SteinbergForms.Deform.Shell.Dieudonne

open Abelian SteinbergRankThree.Half Filter

variable [Datum] {ι : Type} [Fintype ι] [DecidableEq ι] (S : Dieudonne ι)

theorem change_inv (a : LocalGL₂) (z : Fin 2 → Hs m) : S.change a⁻¹ (a • z) * S.change a z = 1 := by
  have key (o) (j k : Fin n) (t : InType o j) : (cocycle a z o * cocycle a⁻¹ (a • z) o) j k = (1 : Mat Cl) j k ∧ ∀ l : Fin n, ¬InType o l → cocycle a z o j l = 0 := by
    obtain _ | i := o
    · simp [cocycle, InType, stair]
    obtain rfl | rfl := zero_or_one i
    · have := frame_mul_filt (some 0) a⁻¹ (a • z)
      rw [inv_smul_smul] at this
      rw [show cocycle a z (some 0) = frame (some 0) a * filt z (some 0) from rfl, mul_assoc, ← this, ← mul_assoc, ← map_mul]
      simp [inType_some] at t
      exact ⟨by simp [filt, hodge_apply, t, Matrix.one_apply], fun l n => by simp [Matrix.mul_apply, filt_eq_zero z n]⟩
    · exact ⟨by simp [cocycle, ← mul_assoc, ← Hs.factor_mul], fun l n => by simp [cocycle, show j ≠ l from fun e => n (e ▸ t)]⟩
  ext b c
  refine .trans ?_ (S.blocks_scalar (J := fun _ _ => 1) (b := b) 1 (fun _ _ => rfl) c)
  simp only [Matrix.mul_apply, change, S.blocks_apply]
  by_cases e : S.pr c = S.pr b ∧ S.col c = S.col b
  · obtain ⟨x, y⟩ := key (S.kind (S.pr b)) (S.emb c) (S.emb b) (e.1 ▸ S.inType c)
    rw [ite_eq_left e, ← x, Matrix.mul_apply]
    exact S.sum_eq (p := S.pr b) (r := S.col b) (fun d => by by_cases f : S.pr d = S.pr b ∧ S.col d = S.col b <;> simp [f, e, mul_comm]) fun l n => by rw [y l n, zero_mul]
  · rw [ite_eq_right e]; exact Finset.sum_eq_zero fun d _ => by by_cases f : S.pr d = S.pr b ∧ S.col d = S.col b <;> simp [f, e]

theorem nonempty_tubes {log : Germ ι ι Cl} (I : LinearIndependent Cl log) (h : ∀ b, log b ∈ Submodule.span Cl (S.lg '' {c | S.pr c = S.pr b}))
    {Lifts : Γ → ℕ → Germ ι ι Cl → Prop} (L : ∀ γ j ψ, Lifts γ j ψ → S.Acts (S.elt ^ j • γ.1.1) ψ) : Nonempty (Tubes S.block S.q S.φ log Lifts) := by
  obtain ⟨𝕜, O, l, A⟩ := (S.eventually_ser.and (S.locally.and S.eventually_mix)).exists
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
    mem_inner := ⟨_, lev_pos, (eventually_ge_atTop 3).mono fun _ t _ => S.mem_inner_special t⟩ }⟩

end SteinbergForms.Deform.Shell.Dieudonne
