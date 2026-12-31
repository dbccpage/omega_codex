import Gln.GaussianModel.RankTwo.Square.Margins.LowerEnvelope
import Gln.GaussianModel.RankTwo.Square.NormalClosure.InducedRepresentations
import Gln.GaussianModel.Foundations.Motives.Crossings.Main

namespace RankTwoForms.Square
open GaussianFoundations Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {Θ : Integers.Theta L} (Q : Square Θ) {φ : Posn → ℝ} {w b : ℝ}

private theorem V_one (c : Curve L Z) {ψ} (f : c.square.Fin ψ) (b) : c.square.V ψ 1 b = h0 ⊥ (c.K 1 ψ) b := by
  obtain ⟨F, e, -⟩ := Rules.exists_frame c one_pos Set.countable_empty
  have i := F.indep (F.off (c.on_K F.k ψ)); have n := c.C.neutral F.const
  have h := F.packing.h0_pack n (X' := ⊥) ⟨by simp, F.packing.bundle_of_bundle_pack n i (F.factor.bundle_kernel_of_finite f), bot_le⟩ b (by simp) i
  have k : F.k * h0 ⊥ (pack F.Φ (c.K F.k ψ)) b = c.square.V ψ F.k b := F.factor.h0_K f.1 b
  rw [F.packing.packs.pack_bot] at h
  rw [h, e] at k; simpa using k.symm

private theorem V_eq (f : Q.Tame φ) (p : 0 < w) (b) : Q.curve.square.V (φ ∘ posFlow.out) w b = Q.normal.big.square.V (Q.O.pull φ) w b := by
  have q := inv_pos.2 p; have g := f.smul q.le
  refine mul_left_cancel₀ (pow_pos q 2).ne' ?_
  rw [← Rules.Square.V_smul f.raw.1 q, ← Rules.Square.V_smul f.big.1 q, inv_mul_cancel₀ p.ne', ← Q.O.pull_smul, V_one _ g.big, ← Q.normal.K_eq _ g.profile.raw]
  exact V_one _ g _

private theorem good_of_big (f : Q.Tame φ) (F : Rules.Factor Q.curve.square) {G : Rules.Factor Q.normal.big.square} (l : w ≤ F.width) (k : w ≤ G.width)
    (g : Margins.Good G w b (Q.O.pull φ)) : Margins.Good F w b (φ ∘ posFlow.out) := by
  have p := f.profile; have d := (F.bundle_kernel_inf_truncation f l).1
  refine ⟨p.raw, d, ?_⟩
  obtain m | m := le_or_gt w (mass φ)
  · simp +contextual [F.K_inf_T_eq_bot p.raw l (by simpa), SlopesGe]
  refine (slopesGe_iff ⟨by simp, d, bot_le⟩).2 (nonpos_of_mul_nonpos_right (le_trans ?_
    (mul_nonpos_of_nonneg_of_nonpos G.width_pos.le ((slopesGe_iff ⟨by simp, g.bdl, bot_le⟩).1 g.ge))) F.width_pos)
  have a := congrArg (F.width * ·) (h0_sub_h1 ⊥ (F.K (φ ∘ posFlow.out) ⊓ F.T w) b)
  have a' := congrArg (G.width * ·) (h0_sub_h1 ⊥ (G.K (Q.O.pull φ) ⊓ G.T w) b)
  have h := F.ht_K_T f (by simpa) l; have h' := G.ht_K_T f.big (by rwa [Q.O.mass_pull p]) k
  have r := congrArg (b * ·) (F.rk_K_T p.raw l); have r' := congrArg (b * ·) (G.rk_K_T g.1 k)
  simp only [Q.O.mass_pull p, Q.O.comass_pull p, mass_comp_out, comass_comp_out, ← f.E_eq_big, E, ht_bot, rk_bot, neg_neg] at a a' h h' r r' ⊢
  linarith [F.h0_K_T f.raw.1 l b, G.h0_K_T f.big.1 k b, V_eq Q f (p.mass_nonneg.trans_lt m) b]

theorem marginsBoundedOnTests_square : Margins.MarginsBoundedOnTests Q.curve.square := fun κ _ f m => by
  have := GaussianFoundations.Zeros.riemann Main.riemann
  obtain ⟨S, s⟩ := (GaussianFoundations.Crossings.arith Q.normal.arithmetic).solved
  refine (Margins.marginsBoundedOnTests_of_tr (C := Q.normal.big.square) ⟨S.τ, S.isTrace, S.hasMargins⟩ (fun A => s.gives.of_test A.mem) κ _
    fun i => Q.O.pull_mem_tests_of_comp_mem (φ := f i ∘ posFlow.of) (m i)).imp fun B h c t z le n F w l k => ?_
  have e : ∑ i, c i • Q.O.pull (f i ∘ posFlow.of) = Q.O.pull ((∑ i, c i • f i) ∘ posFlow.of) := by
    ext z; by_cases h : z ∈ Q.O.part.S <;> simp [Integers.Theta.Over.pull, h, Finset.mul_sum, mul_left_comm]
  replace m : ∑ i, c i • f i ∈ GaussianFoundations.Zeros.flowTestFunctions _ := sum_mem fun i _ => Submodule.smul_mem _ _ (m i)
  specialize h c t z le; rw [e] at h
  generalize ∑ i, c i • f i = ψ at *
  have p := Q.O.pull_nonneg (φ := ψ ∘ posFlow.of) fun _ => n _
  obtain ⟨G, wide⟩ := Q.normal.big.square.exists_wide w
  exact good_of_big Q ((Q.tame_iff_big (φ := ψ ∘ posFlow.of) (.of_continuous (.of_continuous (GaussianFoundations.Zeros.flowTestFunctions.continuous m) (GaussianFoundations.Zeros.flowTestFunctions.compact m) n)
    (GaussianFoundations.Zeros.flowTestFunctions.continuous m))).2 (s.gives.of_test (Q.O.pull_mem_tests_of_comp_mem m) p).1) F k wide (h p G w l wide)

end RankTwoForms.Square
