import Gln.GaussianModel.LanglandsGroup.SlopeSteps.SmallFields
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Statement

namespace LanglandsGroupTheory.Steps
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Rigid GaussianFoundations.Rules Lin.Sub Filter Topology
open SteinbergRankThree (SmallField)
open SteinbergRankThree.Constants (KeepsHeights)
open SteinbergRankThree.Constants.Small (turnEmb bundle_neutralAut_iff ht_turn)

variable {L L' : Lin} [World L] [World L'] {Z : Flow} {F : SubField L} {B B' S Γ : L.Sub Unit} {c v w ε η : ℝ}

structure Jets (w η : ℝ) (B S Γ : L.Sub Unit) : Prop where
  indep : Indep S B
  bdl : Bdl S
  neutral : Neutral Γ
  rk_lt : rk S < 1
  ht_le : ht S ≤ w * (1 - rk S)
  near : dist (Γ ⊔ S) (B ⊔ S) ≤ η * (1 - rk S)

namespace Jets
variable (h : Jets w η B S Γ)
include h

theorem mono (l : w ≤ v) (k : η ≤ ε) : Jets v ε B S Γ :=
  have p := sub_nonneg.2 h.rk_lt.le
  { h with ht_le := h.ht_le.trans (mul_le_mul_of_nonneg_right l p), near := h.near.trans (mul_le_mul_of_nonneg_right k p) }

theorem scale {P : Class L} (φ : PartialRankEmbedding P L') (b : P B) (s : P S) (γ : P Γ) (i : Indep (φ S) (φ B)) (n : Neutral (φ Γ)) (p : 0 ≤ c)
    (k : Bdl (φ S) ∧ ht (φ S) ≤ c * ht S) : Jets (c * w) η (φ B) (φ S) (φ Γ) :=
  ⟨i, k.1, n, (φ.rk_eq s).trans_lt h.rk_lt, by grw [k.2, h.ht_le, φ.rk_eq s, mul_assoc], by
    rw [← φ.map_sup γ s, ← φ.map_sup b s, φ.dist_eq (P.sup γ s) (P.sup b s), φ.rk_eq s]; exact h.near⟩

theorem map (j : PartialFieldEmb F L') (b : F B) (s : F S) (γ : F Γ) (k : ∀ X : L.Sub Unit, F X → Bdl X → Bdl (j X) ∧ ht (j X) ≤ ht X) :
    Jets w η (j B) (j S) (j Γ) := by
  simpa using h.scale j.toPartialRankEmbedding b s γ (h.indep.imp fun _ o => ⟨j.on s o.1, j.on b o.2⟩) (neutral_iff_le.2 (h.neutral.2 ▸ k Γ γ h.neutral.1))
    zero_le_one (by simpa using k S s h.bdl)

protected theorem perm (g) : Jets w η (perm g B) (perm g S) (perm g Γ) := by
  simpa using h.scale ((perm g).toPartialRankEmbedding ⊤) trivial trivial trivial (h.indep.perm g) ((neutral_perm g).2 h.neutral) zero_le_one
    (by simp [h.bdl, ht_perm g h.bdl])

theorem move (i : Indep S B') : Jets w (η + dist B B') B' S Γ := { h with
  indep := i
  near := by
    have d := dist_sup_pow h.indep.symm i.symm
    rw [Lin.Sub.pow_unit] at d
    grw [dist_triangle _ (B ⊔ S), h.near, d, add_mul] }

end Jets

theorem exists_jets_one {C : Square L Z} [C.Wide] (a : C.Alg B) (H : High ⊥ B (-w)) (l : w < 1) (k : 1 < v) (e : 0 < η) :
    ∃ S Γ, C.Alg S ∧ C.Const Γ ∧ Jets v η B S Γ := by
  obtain ⟨R, r, o⟩ := exists_on B
  obtain ⟨F, one, off⟩ := C.exists_factor_eq r Nat.one_pos
  rw [Nat.cast_one] at one
  replace o : On F.sitesᶜ B := On.compl o off.symm
  obtain ⟨δ, hδ, near⟩ := near_jets a o H (l.trans_eq one.symm) e
  obtain ⟨ψ, bump, p, cont, -, pos, small⟩ := C.exists_bump hδ
  replace pos := mass_pos p cont pos
  obtain ⟨h, thin, low, (q : 0 < h)⟩ := ((eventually_thin (.of_continuous p cont) hδ small).and <|
    (eventually_mul_le C.genus (mul_pos (sub_pos.2 k) pos)).and self_mem_nhdsWithin).exists
  have ⟨b, up⟩ := F.ht_bump bump q F.width_pos.le le_rfl 1
  simp only [F.T_width, inf_top_eq, show Z.shift 1 ψ = ψ by ext; simp [Flow.shift], Z.exp_one] at b up
  obtain ⟨μ, near⟩ := near _ thin
  rw [one, one_mul] at μ up; rw [mass_smul] at μ
  exact ⟨_, _, F.alg_K _, F.const_Γ B, On.indep_compl (F.on_K _) o, b, C.const_neutral (F.const_Γ B), sub_pos.1 (μ ▸ mul_pos q pos),
    by rw [← μ]; linear_combination up + h * low, near⟩

theorem exists_jets {C : Square L Z} [C.Wide] (a : C.Alg B) (H : High ⊥ B (-w)) (p : 0 ≤ w) (l : w < v) (e : 0 < η) :
    ∃ S Γ, C.Alg S ∧ C.Alg Γ ∧ Jets v η B S Γ := by
  obtain ⟨t, lo, hi⟩ := exists_between l
  have q := p.trans_lt lo
  obtain ⟨u, x⟩ := exists_exp Z (inv_pos.2 q)
  obtain ⟨S, Γ, s, γ, h⟩ := exists_jets_one (C.alg_tr u a) (H.tr a u) (x ▸ (inv_mul_lt_one₀ q).2 lo) ((one_lt_inv_mul₀ q).2 hi) e
  have := h.scale (C.tr u⁻¹) (C.alg_tr u a) s (C.const_alg γ) (h.indep.imp fun _ o => ⟨C.on_tr s o.1 _, C.on_tr (C.alg_tr u a) o.2 _⟩)
    ((C.tr_const _ γ).symm ▸ h.neutral) (Z.exp_pos u⁻¹).le ((C.ht_tr s h.bdl _).imp_right le_of_eq)
  rw [C.tr_tr _ _ a, mul_inv_cancel, C.tr_one a, Z.exp_inv, x, inv_inv, mul_inv_cancel_left₀ q.ne'] at this
  exact ⟨_, _, C.alg_tr _ s, C.alg_tr _ (C.const_alg γ), this⟩

def HasJets (F : SubField L) (w η : ℝ) (B : L.Sub Unit) : Prop := ∃ S Γ, F S ∧ F Γ ∧ Jets w η B S Γ

namespace HasJets
variable (h : HasJets F w η B)
include h

protected theorem perm (g) : HasJets F w η (perm g B) := have ⟨_, _, s, γ, h⟩ := h; ⟨_, _, F.perm_mem g s, F.perm_mem g γ, h.perm g⟩

theorem move (l : w ≤ v) (k : η + dist B B' ≤ ε) : HasJets F v ε B' := by
  obtain ⟨S, Γ, s, γ, h⟩ := h
  obtain ⟨R, ⟨T, sub, t, fix⟩, o⟩ := h.indep
  obtain ⟨g, e, off⟩ := Maass.exists_perm_off t (On.mono o (Set.compl_subset_compl.2 sub)) B'
  have : HasJets F v ε (perm g B') := ⟨S, Γ, s, γ, (h.move ⟨T, ⟨T, le_rfl, t, fix⟩, off⟩).mono l (by rwa [← e, Emb.dist_eq])⟩
  simpa [← perm_mul] using this.perm g⁻¹

end HasJets

theorem high_of_hasJets {j : PartialFieldEmb F L'} (k : KeepsHeights j) (prices : SmoothingHypothesisPrice L') (b : F B) (p : 0 ≤ w) (h : ∀ η > 0, HasJets F (w + η) η B) :
    High ⊥ (j B) (-w) := high_of_jets prices p fun η e =>
  have ⟨_, _, s, γ, h⟩ := h η e
  have h := h.map j b s γ fun _ x b => (k x b).imp_right le_of_eq
  ⟨_, _, h.indep, h.bdl, h.neutral, h.rk_lt, h.ht_le, h.near⟩

variable [Integers.Large L] {Θ : Integers.Theta L} {N : Cover Θ Z}

theorem hasJets (m : N.field B) (H : High ⊥ B (-w)) (p : 0 ≤ w) (l : w < v) (e : 0 < η) : HasJets N.field v η B := by
  obtain ⟨D, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  rw [← high_ext R.keeps.slopes, R.ext.map_bot] at H
  obtain ⟨S, Γ, s, γ, h⟩ := exists_jets (C := R.curve.square) (R.alg m) H p l e
  have := R.ext.neBot_copies R.keeps R.swaps
  obtain ⟨c, s, γ, dB, dS, dΓ, fix⟩ := (Eventually.and (R.alg_le_above s) <| Eventually.and (R.alg_le_above γ) <| (R.ext.eventually_dom (R.ext B)).and <|
    (R.ext.eventually_dom S).and <| (R.ext.eventually_dom Γ).and (R.ext.eventually_fix B)).exists
  let τ : PartialFieldEmb ⟨c.dom, c.closed, fun g _ => c.dom_perm g⟩ L := ⟨c.emb, fun g _ => c.map_perm g⟩
  exact ⟨_, _, s, γ, fix ▸ h.map τ dB dS dΓ fun _ => c.ht_le⟩

theorem eventually_hasJets (𝔼 : SmallField N) :
    ∀ᶠ 𝔽 : SmallField N in atTop, ∀ ⦃B w⦄, 𝔼.field B → 0 ≤ w → High ⊥ B (-w) → ∀ η > 0, HasJets 𝔽.field (w + η) η B := by
  refine (eventually_dense (P := fun (𝔽 : SmallField N) B => ∀ q : ℚ × ℚ, HasJets N.field q.1 q.2 B → HasJets 𝔽.field q.1 q.2 B)
    (fun 𝔽 g A h q k => (h q (by simpa [← perm_mul] using k.perm g⁻¹)).perm g) ?_ 𝔼).mono fun 𝔽 dense B w b p H η e => ?_
  · intro B _ fin
    refine eventually_countable_forall.2 fun q => eventually_imp_distrib_left.2 fun ⟨S, Γ, s, γ, h⟩ => ?_
    obtain ⟨T, n, p, fix, i, fin⟩ := exists_turn_indep fin h.indep ![S, Γ]
    filter_upwards [eventually_mem (N.act.turn_mem n s) (fin 0), eventually_mem (N.act.turn_mem n γ) (fin 1)] with 𝔽 s γ
    exact ⟨_, _, s, γ, by
      simpa [fix] using h.scale ((turnEmb p).toPartialRankEmbedding ⊤) trivial trivial trivial i (Class.turn _ n h.neutral) zero_le_one
        ⟨(bundle_neutralAut_iff p n).2 h.bdl, by simp [ht_turn p n h.bdl]⟩⟩
  obtain ⟨v, lo, hi⟩ := exists_rat_btwn (lt_add_of_pos_right w e)
  obtain ⟨ε, big, small⟩ := exists_rat_btwn (show η / 2 < 3 * η / 4 by linarith)
  obtain ⟨B', all, d⟩ := dense B b (η / 4) (by positivity)
  exact (all (v, ε) ((hasJets (η := η / 4) (𝔼.le b) H p lo (by positivity)).move le_rfl (by dsimp only; linarith))).move hi.le
    (by rw [dist_comm]; dsimp only; linarith)

end LanglandsGroupTheory.Steps
