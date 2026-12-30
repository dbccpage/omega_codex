import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.TangentLine.GeneralPosition
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.TangentLine.GenericValues

noncomputable section
namespace RankTwoForms.Integers.Pascal.Tangent
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Moduli GaussianFoundations.Moduli.Tripod Lin.Sub Set
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {ι : Type} [Finite ι] [Nonempty ι] {V : Rough L ι} {ε : ℝ}

theorem exists_unit (p : 0 < ε) : ∃ δ > 0, ∀ ⦃Ω : Lin⦄ [Tensor Ω] ⦃ι : Type⦄ [Finite ι] ⦃V : Rough Ω ι⦄ ⦃u⦄, V.Near δ → |u / V.unit - 1| ≤ δ →
    { V with unit := u }.Near ε ∧ ∀ [Complete Ω] ⦃κ : Type⦄ [Finite κ] ⦃U : Rough Ω κ⦄, V.Close δ U → { V with unit := u }.Close ε U := by
  obtain ⟨M, m₁, m₂⟩ := exists_ge_ge ε⁻¹ (ε⁻¹ ^ 2 / 2); have M₀ := (inv_pos.2 p).trans_le m₁
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt p (M + ε + 1)
  have l : δ ≤ ε := by nlinarith
  refine ⟨δ, d, fun Ω _ ι _ V u v h => ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, u = V.unit * r := ⟨_, (mul_div_cancel₀ _ v.unit_pos.ne').symm⟩
  rw [mul_div_cancel_left₀ _ v.unit_pos.ne', abs_le] at h
  have pos : 0 < r := by nlinarith
  have key {m E} (a : 0 ≤ m) (b : m ≤ M) : (m - δ ≤ E → m - ε ≤ E / r) ∧ (E ≤ m + δ → E / r ≤ m + ε) := by
    rw [le_div_iff₀ pos, div_le_iff₀ pos]; constructor <;> intro <;> nlinarith
  have sub : Icc 0 ε⁻¹ ⊆ Icc 0 δ⁻¹ := by gcongr
  have n : { V with unit := V.unit * r }.Near ε := by
    refine ⟨{ v.1 with unit_pos := mul_pos v.unit_pos pos }, fun t x a y b z => ?_⟩
    have k {E} := key (m := max (t - a - b) 0) (E := E) (by simp) (max_le (by linarith [x.2, y.1, z.1]) M₀.le)
    have := v.2 t (sub x) a (sub y) b (sub z)
    rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_comm] at this ⊢
    simpa only [div_div] using this.imp k.2 k.1
  refine ⟨n, fun {_} κ _ U ⟨_, u, g, S, G, a, b, anti, h⟩ => ⟨n, u.of_le d l, g, S, G, a, b, anti, fun t x b y => ?_⟩⟩
  have k {E} := key (m := max (t - b) 0 ^ 2 / 2) (E := E) (by positivity) (m₂.trans' (by gcongr; exact max_le (by linarith [x.2, y.1]) (by positivity)))
  obtain ⟨h₁, h₂, h₃⟩ := h t (sub x) b (sub y)
  simpa only [div_div _ _ r, mul_right_comm _ r] using And.intro (k.1 h₁) (And.intro (k.2 h₂) (k.2 h₃))

theorem exists_times (v : V.Valid) (a : V.In c.Alg) : ∃ (N : ℕ) (W : Rough L (Fin (N + 1))), W.unit = 1 ∧ W.Valid ∧ W.In c.Alg ∧
    (∀ t, W.A t ⊔ W.x t ⊔ W.m t ≤ ker (.pull fun _ : Unit => 0)) ∧ (∀ t, Like V W t 0) ∧
      ∀ {Ω : Lin} [Tensor Ω] (x : c.Valued Ω) p, exc ((W.map (x ·)).step p) (x W.zero) = exc ((V.map (x ·)).step p) (x V.zero) / V.unit := by
  obtain ⟨m, large⟩ := exists_nat_ge V.unit⁻¹
  obtain ⟨N, ⟨σ⟩⟩ : ∃ N, Nonempty (ι × Fin (m + 1) ≃ Fin (N + 1)) := ⟨_, ⟨Finite.equivFinOfCardEq (Nat.succ_pred_eq_of_pos Nat.card_pos).symm⟩⟩
  obtain ⟨S, s, o⟩ := v.exists_on
  let f : Mat (Fin (m + 1)) Unit := .pull fun _ => (σ.symm 0).2
  obtain ⟨E, k, off, le, r⟩ : ∃ E, c.Alg E ∧ On Sᶜ E ∧ E ≤ ker f ∧ rk E = V.unit⁻¹ := by
    obtain ⟨E, k, l, r, -⟩ := (c.rich c.consts_le le_rfl).exists_general (Y := Empty.elim) (N := ker f) (by simp) (by in_class) (inv_pos.2 v.unit_pos).le (by
      have e := rk_exact f (⊤ : L.Sub _); have l := rk_le_card ((⊤ : L.Sub _).map f); simp at e l; linarith)
    obtain ⟨g, off⟩ := exists_on_compl s E
    exact ⟨_, c.alg_perm.2 k, off, by simpa using (perm g).mono l, by simpa⟩
  let φ {Ω : Lin} (E : Ω.Sub (Fin (m + 1))) (Y : Ω.Sub ι) := (Y.tens E).reindex σ
  have inf {Ω : Lin} E (Y Z : Ω.Sub ι) : φ E Y ⊓ φ E Z = φ E (Y ⊓ Z) := by simp only [φ, ← reindex_inf, tens_inf_tens, inf_idem]
  have w := valid_carry v (Monotone.of_map_inf fun _ _ => (inf E ..).symm) v.unit_pos
  have one := div_self v.unit_pos.ne'
  have value {Ω : Lin} [Tensor Ω] (x : c.Valued Ω) p :
      exc (((carry V (φ E) V.unit).map (x ·)).step p) (x (φ E V.zero)) = exc ((V.map (x ·)).step p) (x V.zero) / V.unit := by
    have e {Y} (a : c.Alg Y) (o : On S Y) : x (φ E Y) = φ (x E) (x Y) ∧ Indep (x Y) (x E) :=
      ⟨by simp only [φ, x.map_reindex _ (c.Alg.tens a k), x.map_tens a k ⟨S, o, off⟩], x.indep a k ⟨S, o, off⟩⟩
    have z := e a.1 o.1; have A := e (a.2 p.1).1 (o.2 _).1; have X := e (a.2 p.2.1).2.1 (o.2 _).2.1; have M := e (a.2 p.2.2).2.2 (o.2 _).2.2
    simp only [Rough.step, Rough.map, carry, z.1, A.1, X.1, M.1, inf]
    rw [excess_reindex, exc_tens_left_eq_mul_rk ((A.2.inf_left X.2).inf_left M.2) z.2, x.rk_eq k, r, div_eq_mul_inv]
  refine ⟨N, _, one, w, in_carry a fun _ a => c.Alg.reindex (c.Alg.tens a k), fun t => ?_, fun t => ?_, value⟩
  · suffices ∀ Y, φ E Y ≤ ker (.pull fun _ : Unit => 0) from sup_le (sup_le (this _) (this _)) (this _)
    intro Y y h
    simpa [f] using le (mem_right.1 (mem_inf.1 (mem_reindex.1 h)).2 (σ.symm 0).1)
  obtain ⟨R, sub, count, oE⟩ := On.exists_countable off
  have ind {κ : Type} [Finite κ] {Y : L.Sub κ} (o : On Rᶜ Y) : Indep Y E := Indep.symm ⟨R, oE, o⟩
  have on Y (o : On (S ∪ R) Y) : On (S ∪ R) (φ E Y) := Class.reindex _ (Class.tens _ o (On.inr oE))
  refine like_of_map (q := rk E) (φ E) (s.union count) v w (o.on subset_union_left) (in_carry (o.on subset_union_left) on) (o.on (subset_compl_comm.1 sub))
    (fun _ _ _ o => On.mono o (by simp)) on (fun _ _ => ⟨times σ E, fun x y _ => ?_, fun x y => ?_, fun _ _ _ _ => times_tens ..⟩)
    (by simp [r, div_eq_inv_mul]) le_rfl ?_ fun p _ => ?_
  · simp only [times, sup_tens (ind x) (ind y), reindex_sup]
  · grw [← le_sup_left, times, times, excess_reindex, exc_tens_left_eq_mul_rk (ind x) (ind y), mul_comm]
  · simpa [v.step_A, w.step_A, one, size] using (value c.self (t, 0, 0)).ge
  rw [zero_mul, dist_le_zero, Rough.step, ← inf, ← inf]
  exact sup_eq_left.2 (le_inf (le_inf (w.le_A _) (w.zero_x _)) (w.zero_m _))

private theorem excess_inf_inf_sup_le_add_rank {α : Type} [Lattice α] [OrderBot α] [RankLattice α] {X Y T : α} (l : X ⊔ Y ≤ T) (C X' Y' : α) :
    exc (X' ⊓ Y') (X ⊓ Y ⊔ C) ≤ exc X' (X ⊔ C) + exc Y' (Y ⊔ C) + rk (T ⊓ C) := by
  grw [excess_triangle₄ _ ((X ⊔ C) ⊓ (Y ⊔ C)), excess_inf_inf, excess_of_ge₂ (a := (X ⊔ C) ⊓ _) (by order)]
  linarith [rk_sup_add_inf (X ⊔ C) (Y ⊔ C), congrArg rk (sup_sup_distrib_right X Y C), rk_sup_add_inf X C, rk_sup_add_inf Y C, rk_sup_add_inf X Y,
    rk_sup_add_inf (X ⊔ Y) C, rk_sup_add_inf (X ⊓ Y) C, rk_mono (inf_le_inf_right C l), rk_mono (inf_le_inf_right C (inf_le_left : X ⊓ Y ≤ X)), rk_nonneg (Y ⊓ C)]

theorem exists_project {T H : L.Sub ι} (v : V.Valid) (a : V.In c.Alg) (t : c.C T) (h : c.C H) (d : T ⊓ H = ⊥) (le : ∀ t, V.A t ⊔ V.x t ⊔ V.m t ≤ T)
    (r : exc (V.A 1) V.zero = rk H) (p : 0 < ε) : ∃ W : Rough L ι, W.zero = ⊥ ∧ W.unit = V.unit ∧ W.A 1 = H ∧ W.Valid ∧ W.In c.Alg ∧ (∀ t, Like V W t 0) ∧
      ∀ {Ω : Lin} [Tensor Ω] (x : c.Valued Ω) p, rk ((W.map (x ·)).step p) ≤ exc ((V.map (x ·)).step p) (x V.zero) + 7 * ε := by
  simp only [sup_le_iff, forall_and] at le
  have kT := c.alg_of_const t; have kH := c.alg_of_const h; have kZ := a.1; have kA := (a.2 1).1
  have lA := le.1.1 1; have lZ := (v.le_A 1).trans lA
  have add {X Y : L.Sub ι} (d : Disjoint X Y) : rk (X ⊔ Y) = rk X + rk Y := by simpa [d.eq_bot, rk_bot] using rk_sup_add_inf X Y
  have rZ := add ((disjoint_iff.2 d).mono_left lZ)
  obtain ⟨C', kC', hC⟩ := exists_compl c (X := fun b => cond b (V.zero ⊔ H) (V.A 1)) (t := rk (V.A 1)) (Bool.forall_bool.2 ⟨kA, c.Alg.sup kZ kH⟩)
    (by simp [rZ, ← r, excess_of_ge₂ (v.le_A 1)]) p
  obtain ⟨D, kD, hD⟩ := exists_compl c (fun _ : Unit => c.Alg.sup kA kH) (fun _ => rfl) p
  simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false] at hC
  obtain ⟨⟨⟨cA, aA⟩, cZ, aZ⟩, cD, aD⟩ := And.intro hC (hD ())
  obtain ⟨C, kC, l, eA, eZ⟩ : ∃ C, c.Alg C ∧ C ≤ C' ∧ V.A 1 ⊔ C = V.A 1 ⊔ H ∧ V.zero ⊔ H ⊔ C = V.A 1 ⊔ H :=
    ⟨C' ⊓ (V.A 1 ⊔ H), by in_class, inf_le_left, by rw [← sup_inf_assoc_of_le _ le_sup_left, cA.sup_eq_top, top_inf_eq],
      by rw [← sup_inf_assoc_of_le _ (sup_le_sup_right (v.le_A 1) _), cZ.sup_eq_top, top_inf_eq]⟩
  have lC : C ≤ V.A 1 ⊔ H := eA ▸ le_sup_right
  have cut {Ω : Lin} {T Y C : Ω.Sub ι} (d : T ⊓ C = ⊥) (l : Y ≤ T) : T ⊓ (Y ⊔ C) = Y := by rw [inf_comm, sup_inf_assoc_of_le _ l, inf_comm, d, sup_bot_eq]
  have dC : T ⊓ C = ⊥ := by have := cut d lA; have e := cA.inf_eq_bot; clear * - this e l lC; order
  have top : (D ⊔ H) ⊓ (V.A 1 ⊔ H) = H := by rw [inf_comm, sup_comm D, cut cD.inf_eq_bot le_sup_right]
  have v' := v.map (f := (· ⊔ C)) fun _ _ l => sup_le_sup_right l _
  have like P t (l : V.A t ≤ P ⊔ (V.zero ⊔ C)) : Like (V.map fun Y => P ⊓ (Y ⊔ C)) (V.map (· ⊔ C)) t 0 := by
    simpa [carry, Rough.map] using like_comap (T := t) (e := 0) v' 1 P ((excess_eq_zero₂.2 (sup_le (by simpa [Rough.map]) (le_sup_of_le_right le_sup_right))).trans_le (by simp))
  refine ⟨V.map fun Y => (D ⊔ H) ⊓ (Y ⊔ C), ?_, rfl, (congrArg _ eA).trans top, v.map fun _ _ _ => by gcongr, a.map fun _ _ => by in_class, fun t => ?_, fun x p => ?_⟩
  · have e := ((disjoint_iff.2 d).mono_left lZ).symm.disjoint_sup_right_of_disjoint_sup_left (sup_comm _ H ▸ cZ.disjoint.mono_right l) |>.eq_bot
    dsimp only [Rough.map]; clear * - e top eZ; order
  · simpa [Rough.map, cut dC, lZ, le] using (like T t (le_sup_of_le_left (le.1.1 t))).trans
      (like (D ⊔ H) t (by have e := cD.sup_eq_top; clear * - e eZ; order)).symm
  replace d : x T ⊓ x H = ⊥ := by rw [← x.map_inf t h, d, x.map_bot]
  have sup {Y} (k : c.Alg Y) (l : Y ≤ T) : x (Y ⊔ H) = x Y ⊔ x H :=
    (c.map_sup_iff x k kH).2 ((x.inf_le k kH).antisymm ((inf_le_inf_right _ (x.mono k kT l)).trans (d ▸ bot_le)))
  replace l := x.mono kC kC' l; replace lC := sup kA lA ▸ x.mono kC (c.Alg.sup kA kH) lC
  have miss : rk (x T ⊓ x C) ≤ ε := (rk_mono (by have := cut d (x.mono kA kT lA); clear * - this l lC; order)).trans (aA x)
  have zero : rk ((x V.zero ⊔ x C) ⊓ x (D ⊔ H)) ≤ 2 * ε := by
    have z := x.mono kZ kA (v.le_A 1); have s := x.sup_le kD kH
    have e₁ : rk ((x V.zero ⊔ x H) ⊓ x C) ≤ ε := by grw [← sup kZ lZ, l, aZ x]
    have e₂ : rk ((x V.zero ⊔ x H ⊔ x C) ⊓ x D) ≤ ε := (rk_mono (by rw [sup kA lA]; clear * - z lC; order)).trans (aD x)
    have e₃ : x V.zero ⊔ x H ⊔ x C ⊔ x D ≤ x V.zero ⊔ x C ⊔ x (D ⊔ H) := by clear * - s; order
    rw [← x.rk_eq (c.Alg.sup kZ kH), sup kZ lZ] at rZ
    linarith [rk_mono e₃, rk_sup_add_inf (x V.zero ⊔ x H) (x C), rk_sup_add_inf (x V.zero ⊔ x H ⊔ x C) (x D), rk_sup_add_inf (x V.zero ⊔ x C) (x (D ⊔ H)),
      rk_sup_le (x V.zero) (x C), rk_sup_le D H, x.rk_eq (c.Alg.sup kD kH), x.rk_eq kD, x.rk_eq kZ]
  have one {Y} (k : c.Alg Y) (l : Y ≤ T) : x Y ≤ x T ∧ x ((D ⊔ H) ⊓ (Y ⊔ C)) ≤ x (D ⊔ H) ⊓ x (Y ⊔ C) ∧ exc (x (Y ⊔ C)) (x Y ⊔ x C) ≤ ε :=
    ⟨x.mono k kT l, x.inf_le (c.Alg.sup kD kH) (c.Alg.sup k kC), by grw [excess_value_sup x k kC, excess_le_rk₂ Y, excess_eq_rank_sub_rank_inf₂, x.rk_eq k, sub_sub_cancel, x.mono k kT l, miss]⟩
  have A := one (a.2 p.1).1 (le.1.1 _); have X := one (a.2 p.2.1).2.1 (le.1.2 _); have M := one (a.2 p.2.2).2.2 (le.2 _)
  dsimp only [Rough.step, Rough.map]
  grw [A.2.1, X.2.1, M.2.1, ← inf_inf_distrib_left, ← inf_inf_distrib_left, inf_comm, rk_le_rk_add_excess _ ((x V.zero ⊔ x C) ⊓ x (D ⊔ H)), zero, excess_inf_right_le,
    excess_triangle₄ _ (x (V.A p.1) ⊓ x (V.x p.2.1) ⊓ x (V.m p.2.2) ⊔ x C) (_ ⊔ _), excess_sup_right_le, excess_inf_inf_sup_le_add_rank (sup_le (inf_le_of_left_le A.1) M.1),
    excess_inf_inf_sup_le_add_rank (sup_le A.1 X.1)]
  linarith [A.2.2, X.2.2, M.2.2]

end RankTwoForms.Integers.Pascal.Tangent
