import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Smoothing.IdealPowerLayers
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.Main
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.HammingIdeal

noncomputable section
namespace RankTwoForms.Hybrid.Smoothing
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Finset Surf SubsystemClass Filter Topology Nagata

theorem share_pow_le {Ω M : Lin} [Tensor Ω] [Tensor M] {k F : SubField Ω} (ψ : Spot k F M) {C Z N A} (x : (subsystemClassMk C N A).Over k F) (y : (subsystemClassMk Z N A).Over k F)
    {a b s : ℕ} (l : a + b ≤ s + 1) : ψ.share (subsystemClassMk (C ⊔ Z) N A ^ s) ≤ ψ.share ((subsystemClassMk C N A).hamming s a) + binTail (subsystemClassMk Z N A).share s b := by
  obtain ⟨T, t, c, z, n, o⟩ := Site.exists_large ((eventually_on C).and ((eventually_on Z).and ((eventually_on N).and (eventually_on A))))
  obtain ⟨g, p, -⟩ := exists_copies ℕ Set.countable_empty t t (Set.empty_disjoint _)
  have e (s) : subsystemClassMk (C ⊔ Z) N A ^ s = subsystemClassMk ((range s).inf fun i => perm (g i) (C ⊔ Z)) ((range s).inf fun i => perm (g i) N) ((range s).sup fun i => perm (g i) A) := by
    induction s with
    | zero => rfl
    | succ s h =>
      have off {X : Ω.Sub Unit} (x : On T X) := Blocks.off p (notMem_range_self (n := s)) x
      rw [pow_succ', h, ← subsystemClassMk_perm (g s), subsystemClassMk_mul (On.image (Class.sup _ c z) _) (On.image n _) (On.image o _) (Class.finsetInf _ (off (Class.sup _ c z)))
        (Class.finsetInf _ (off n)) (Class.finsetSup _ (off o)), range_add_one, inf_insert, inf_insert, sup_insert]
  have x' := x.hamming s a
  have y' := y.hamming s b
  have w := (x.sup y).pow s
  rw [← y.share_hamming]
  simp only [e, SubsystemClass.hamming_eq p c n o, SubsystemClass.hamming_eq p z n o] at x' y' w ⊢
  refine (ψ.share_mono w (x'.sup y') (subsystemClassMk_le (Blocks.le_words_sup p c z n (over_subsystemClassMk.1 x).2.1 (over_subsystemClassMk.1 y).2.1 (by simpa using l)))).trans ?_
  exact (le_of_add_le_of_nonneg_left (ψ.share_submodular x' y') (ψ.share_nonneg _)).trans (add_le_add le_rfl (ψ.share_le y'))

variable {K L : Ground} {O : Origin K} {B : Ball} {θ : ℝ} {t : ℕ → ℕ} (h : O.Small B) (z : Centre K L) (p : 0 < θ) (top : Tendsto t 𝒩 atTop)
include h p top

theorem eventually_inside : ∀ᶠ m in atTop, ∃ I, O.ham z B m ≤ I ∧ I ≤ O.ideal z B m ∧ L.S.Ideal I ∧ ∀ᶠ n in 𝒩, (O.spot z B (t n * m)).share (I ^ t n) ≤ θ := by
  have w := h.weight_pos
  have β := B.pos
  obtain ⟨η, small, e0, e1⟩ := ((((Continuous.tendsto' (f := fun η => 4 * √(2 * η * dot (K.S.cls (O.prod B.members)) (K.S.cls (O.prod B.members)) / O.weight B))
    (by fun_prop) 0 0 (by simp)).eventually_lt_const p).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_half_pos)).exists
  have e2 : 0 < 1 - 2 * η := by linarith
  let B' : Ball := ⟨B.members, (1 - 2 * η) * B.radius, by positivity⟩
  have le : B'.radius ≤ B.radius := mul_le_of_le_one_left β.le (by linarith)
  filter_upwards [(h.proper.tendsto_share z).eventually_const_le (sub_lt_self 1 e0), eventually_gt_atTop 0] with m most m0
  have top' : Tendsto (t · * m) 𝒩 atTop := tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ m0) top
  have based : z.Based (t · * m) fun n => O.ham z B' (t n * m) :=
    ⟨.of_forall fun _ => (O.fixed_hamming ..).isOver, _, RankTwoForms.Nagata.rational_pow top' (O.fixed_prod B.members), by simp [B']⟩
  have err : O.error z B (t · * m) (fun n => O.ham z B' (t n * m)) < θ := by
    have a := le_of_abs_le (h.abs_error_sub_le z top' (B' := B') rfl le based)
    have b := (h.mono (B' := B') ⟨le_rfl, le⟩).error_hamming z top' le_rfl one_pos
    simp only [one_mul] at b
    rw [b, sub_zero, one_sub_div w.ne'] at a
    refine a.trans_lt (small.trans_le' ?_)
    gcongr
    simpa [B', β.ne'] using (h.weight_sub_mem z (B' := B') rfl le).2
  obtain ⟨C, C', N, A, l, e, e'⟩ := O.hamming_le_ideal z B m
  have x := e ▸ O.fixed_hamming z B m
  have i := e' ▸ O.isIdeal z B m
  obtain ⟨c', l', -, a, pos⟩ := over_subsystemClassMk.1 i.isOver
  have all : exc C' A = exc N A := eq_of_div_eq_one (by simpa using i.share)
  obtain ⟨G, g, -, rank, j, -⟩ := FixedSub.exists_complete (S := L.S) (C := C) (N := C') (A := A) (R := ∅)
    ⟨over_subsystemClassMk.2 ⟨(over_subsystemClassMk.1 x.isOver).1, l, c', a, all ▸ pos⟩, by simpa using i.sub⟩ (by simp) (by simp) (by simp) (by simp)
  have sub := (over_subsystemClassMk.1 j.isOver).2.1
  have y := x.isOver.of_le g (by order)
  refine ⟨subsystemClassMk (C ⊔ G) N A, e ▸ subsystemClassMk_le le_sup_left, e' ▸ subsystemClassMk_le sub, ⟨x.of_le (over_subsystemClassMk.1 j.isOver).1 (sub.trans l'), by simpa [all] using j.share⟩, ?_⟩
  have few : (subsystemClassMk G N A).share ≤ η := by
    rw [← e, share_subsys, le_div_iff₀ pos] at most
    rw [share_subsys, div_le_iff₀ pos]
    linarith [excess_le_rk₂ G A]
  have ceil (s : ℕ) : ⌈(1 - 2 * η) * s⌉₊ ≤ s + 1 := Nat.ceil_le.2 (by push_cast; nlinarith [s.cast_nonneg (α := ℝ)])
  have rare := tendsto_binTail_zero (share_nonneg _) y.share_le_one (t := 2 * η) (k := fun s => s + 1 - ⌈(1 - 2 * η) * s⌉₊) (by linarith) <| .of_forall fun s => by
    push_cast [ceil s]; linarith [Nat.ceil_lt_add_one (a := (1 - 2 * η) * s) (by positivity)]
  filter_upwards [((O.tendsto_error z B _ based.isOver).add (rare.comp top)).eventually_le_const ((add_zero _).trans_lt err)] with n q
  refine (share_pow_le _ x.isOver y (Nat.add_sub_cancel' (ceil _)).le).trans (le_trans (add_le_add ?_ le_rfl) q)
  refine Spot.share_mono _ (x.isOver.hamming ..) (O.fixed_hamming ..).isOver (e ▸ (hamming_hamming_le ..).trans (hamming_anti _ _ (Nat.ceil_le.2 ?_)))
  push_cast
  rw [mul_mul_mul_comm]
  gcongr <;> exact Nat.le_ceil _

theorem eventually_motion : ∀ᶠ m in atTop, ∀ Y, K.S.Fixed (sys ⊤ Y) → ∀ᶠ n in 𝒩, ∃ Λ : (O.spot z B (t n * m)).Layers, Λ.length = t n + 1 ∧
    (z.layered Λ).motion Y / (1 - rk Y) ≤ θ + 3 * (O.spot z B m).share (z.vanishing (sys ⊤ Y)) := by
  have w := h.weight_pos
  have nef := h.proper.nef_rest z
  have mass : ∀ᶠ m : ℕ in atTop, 0 < m ∧ dot (O.rest z B) (L.S.div (O.ideal z B m)) ∈ Set.Icc (m * O.weight B) (m * (3 * O.weight B)) := by
    filter_upwards [(h.dot_rest z ▸ tendsto_const_nhds.dot (h.proper.tendsto_div z)).eventually
      (Icc_mem_nhds (a := O.weight B) (b := 3 * O.weight B) (by linarith) (by linarith)), eventually_gt_atTop 0] with m a p
    simpa [p, le_inv_mul_iff₀, inv_mul_le_iff₀] using a
  filter_upwards [eventually_inside h z p top, mass] with m ⟨I, lo, hi, i, inside⟩ ⟨m0, _, light⟩ Y y
  filter_upwards [inside, (tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ m0) top).eventually mass] with n inside ⟨u0, heavy, _⟩
  have x := z.fixed_vanishing y
  have j := O.isIdeal z B m
  have old : dot (O.rest z B) (L.S.localShare I (z.vanishing (sys ⊤ Y))) ≤ (O.spot z B m).share (z.vanishing (sys ⊤ Y)) * (m * (3 * O.weight B)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left light (Spot.share_nonneg ..))
    rw [← j.isExact nef x, localShare, localShare, dot_sub_right, dot_sub_right, O.div_ideal]
    exact sub_le_sub ((div_anti (O.fixed_hamming ..) i.1 lo).dot nef) ((div_anti (i.1.add x) (j.1.add x) (SubsystemClass.add_le_add hi le_rfl)).dot nef)
  have nonneg := (O.spot z B m).share_nonneg (z.vanishing (sys ⊤ Y))
  generalize (O.spot z B m).share _ = v at old nonneg
  obtain ⟨C, N, A, rfl⟩ := I.exists_rep
  obtain rfl : N = ⊤ := by
    obtain ⟨E, -, -, e⟩ := O.exists_sys_top B.members
    exact eq_of_le_of_rk_le le_top (by simpa [← e] using (congrArg Sys.size (whole_eq_of_le hi)).ge)
  have f := (fixed_sys.1 y).2.1
  obtain ⟨T, c, o⟩ := exists_on Y
  obtain ⟨g, d⟩ := Site.exists_disjoint c (O.spot z B (t n * m)).countable
  have f' := K.S.V.field.perm_mem g f
  rw [← sys_perm g, Lax.map_top, z.vanishing_sys (Class.top _) f', top_inf_eq, Lax.map_top] at x old
  obtain ⟨Λ, len, off, key⟩ := exists_layers (h.proper.isExact z _) nef (O.isIdeal ..) i x (c.image g) d
    ((Fun.const _).on (z.value.toPPoint.on f' (On.image o g))) ((Fun.map z.emb).on (On.image o g)) (t n)
  refine ⟨Λ, len, ?_⟩
  rw [Emb.rk_eq, Emb.rk_eq] at key
  rw [Layered.motion_eq _ f (On.compl (On.image o g) off), ← sub_le_iff_le_add']
  refine (sub_le_sub_left inside _).trans (le_of_mul_le_mul_right (key.trans ?_) (heavy.trans_lt' (by positivity)))
  push_cast at heavy
  linear_combination (t n : ℝ) * old + 3 * v * heavy

end RankTwoForms.Hybrid.Smoothing
