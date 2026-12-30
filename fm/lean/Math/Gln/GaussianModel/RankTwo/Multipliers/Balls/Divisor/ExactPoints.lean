import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.Main
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.Hamming
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Matrix.HammingWords
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings

namespace RankTwoForms.Origin
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf SubsystemClass Finset

variable {K L : Ground} {O : Origin K} {B B' : Ball} {ε : ℝ}

theorem _root_.RankTwoForms.SubsystemClass.hamming_mul_full_le {Ω : Lin} [Tensor Ω] (X Y : SubsystemClass Ω) (n r) : X.hamming n r * full (Y.whole ^ n) ≤ (X + Y).hamming n r := by
  obtain ⟨C, N, A, S, s, -, c, m, a, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨C', N', A', T, t, d, c', m', a', rfl⟩ := Y.exists_off s
  obtain ⟨g, p, -⟩ := exists_copies ℕ Set.countable_empty (s.union t) s (Set.empty_disjoint _)
  have x {X : Ω.Sub Unit} (o : On S X) (i) (_ : i ∈ range n) : On (⋃ i, g i '' S) (perm (g i) X) := On.mono (On.image o _) (Set.subset_iUnion (g · '' S) i)
  have y {X : Ω.Sub Unit} (o : On T X) (i) (_ : i ∈ range n) : On (⋃ i, g i '' S)ᶜ (perm (g i) X) :=
    On.compl (On.image o _) (Set.disjoint_iUnion_left.2 (by clear x; sites))
  rw [subsystemClassMk_add c m a (On.compl c' d) (On.compl m' d) (On.compl a' d), SubsystemClass.hamming_eq p (On.inl c) (On.inl m) (On.inl a),
    SubsystemClass.hamming_eq p (by sites) (by sites) (by sites), whole_subsystemClassMk, ← card_range n, sys_pow_card p (On.inr m') (On.inr a'), card_range, full_sys,
    subsystemClassMk_mul (Class.inf _ (Class.finsetInf _ (x m)) (Class.atLeast _ (x c))) (Class.finsetInf _ (x m)) (Class.finsetSup _ (x a))
      (Class.finsetInf _ (y m')) (Class.finsetInf _ (y m')) (Class.finsetSup _ (y a')), inf_right_comm, ← inf_inf, ← sup_sup]
  simp only [Pi.inf_def, Pi.sup_def, Hom.map_inf, Hom.map_sup]
  refine subsystemClassMk_le (le_inf inf_le_left ((inf_le_inf_right _ (inf_mono_fun fun _ _ => inf_le_right)).trans ?_))
  have e (Q : Ω.Sub Unit) : Q.pow Unit = Q := by ext x; simp
  rw [← e (atLeast ..), atLeast, inf_pow_finsetSup fun w h => (On.indep_compl (Class.finsetInf _ fun i l => x c i ((mem_powersetCard.1 h).1 l)) (Class.finsetInf _ (y m'))).symm]
  refine sup_mono_fun fun w h => Finset.le_inf fun i l => le_sup_of_le_left ?_
  rw [e, inf_comm]
  exact inf_le_inf (Finset.inf_le l) (Finset.inf_le ((mem_powersetCard.1 h).1 l))

theorem _root_.RankTwoForms.Surf.IsNefLe.of_forall_nef {α β : L.S.SystemClass₂} (h : ∀ ξ, Nef ξ → dot ξ α ≤ dot ξ β) : α ≼ β :=
  ⟨Fin.forall_fin_two.2 ⟨by simpa using h (![0, 1], 0) (nef_rulings _ (Fin.forall_fin_two.2 (by simp))),
    by simpa using h (![1, 0], 0) (nef_rulings _ (Fin.forall_fin_two.2 (by simp)))⟩, h _⟩

theorem Proper.dot_localShare_hamming (h : O.Proper B) (z : Centre K L) {β : ℝ} (l : B.radius < β) (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ ξ, Nef ξ →
    dot ξ (L.S.localShare (O.ideal z B n) ((z.vanishing (O.prod B.members)).hamming n ⌈β * n⌉₊)) ≤ ε * n * dot ξ (1, 0) := by
  obtain ⟨η, pos, rel⟩ := h.le_div_sup z (half_pos e)
  have x := z.fixed_vanishing (O.fixed_prod B.members)
  have room := h.lt z
  obtain ⟨C, N, A, q⟩ := (z.vanishing (O.prod B.members)).exists_rep
  rw [← q] at x room ⊢
  obtain ⟨G, kG, -, rG, ideal, -⟩ := x.exists_complete Set.countable_empty (by simp) (by simp) (by simp)
  have y := x.of_le kG (le_sup_right.trans (over_subsystemClassMk.1 ideal.isOver).2.1)
  obtain ⟨T, ct, oG, oc, on, oa⟩ := Site.exists_large ((eventually_on G).and ((eventually_on C).and ((eventually_on N).and (eventually_on A))))
  obtain ⟨g, p, -⟩ := exists_copies ℕ Set.countable_empty ct ct (Set.empty_disjoint _)
  have ceil (n : ℕ) := Nat.ceil_lt_add_one (mul_nonneg B.pos.le n.cast_nonneg)
  have sub (a b : ℕ) : (a - b : ℝ) ≤ (a - b : ℕ) := by rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add
  have rare := tendsto_binTail_zero (subsystemClassMk G N A).share_nonneg y.isOver.share_le_one (t := 1 - B.radius) (k := fun n => n + 1 - ⌈B.radius * n⌉₊) (by
      have := (over_subsystemClassMk.1 x.isOver).2.2.2.2
      rw [share_subsys, lt_div_iff₀ this] at room
      rw [share_subsys, div_lt_iff₀ this]; nlinarith [excess_le_rk₂ G A, B.pos])
    (.of_forall fun n => le_trans (by push_cast; linarith [ceil n]) (sub ..))
  obtain ⟨c, bound⟩ : ∃ c, ∀ ξ, Nef ξ → dot ξ (L.S.div (subsystemClassMk (C ⊔ G) N A)) ≤ c * dot ξ (1, 0) := by
    have a := nef_cls (S := L.S) (sys N A)
    refine ⟨2 * ((L.S.cls (sys N A)).1 0 + (L.S.cls (sys N A)).1 1), fun ξ n => ?_⟩
    simp only [ideal.div_eq, dot_sub_right, whole_subsystemClassMk, dot_rulings_right, Pi.one_apply]
    linarith [n.dot_le a, n.dot_nonneg (nef_cls (subsystemClassMk (C ⊔ G) N A).sub), mul_nonneg (n.fst_nonneg 0) (a.fst_nonneg 0), mul_nonneg (n.fst_nonneg 1) (a.fst_nonneg 1)]
  obtain ⟨δ, rfl⟩ : ∃ δ, B.radius + 2 * δ = β := ⟨(β - B.radius) / 2, by ring⟩
  replace l : 0 < δ := by linarith
  have large {a} (p : 0 < a) (b : ℝ) := (tendsto_natCast_atTop_atTop.const_mul_atTop p).eventually_ge_atTop b
  filter_upwards [rel, rare.eventually_le_const (half_pos pos), (h.tendsto_share z).eventually_const_le (sub_lt_self _ (half_pos pos)), large l 1,
    large (a := δ ^ 2 * ε) (by positivity) (4 * c)] with n rel rare full one big ξ nef
  have ham : O.ham z B n = _ := congr(SubsystemClass.hamming $q.symm ..).trans (SubsystemClass.hamming_eq p oc on oa ..)
  rw [← y.isOver.share_hamming] at rare
  replace y := y.hamming n (n + 1 - ⌈B.radius * n⌉₊)
  rw [SubsystemClass.hamming_eq p oG on oa] at y rare
  obtain ⟨d, gap⟩ := Nat.exists_eq_add_of_le (Nat.ceil_mono (by linarith) : ⌈B.radius * n⌉₊ ≤ ⌈(B.radius + 2 * δ) * n⌉₊)
  have far : δ * n ≤ d := by have := Nat.le_ceil ((B.radius + 2 * δ) * n); rw [gap] at this; push_cast at this; linarith [ceil n]
  have key := ideal.localShare_hamming_le x p ct oc (Class.sup _ oc oG) on oa nef n ⌈B.radius * n⌉₊ d
  have ⟨lC, lG⟩ := sup_le_iff.1 (over_subsystemClassMk.1 ideal.isOver).2.1
  have words := Blocks.le_words_sup (u := range n) p oc oG on lC lG (a := ⌈B.radius * n⌉₊) (b := n + 1 - ⌈B.radius * n⌉₊) <| by
    rw [card_range]
    have : ⌈B.radius * n⌉₊ ≤ n := Nat.ceil_le.2 (mul_le_of_le_one_left (by simp) (by linarith [x.isOver.share_le_one])); omega
  unfold Blocks.words at words
  have pow := subsystemClassMk_pow_card p (Class.sup _ oc oG) on oa (range n) ▸ ideal.pow _
  replace x := x.hamming n (⌈B.radius * n⌉₊ + d)
  rw [gap]
  generalize (subsystemClassMk C N A).hamming n _ = X at x key ⊢
  generalize (range n).inf (fun i => perm (g i) N) = M at *
  generalize (range n).sup (fun i => perm (g i) A) = R, (range n).inf (fun i => perm (g i) (C ⊔ G)) = P,
    M ⊓ atLeast _ (fun i => perm (g i) C) _ = H, M ⊓ atLeast _ (fun i => perm (g i) G) _ = Z at ham y rare key words pow
  have w := ham ▸ O.fixed_hamming z B n
  obtain ⟨kH, lH, -, -, rank⟩ := over_subsystemClassMk.1 w.isOver
  obtain ⟨D, le, eq⟩ : ∃ D, H ≤ D ∧ O.ideal z B n = subsystemClassMk D M R := by
    obtain ⟨_, D, _, _, l, a, b⟩ := O.hamming_le_ideal z B n
    obtain ⟨f, rfl, rfl, rfl⟩ := subsystem_eq_iff.1 (a.trans ham)
    exact ⟨perm f D, by simpa, by simp [b]⟩
  have iD := eq ▸ O.isIdeal z B n
  obtain ⟨kD, lD, o⟩ := over_subsystemClassMk.1 iD.isOver
  have rD : exc D R = exc M R := (div_eq_one_iff_eq rank.ne').1 (by simpa using iD.share)
  obtain ⟨E, kE, -, rE, iE, -⟩ := FixedSub.exists_complete (S := L.S) ⟨over_subsystemClassMk.2 ⟨kH, le, kD, o.2.1, rD ▸ rank⟩, by simpa using iD.sub⟩ Set.countable_empty
    (by simp) (by simp) (by simp)
  have lE := (over_subsystemClassMk.1 iE.isOver).2.1
  have sup {a b} (x : L.S.FixedSub (subsystemClassMk a M R)) (y : L.S.FixedSub (subsystemClassMk b M R)) : L.S.FixedSub (subsystemClassMk (a ⊔ b) M R) :=
    x.of_le (Class.sup _ (over_subsystemClassMk.1 x.isOver).1 (over_subsystemClassMk.1 y.isOver).1) (sup_le (over_subsystemClassMk.1 x.isOver).2.1 (over_subsystemClassMk.1 y.isOver).2.1)
  have v := w.of_le kE (by order)
  have i₁ : L.S.Ideal (subsystemClassMk (H ⊔ E) M R) := ⟨sup w v, by simpa [rD] using iE.share⟩
  have l₁ : subsystemClassMk (H ⊔ E) M R ≤ subsystemClassMk (H ⊔ (E ⊔ Z)) M R := subsystemClassMk_le (by order)
  have i₂ := i₁.mono (sup w (sup v y)) l₁
  have h₁ := (localShare_anti i₁ iD (subsystemClassMk_le lE) x).dot nef
  have h₂ := (localShare_anti (pow.mono (sup w pow.1) (subsystemClassMk_le le_sup_right)) i₂ (subsystemClassMk_le (by order)) x).dot nef
  have h₃ := (div_anti w i₁.1 (subsystemClassMk_le le_sup_left)).dot nef
  have h₄ := (div_anti (i₁.1.add x) (i₂.1.add x) (SubsystemClass.add_le_add l₁ le_rfl)).dot nef
  have h₅ := (rel _ _ _ _ ham (sup v y) (by
    rw [ham, share_subsys, le_div_iff₀ rank] at full
    rw [share_subsys, div_le_iff₀ rank] at rare ⊢
    linarith [excess_sup_le₂ E Z R, excess_le_rk₂ E R])).dot nef
  have h₆ : dot ξ (L.S.localShare (subsystemClassMk (H ⊔ P) M R) X) ≤ ε / 2 * n * dot ξ (1, 0) := by
    have := nef.dot_nonneg (nef_rulings _ zero_le_one)
    refine le_of_mul_le_mul_left (key.trans ?_) (pow_pos (by linarith) 2)
    calc _ ≤ 2 * n ^ 2 * (δ ^ 2 * ε * n / 4 * dot ξ (1, 0)) := by gcongr; exact (bound ξ nef).trans (by gcongr; linarith)
      _ = (δ * n) ^ 2 * (ε / 2 * n * dot ξ (1, 0)) := by ring
      _ ≤ _ := by gcongr
  simp only [eq, ham, localShare, dot_sub_right, dot_add_right, dot_smul_right] at h₁ h₂ h₅ h₆ ⊢
  linarith

theorem Proper.localShare_hamming (h : O.Proper B) (z : Centre K L) (m : B'.members ≤ B.members) (l : B.radius < B'.radius) (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, L.S.localShare (O.ideal z B n) (O.ham z B' n) ≼ (ε * n) • (1, 0) := by
  filter_upwards [h.dot_localShare_hamming z l e] with n key
  refine .of_forall_nef fun ξ nef => le_trans ?_ ((key ξ nef).trans_eq (dot_smul_right ..).symm)
  obtain ⟨s, q⟩ := Multiset.le_iff_exists_add.1 m
  have x := (z.fixed_vanishing (O.fixed_prod B.members)).hamming n ⌈B'.radius * n⌉₊
  have y := O.fixed_hamming z B' n
  have p := (z.fixed_vanishing (O.fixed_prod s)).isOver.whole.pow n
  rw [(O.isIdeal z B n).isExact nef x, (O.isIdeal z B n).isExact nef y, ← Spot.share_mul_full _ y.isOver p]
  refine mul_le_mul_of_nonneg_right (Spot.share_mono _ (y.isOver.mul (over_full.2 p)) x.isOver ?_) (by simpa using (div_nonneg (O.isIdeal z B n).1).dot nef)
  rw [q, prod_add, z.vanishing_mul (O.fixed_prod _).isOver (O.fixed_prod _).isOver]
  exact hamming_mul_full_le ..

end RankTwoForms.Origin
