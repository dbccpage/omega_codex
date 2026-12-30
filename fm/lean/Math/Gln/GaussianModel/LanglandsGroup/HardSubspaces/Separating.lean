import Gln.GaussianModel.LanglandsGroup.HardSubspaces.Flags
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.HardnessEmbedding
import Gln.GaussianModel.LanglandsGroup.HardSubspaces.WidthOfChosenSlots
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.Main

namespace LanglandsGroupTheory.Hard
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.HardSubspace₂.Permutations Finset Equiv Filter Topology
open Maass.HardSubspace₂ (Separating moved width)
open scoped BigOperators

variable {K : Lin} [Tensor K] {α κ I : Type} [Fintype α] [Finite κ] [Fintype I] [DecidableEq I] {Q : Maass.Partition K α} {n T R : ℕ}

theorem hard_leak_pack_le {Φ : K.Sub (α ⊕ Unit)} (h : IsPacking Φ) (q : ∀ A, span Q A = pack Φ (rows K A)) {X S} (o : On S X) (i : On Sᶜ Φ) (σ : α → κ → κ) :
    shuffleExcessLeak Q σ (pack Φ X) ≤ exc ((X.right κ).map (.pull fun p : κ × α => (σ p.2 p.1, p.2))) (X.right κ) / Nat.card α := by
  rw [shuffleExcessLeak_eq, div_eq_mul_inv, ← h.rk_base, ← (h.along κ).excess_pack_eq_mul_rank (On.indep_compl (Class.map _ (Class.right _ o)) (Class.packBase _ i))
    (On.indep_compl (Class.right _ o) (Class.packBase _ i))]
  refine excess_mono₃ (Lin.Map.image_le_iff.2 fun v m => ?_) fun v m => ?_
  · choose x m r using fun k => mem_pack.1 (mem_pow.1 m k)
    refine Lin.Map.mem_preimage.2 (mem_pack.2 ⟨_, ⟨fun p => x p.1 p.2, mem_right.2 m, rfl⟩, mem_packAlong.2 fun k => ?_⟩)
    obtain ⟨y, e⟩ := (h.packs.source fun a => x (σ a k) a).2 (mem_pow.2 fun a => mem_pow.1 ((h.packs.source _).1 ⟨_, r _⟩) a)
    have p a : proj Q {a} (v (σ a k)) = proj Q {a} (y ()) := by
      rw [← sub_eq_zero, ← map_sub, proj_eq_iff, sub_zero, q {a}ᶜ]
      exact ⟨zero_mem _, mem_pack.2 ⟨x (σ a k) - fun a => x (σ a k) a, by simp, by convert sub_mem (r (σ a k)) e; ext (_ | _) <;> rfl⟩⟩
    simpa only [Mat.pull_app, mixPull_apply, p, sum_proj_apply] using e
  · obtain ⟨x, m, r⟩ := mem_pack.1 m
    exact mem_pow.2 fun k => mem_pack.2 ⟨_, mem_right.1 m k, mem_packAlong.1 r k⟩

theorem exists_tested (h : Separating (⊤ : Class K)) (two : Halves K) (packs : (⊤ : SubField K).HasPackings) :
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ᶠ N : ℕ in atTop, ∀ {κ M I : Type} [Fintype κ] [Fintype M] [Fintype I] [Nonempty κ] [Nonempty M]
      (f : κ → (Fin N → Bool) → M) (π : (Fin N → Bool) → Perm I), ∃ (Q : Maass.Partition K _) (X : K.Sub Unit) (u : _ → Bool),
        c / 4 ≤ width (Q.map u) X ∧ Near c ε N Q X f ∧ Small c ε N (2 ^ Fintype.card I) (2 * (shuffledLeakRankExcess Bool Q X π / 2 ^ Fintype.card I)) := by
  classical
  obtain ⟨c, p, h⟩ := exists_moved_swap_ge_and_small h
  refine ⟨c, p, fun ε e => (h (min ε (c ^ 2 / 16)) (by positivity)).mono fun n h κ _ I _ _ _ _ _ f π => ?_⟩
  obtain ⟨g, t⟩ := exists_message_test (K := K) f
  obtain ⟨X, s, w, m, m'⟩ := h ((walshMatrix n).right Unit) g (.pull fun p : (I → Bool) × _ => (p.1 ∘ π p.2, p.2))
  obtain ⟨B, b, d⟩ := t X
  obtain ⟨A, a⟩ := exists_wide_cut two X
  obtain ⟨S, cS, oX, o⟩ := Site.exists_large ((eventually_on X).and (eventually_all.2 fun k => eventually_on (B k)))
  obtain ⟨Φ, φ, i⟩ : ∃ Φ : K.Sub ((Fin n → Bool) ⊕ Unit), IsPacking Φ ∧ On Sᶜ Φ :=
    let ⟨Φ, h, _⟩ := packs (Fin n → Bool); let ⟨g, o⟩ := exists_on_compl cS Φ; ⟨_, h.perm g, o⟩
  obtain ⟨Q, q, k⟩ := exists_packed φ
  refine ⟨Q, pack Φ X, fun a => a ∈ A, ?_, ⟨fun j => pack Φ (B j), fun j _ => k _ _ (b j _), fun j l => ?_⟩, fun j l => ?_⟩
  · have r A : rk (pack Φ X ⊓ span Q A) = rk (X ⊓ rows K A) / 2 ^ n := by
      rw [q, ← φ.packs.pack_inf, φ.rk_pack (by unfold rows; indep)]; simp
    have := w 0 le_rfl
    simp only [Nat.cast_zero, zero_div, Real.zero_rpow p.ne'] at this
    have : 2 * moved X ((walshMatrix n).right Unit) ≤ c / 4 := le_of_mul_le_mul_left (by linarith [min_le_right ε (c ^ 2 / 16)]) p
    have : width (Q.map fun a => decide (a ∈ A)) (pack Φ X) = (rk X - rk (X ⊓ rows K A) - rk (X ⊓ rows K Aᶜ)) / 2 ^ n := by
      simp [width, map_eq_span, r, φ.rk_pack (On.indep_compl oX i), Set.preimage, Set.compl_def]; ring
    linarith
  · simp only [φ.dist_pack (On.indep_compl oX i) (On.indep_compl (o _) i), ← expect_div]
    exact (m.mono p d j (by simpa)).trans (by gcongr; simp)
  · refine (m'.mono p ?_ j (by simpa)).trans (by gcongr; simp)
    grw [shuffledLeakRankExcess, hard_leak_pack_le φ q oX i]; simp [moved, div_div, mul_comm]

theorem hard_leak_completed_le (X S) (π : α → Perm I) {J : Type} [Finite J] (j : I ⊕ I ≃ J) :
    (shuffledLeakRankExcess Bool Q X fun a => j.permCongr (completed S (π a))) ≤ 2 * (2 ^ Fintype.card I * shuffledLeakRankExcess Bool Q X π) := by
  have B := shuffleExcessLeak_le Q X (fun a (c : I → Bool) => c ∘ (π a).symm) id (fun p => Sum.elim p.1 p.2 ∘ j.symm) fun _ _ => rfl
  have A := shuffleExcessLeak_le Q X (fun a (c : I → Bool) => c ∘ π a) (fun c : J → Bool => (fun i => c (j (.inl i)), fun i => c (j (.inr i))))
    (fun p => (fun i => if i ∈ S then p.2 i else p.1 i, fun i => if i ∈ S then p.1 i else p.2 i)) fun _ _ => rfl
  refine le_trans (le_of_eq (congrArg (shuffleExcessLeak Q · X) ?_)) ((leak_comp_le_add ..).trans ((add_le_add B A).trans ?_))
  · funext a c x
    obtain ⟨i | i, rfl⟩ := j.surjective x <;> simp +contextual [completed_inl, completed_inr, apply_ite]
  · grw [show shuffleExcessLeak Q _ X ≤ _ from shuffledLeakRankExcess_symm Q X π]; simp [two_mul]

theorem IsSmoothing.flag {X S F} {π : α → Perm I} (h : IsSmoothing T Q X π S F) (y : I → Fin n → Bool) {o} {C γ ε : ℝ} (card : Fintype.card I = R) (R0 : 0 < R)
    (n0 : 0 < n) (T0 : 0 < T) (γ0 : 0 < γ) (hC : 1 / C ≤ γ) (hT : 2 * √R ≤ C * T) (still : 2 * (2 * (shuffledLeakRankExcess Bool Q X π / 2 ^ R)) ≤ ε)
    (wide : T * (γ * (√R * √n)) ≤ ∑ t ∈ range T, graded Q o (part (fun a i => y (π a i)) S) (F t)) : Nonempty (HardFlag (⊤ : SubField K) C n ε) := by
  have j : I ⊕ I ≃ Fin (R + R) := Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, card])
  have root : √(R + R : ℕ) ≤ 2 * √R := Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt R.cast_nonneg]; norm_cast; omega⟩
  let π' a := j.permCongr (completed S (π a))
  let y' i := (j.symm i).elim y y
  refine nonempty_flag (Q := Q.map π') (y := y') T0 h.anti (fun i k t => ?_) ?_ ?_ ?_
  · let s : Stack Q 1 := ⟨⟨fun _ => ⊤, by simp, by simp⟩, F, by simp, fun _ _ => Indep.top_left.symm, fun _ _ => Indep.top_left.symm, h.anti⟩
    convert s.lowers_completed h.lowers (j.symm i) (j.symm k) t using 1
    simp only [← Laurent.Op.graph_inj, graph_proj, HardSubspace₂.Permutations.span_map, Set.preimage_compl]; simp [π', ← j.eq_symm_apply]
  · rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
  · have e Y : 2 * graded Q o (part (fun a i => y (π a i)) S) Y / √((R + R : ℕ) * n) ≤ meanWidth (Q.map π') y' Y := by
      grw [graded_le Q (w' := fun a i => (completed S (π a) i).elim y y) (v := y) (by simp [completed_inl, apply_ite (Sum.elim y y)]), expect_div]
      refine (Fintype.expect_equiv (j.arrowCongr (.refl _)) _ _ fun σ => ?_).le
      have p : 0 < √((R + R : ℕ) * n) := by positivity
      rw [wd_map, wd, wd, div_eq_inv_mul, ← abs_of_pos (inv_pos.2 p), ← smul_eq_mul, ← MeasureTheory.Measure.integral_comp_mul_right]
      simp only [Function.comp_apply, charge_eq, lt_div_iff₀ p, ← j.sum_comp, part]; simp [π', y']
    refine le_trans ?_ (sum_le_sum fun t _ => e _)
    rw [← sum_div, ← mul_sum, le_div_iff₀ (by positivity)]; grw [hC, Real.sqrt_mul (Nat.cast_nonneg _), root]; linarith
  · simp only [shuffled_eq, shuffledLeakRankExcess, shuffleExcessLeak_map, ← sum_div, ← mul_sum, id]
    grw [sum_le_sum fun t _ => hard_leak_completed_le (Q := Q) (F t) S π j, ← mul_sum, ← mul_sum, h.leak, ← still, pow_add, card]; apply le_of_eq; field_simp

theorem hard_top (sep : Separating (⊤ : Class K)) (two : Halves K) (packs : (⊤ : SubField K).HasPackings) : Hard (⊤ : SubField K) := by
  obtain ⟨c, c0, tests⟩ := exists_tested sep two packs
  obtain ⟨d, d0, signs⟩ := exists_best K (c := c / 4) (by positivity)
  obtain ⟨g, a, g0, small⟩ := exists_constants c0 (d := d ^ 2 / 32) (by positivity)
  obtain ⟨γ, hγ, γ0⟩ : ∃ γ, γ = d / (8 * (2 ^ a : ℕ)) ∧ 0 < γ := ⟨_, rfl, by positivity⟩
  obtain ⟨C, one, C₁, C₂⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop (1 / γ)).and (eventually_ge_atTop (16 / γ ^ 2)))).exists
  refine ⟨C, one, fun η p => Eventually.frequently ?_⟩
  have slow := ((isLittleO_log_rpow_atTop c0).const_mul_left (2 * (8 / c) * 5 ^ c)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 8, eventually_ge_atTop (a * g), slow.eventually_le_const p] with n n8 na slow
  have n0 : 0 < n := by omega
  obtain ⟨N, tests, N₁, N₂⟩ := ((tests (min ((10 / g) ^ c) ((5 / n) ^ c)) (by positivity)).and_eventually <|
    (eventually_ge_atTop (2 ^ n * n)).and (eventually_ge_atTop (⌈(4 / γ ^ 2) ^ 2⌉₊ * n))).exists
  have N0 : 0 < N := lt_of_lt_of_le (by positivity) N₁
  obtain ⟨r, lo, hi⟩ : ∃ r, 4 * N ≤ (r + 1) * 2 ^ n * n ∧ (r + 1) * 2 ^ n * n ≤ 5 * N :=
    ⟨4 * N / (2 ^ n * n), by linarith only [Nat.lt_div_mul_add (a := 4 * N) (b := 2 ^ n * n) (by positivity)],
      by linarith only [N₁, Nat.div_mul_le_self (4 * N) (2 ^ n * n)]⟩
  let I := Fin (r + 1) × (Fin n → Bool)
  have cI : Fintype.card I = (r + 1) * 2 ^ n := by simp [I]
  generalize (r + 1) * 2 ^ n = R at lo hi cI
  have cM : Fintype.card (I × Fin n) = R * n := by rw [Fintype.card_prod, cI, Fintype.card_fin]
  obtain ⟨π, block, code⟩ := exists_code (α := Fin N → Bool) (N := N) (by simpa) (by simp) (lo.trans cM.ge)
  obtain ⟨σ, lists⟩ := exists_lists (K := K) (α := Fin N → Bool) I (2 ^ a) g0
  obtain ⟨Q, X, u, wide, ⟨B, sB, dB⟩, still⟩ := tests (fun ω x t => (π x (σ ω t)).2) π
  have bound {ε M d} (s : Small c ε N M d) {t : ℝ} (k : ℕ) (l : ε ≤ t ^ c) (m : M ≤ 2 ^ k) (n : k / N ≤ t) : d ≤ 8 / c * t ^ c := by
    rw [div_mul_eq_mul_div, le_div_iff₀' c0]; linarith only [s k m, l, Real.rpow_le_rpow (by positivity) n c0.le]
  replace dB := bound dB (a * R + n * (R / g)) (min_le_left ..)
    (by simp only [Fintype.card_fun, cI, Fintype.card_fin, Fintype.card_bool, pow_add, pow_mul, le_rfl]) (by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_cast
      linarith only [hi, Nat.mul_le_mul_left R na, Nat.mul_le_mul_left n (Nat.div_mul_le_self R g)])
  rw [cI] at still
  replace still := bound still R (min_le_right ..) le_rfl (by rw [div_le_div_iff₀ (by positivity) (by positivity)]; exact mod_cast hi)
  obtain ⟨B', sB', dB'⟩ := lists Q (π ·) X B fun ω t => (sB ω).coarse fun x y e => Prod.ext (by rw [block, block]) (congrFun e t)
  have : NeZero n := ⟨n0.ne'⟩
  have big : 1 ≤ γ ^ 2 * √R / 4 := by
    rw [one_le_div four_pos, ← div_le_iff₀' (by positivity)]
    exact Real.le_sqrt_of_sq_le (Nat.ceil_le.1 (Nat.le_of_mul_le_mul_right (by omega) n0))
  obtain ⟨S, F, h, w⟩ := exists_retained Q two (X := X) (π := π) (T := ⌊γ ^ 2 * √R / 4⌋₊) (r := √R * √n) (fun a i => (π a i).2) d0 n0 hγ (by rw [cI]) (by
    convert signs code wide using 1
    · rw [cM]; simp
    · refine Fintype.expect_equiv (Equiv.curry ..).symm _ _ fun σ => congrArg (best Q X) (funext fun a => ?_)
      rw [dot, Fintype.sum_prod_type]; rfl)
    (by rw [cI]; linarith only [Nat.floor_le (zero_le_one.trans big)]) sB' (by push_cast at dB'; linarith only [dB, dB', small])
  refine h.flag Prod.snd cI (cI ▸ Fintype.card_pos) n0 (Nat.floor_pos.2 big) γ0 ((one_div_le (by positivity) γ0).2 C₁) ?_ ?_ w
  · grw [← (Nat.div_two_lt_floor big).le, ← C₂]; apply le_of_eq; field_simp; ring
  · grw [still, le_div_iff₀ (Real.log_pos (by norm_cast; omega)), ← slow, Real.div_rpow (by norm_num) n.cast_nonneg]; apply le_of_eq; dsimp; ring

theorem of_separating [Complete K] {k : SubField K} (sep : Separating k.toClass) (packs : k.HasPackings) (two : ∀ v : K.M, v + v = 0 → v = 0) : Hard k := by
  refine (hard_top (K := k.lin) ?_ two (.of_image k.incl (packs.mono k.range_incl.ge))).map (k.incl.toPartialFieldEmb ⊤) le_rfl fun _ _ X _ => k.incl_mem X
  obtain ⟨c, c0, h⟩ := sep
  refine ⟨c, c0, fun J ε p => (h J ε p).mono fun n h j g => ?_⟩
  obtain ⟨X, m, h⟩ := h j g
  obtain ⟨X, rfl⟩ := k.exists_incl m
  exact ⟨X, trivial, by simpa only [moved, ← Lax.map_right, ← Hom.map_map, Emb.excess_hom_eq] using h⟩

end LanglandsGroupTheory.Hard
