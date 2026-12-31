import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.TameSheafPolynomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RowFunctor

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes GenericFibreTheory.Rational Finset Filter Topology Real ZeroObject FormsAsCovers.Summit.Transport FormsAsCovers.Summit.Transport.Frame
open FormsAsCovers.Summit.Model (dim reach)
open FormsAsCovers.Summit.Model.Over (Kernels AreUniformlyThick)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Shear (tw)
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {h k g v : Deg H} {E F : Y.Cx H} {κ θ x y m n c C K : ℝ} {p q : Deg H → ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem kernels_of_tame {M : Y.Mod H} {w} (sc : Scales w F M) (pos : 0 < w) (t : IsTame h κ (m / w) F) (nef : h ∈ (Y.all.rich H).nef) (i : θ ∈ Set.Ioc 0 1)
    (c : v ∈ (Y.all.rich H).nef) (le : θ • h - v ∈ (Y.all.rich H).nef) {n} (l : n ∈ range (d + 1)) : letI r := (1 + cost d 1) * m * θ ^ κ
    Kernels M (n • h) v r ∧ dim M (n • h + v) ≤ dim M (n • h) + r := by
  have := cost_twist_constant_pos d 1
  have key {s} (j : s ∈ Y.all.sec v) (u : IsUnit s) : _ ≤ (1 + cost d 1) * m * θ ^ κ := (sc.loss_le (h := h) l v s).trans (by
    grw [loss_le_thin (U := injective Y H) ⟨v, s, j, u, rfl⟩ (Tests.Filtration.of_mem ..), thin_le_thinAt nef c le i.2, t.thin i]; exact le_of_eq (by field_simp))
  exact ⟨fun s i u => by linarith [key i u, Model.reach_le_right (a := n • h) (s := s) (sc.3 (n • h + v))],
    let ⟨z, i, u⟩ := Y.exists_central (U := v.1) c; by linarith [key i u, Model.reach_le_left (b := n • h + v) (s := z.1) (sc.3 (n • h))]⟩

theorem areThick_of_tame {I : Type} {l : Filter I} {M : I → Y.Mod H} {F : I → Y.Cx H} {w ε : I → ℝ} {n : ℕ} (am : IsAmple (Y.all.rich H) h) (hκ : κ ∈ Set.Ioc 0 1)
    (m : ∀ i, Scales (w i) (F i) (M i)) (w0 : ∀ i, 0 < w i) (t : ∀ i, IsTame h κ (c / w i) (F i)) (pos : ∀ i, 0 ≤ ε i) (lim : Tendsto ε l (𝓝 0))
    (near : ∀ i a, Dom (Y.all.rich H) ((d + 1 : ℝ) • h) a → w i * irreg (F i) a ≤ ε i ∧ NearEven (M i) a n (ε i)) : AreUniformlyThick l M := fun a η p => by
  obtain ⟨K, K0, u, v⟩ := ((eventually_gt_atTop 0).and ((am.eventually a).and (am.eventually 𝐡))).exists
  have := cost_twist_constant_pos d (K + 1)
  obtain ⟨x, x0, small⟩ := exists_pos_mul_lt p (cost d (K + 1) * ((d + 1) * (9 + 2 * n)))
  have id : Tendsto (fun θ : ℝ => θ * K) (𝓝[>] 0) (𝓝 0) := by simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))).mul_const K
  obtain ⟨δ, δ0, k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((id.eventually_le_const one_pos).and (((tendsto_rpow hκ ((1 + cost d 1) * c)).comp id).eventually_le_const x0))
  refine ⟨min δ x, lt_min δ0 x0, (lim.eventually_le_const x0).mono fun i le θ ⟨θ0, l⟩ s mem big => ?_⟩
  obtain ⟨one, r⟩ := k ⟨θ0, l.trans (min_le_left ..)⟩
  have dom : Dom (Y.all.rich H) ((θ * K) • h) (θ • 𝐡) := (v.smul θ0.le).congr (smul_smul ..) rfl
  have convex : IsConvex (θ • 𝐡 : Deg H).1 := Grand.Limit.Divisors.smul_mem θ0.le H.2
  have := w0 i
  have eq := (m i).loss_eq (a - θ • 𝐡) (θ • 𝐡) s
  conv_lhs at eq => rw [sub_add_cancel]
  grw [Model.Over.loss_eq ((m i).3 _) ((m i).3 _), eq, isoError_le_lossAt, cost_lossAt_le_const_mul_loss am.nef ((u.sub (dom.of_le am.nef one)).congr (add_smul ..).symm rfl),
    mul_left_comm, loss_eq_sum, mul_sum, sum_le_card_nsmul _ _ ((9 + 2 * n) * x) fun j l => ?_]
  · rw [card_range, nsmul_eq_mul]; push_cast; linarith
  obtain ⟨p, q⟩ := dom_row am.nef l le_rfl (dom.of_le am.nef one)
  obtain ⟨ker, grow⟩ := kernels_of_tame (m i) (w0 i) (t i) am.nef ⟨by positivity, one⟩ convex dom.2 l
  have := (near i _ p).2.kernels (m i).3 (pos i) ker convex mem
  grw [lossAt_le_irreg, mul_add, ← (m i).loss_eq]
  rw [Function.comp_apply] at r
  linarith [(near i _ p).1, (near i _ q).1, mul_le_mul_of_nonneg_left (show 1 - ‖Y.fn s‖ ≤ x by linarith [min_le_right δ x]) n.cast_nonneg]

def limitClosureConstantCost (d : ℕ) : ℝ := ((1 + cost d 1) * 2 + 1) * coneLimitCostConstant d (1 + cost d 1)

theorem limitClosureConstantCost_pos (d) : 0 < limitClosureConstantCost d := by have := cost_twist_constant_pos d 1; have := slope_pos d; unfold limitClosureConstantCost coneLimitCostConstant; positivity

set_option maxHeartbeats 800000 in
theorem exists_limit {F : ℕ → Y.Cx H} (big : X.IsBig H) (am : IsAmple (Y.all.rich H) h) (hκ : κ ∈ Set.Ioc 0 1) (l : d + 1 ≤ K) {w : ℕ → ℝ} (w0 : ∀ n, 0 < w n)
    (light : ∀ n, w n ≤ 1) (zero : Tendsto (fun q => w q.1) tripleUltrafilter.1 (𝓝 0)) (neat : ∀ n, IsNearlyRegularComplex (Y.all.rich H) (defects Y H ∅) ((26 * K) • h) 0 (F n))
    (t : ∀ n, IsTame h κ (c / w n) (F n)) : ∃ G : Y.flat.Cx H, IsFine ∅ (K • h) G ∧ IsTame h κ (limitClosureConstantCost d * c) G ∧
      ∀ a, Dom (Y.all.rich H) (K • h) a → Tests.Mods.row G a = G.obj.chi a ∧ Tendsto (fun q => w q.1 * (F q.1).obj.chi a) tripleUltrafilter.1 (𝓝 (G.obj.chi a)) := by
  have K0 : 0 < K := d.cast_add_one_pos.trans_le l
  have c0 : 0 ≤ c := by simpa using (le_div_iff₀ (w0 0)).1 (t 0).nonneg
  have := slope_pos d; have := cost_twist_constant_pos d 1
  have defect := (areSmall_empty (Y := Y)).isDefect am.nef
  have below n : w n * size h (F n) ≤ c := (le_div_iff₀' (w0 n)).1 (t n).size
  have bound {K a} (m : Dom (Y.all.rich H) (K • h) a) n : w n * len ((coh 0 (F n)).obj a) ≤ cost d K * c := by
    have := w0 n; have := cost_twist_constant_pos d K; grw [len_le_row, row_le am.nef m, mul_left_comm, below]
  have wide {a} (m : Dom (Y.all.rich H) (K • h) a) := m.of_le (y := 26 * K) am.nef (by linarith)
  choose M multiple _ even using fun n => exists_scaled (finite_rowsOf (F n)) (w0 n).le (light n)
  have m n : Scales (w n) (F n) (M n) := ⟨(w0 n).le, multiple n, fun _ => QuaternionForms.Rk_ne_top Module.Finite.fg_top _⟩
  have near n a (i : Dom (Y.all.rich H) (K • h) a) : w n * irreg (F n) a ≤ w n ∧ NearEven (M n) a ⌈cost d K * c + 1⌉₊ (w n) := by
    have := w0 n
    refine ⟨mul_le_of_le_one_right this.le ((neat n (wide i)).1.trans zero_le_one), mul_one (w n) ▸
      even n zero_le_one (nearEven_of_lt ?_ ((length_gradedPoints_obj ..).trans_le (ENNReal.ofReal_le_natCast.2 (Nat.le_ceil _)))) ?_⟩
    · exact ((defect _ (.inl rfl)).ofReal ..).trans_lt ((ENNReal.ofReal_lt_ofReal_iff one_pos).2 (((neat n (wide i)).2 _ (.inl rfl)).trans_lt one_pos))
    · grw [(Nat.ceil_lt_add_one (len_nonneg _)).le, mul_add_one, bound i, light n, ← Nat.le_ceil]
  obtain ⟨L⟩ := Model.Over.nonempty_flat (M := fun q => M q.1) big (fun a => let ⟨K, i⟩ := (am.eventually a).exists
    ⟨_, fun q => (ENNReal.ofReal_toReal ((m _).3 a)).ge.trans (ENNReal.ofReal_le_natCast.2 ((((m _).dim_eq a).trans_le (bound i _)).trans (Nat.le_ceil _)))⟩)
    (areThick_of_tame am hκ (fun _ => m _) (fun _ => w0 _) (fun _ => t _) (fun _ => (w0 _).le) zero fun q a i => near q.1 a (i.of_le am.nef l))
  obtain ⟨R⟩ := L.rounding (am.smul K0) fun 𝔸 _ a i => by
    have k n := (m n).gap_le fun p l => (neat n ((i p l).congr (smul_smul ..) rfl)).1
    exact squeeze_zero (fun _ => (k _).1) (fun q => (k _).2.trans (by simp)) tendsto_const_nhds
  have first {n} (j : n ∈ range (d + 1)) := (dom_row (v := 0) am.nef j l (.zero (by simpa using am.nef))).1
  have kernels θ (i : θ ∈ Set.Ioc (0 : ℝ) 1) n (j : n ∈ range (d + 1)) : Kernels L.mod (n • h) ((θ / 2) • h) ((1 + cost d 1) * c * θ ^ κ) := by
    obtain ⟨δ, δ0, nef⟩ := id am
    have p := half_pos i.1
    refine kernels_flat L (fun _ => (w0 _).le) zero (fun q => (near q.1 _ (first j)).2) big (mul_pos p δ0)
      (am.smul p).nef fun q => (kernels_of_tame (m _) (w0 _) (t _) am.nef i (am.smul i.1).nef (by simp) j).1.anti ((m _).3 _) ?_
    rw [show θ • h - ((θ / 2) • h + (θ / 2 * δ) • (convex P).polar H) = (θ / 2) • (h - δ • (convex P).polar H) by module]
    exact (Y.all.rich H).nef.smul_mem p.le nef
  have total {f : ℕ → ℝ} {y} (l : ∀ n ∈ range (d + 1), f n ≤ y) : ∑ n ∈ range (d + 1), f n ≤ (d + 1) * y := by simpa using sum_le_card_nsmul _ _ _ l
  have small : size h R.cx ≤ (d + 1) * c := (size_eq_sum ..).trans_le <| total fun n j => (R.row_eq (first j)).trans_le <| le_of_tendsto' (L.tendsto_dim _) fun q => by
    have := w0 q.1
    grw [(m _).dim_eq, len_le_row, ← below q.1, size_eq_sum, ← single_le_sum (fun _ _ => Tests.Mods.row_nonneg) j]
  have tame : IsTame h κ (limitClosureConstantCost d * c) R.cx := by
    rw [limitClosureConstantCost, mul_assoc]
    refine .of_thin hκ am.nef one_le_two (by grw [small, coneLimitCostConstant, ← sub_nonneg]; ring_nf; positivity) fun θ i => ?_
    have := i.1; have := size_nonneg h R.cx
    grw [R.thinAt_le am l (half_pos i.1).le (by linarith [i.2]) (by positivity) (kernels θ i), small, (half_le_self i.1.le).trans (le_rpow hκ i), coneLimitCostConstant, ← sub_nonneg]
    ring_nf; positivity
  refine ⟨R.cx, ⟨R.regular fun _ => id, tame.isThick hκ am, R.isOver (fun a i => isOver_flat L (fun _ => (w0 _).le) zero fun q => (near q.1 a i).2) nofun⟩, tame, fun a i => ?_⟩
  rw [R.chi_eq i]
  exact ⟨R.row_eq i, (L.tendsto_dim a).congr fun q => by rw [(m _).dim_eq, sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_chi_le ..).trans (neat q.1 (wide i)).1))]⟩

theorem exists_merge {I : Type} [Fintype I] {F : I → Y.Cx H} (nef : h ∈ (Y.all.rich H).nef) (f : ∀ i, IsFine ∅ h (F i)) (k : I → ℕ) :
    ∃ G, IsNearlyRegularComplex (Y.all.rich H) (defects Y H ∅) h 0 G ∧ (∀ a, G.obj.chi a = ∑ i, k i * (F i).obj.chi a) ∧ ∀ μ : Y.Cx H → ℝ, IsSize μ → μ G ≤ ∑ i, k i * μ (F i) := by
  classical
  have defect := (areSmall_empty (Y := Y)).isDefect nef
  obtain ⟨s, rfl⟩ : ∃ s : Multiset I, (s.count ·) = k := ⟨(Finsupp.equivFunOnFinite.symm k).toMultiset, by simp⟩
  induction s using Multiset.induction with
  | empty => exact ⟨0, .zero defect, fun a => by simpa using (GenericFibreTheory.Test.additive_chi a).zero (isZero_zero (Y.Cx H)), fun μ s => by simp [s.zero]⟩
  | cons i s ih =>
    obtain ⟨G, n, chi, le⟩ := ih
    have t := IsExt.biprod G (F i); have n' := (f i).isNearlyRegularComplex_of_isFine (k := h) (v := 0) areSmall_empty (.zero (by simp))
    refine ⟨G ⊞ F i, fun a m => ⟨(Robustness.Ranks.irreg_ext t a).trans (add_nonpos (n m).1 (n' m).1), fun δ j =>
      ((defect δ j).stray_sum (Ordinary.spaces _ _ [] 0) G (F i) a).trans (add_nonpos ((n m).2 δ j) ((n' m).2 δ j))⟩,
      fun a => (GenericFibreTheory.Test.additive_chi a t).trans ?_, fun μ s => (s.le_add t).trans ?_⟩ <;> simp [Multiset.count_cons, add_mul, sum_add_distrib, chi, *]

theorem IsSmall.limit [NeZero d] {p : ℕ → Deg H → ℝ} (s : ∀ n, IsSmall Y ∅ h (26 * K) κ x m (p n)) (big : X.IsBig H) (am : IsAmple (Y.all.rich H) h) (hκ : κ ∈ Set.Ioc 0 1)
    (l : d + 1 ≤ K) : ∃ f, IsPoly f ∧ IsSlight X h κ (2 * x) (2 * limitClosureConstantCost d * m) f ∧ ∀ a, Dom (Y.all.rich H) (K • h) a → Tendsto (p ·.1 a) tripleUltrafilter.1 (𝓝 (f a)) := by
  choose I _ F u c fine eq small tame using s
  have zero : Tendsto (fun q : ℕ × ℕ × ℕ => 1 / (q.1 + 1 : ℝ)) tripleUltrafilter.1 (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).comp tendsto_stage
  choose N large huge using fun n : ℕ => exists_ge_ge (n + 1 : ℝ) ((n + 1) * ∑ i, size h (F n i))
  have N0 n : 0 < N n := n.cast_add_one_pos.trans_le (large n)
  have half (v : ∀ n, I n → ℝ) (pos : ∀ n i, 0 ≤ v n i) (le : ∀ n i, v n i ≤ |u n i|) : ∃ f, IsPoly f ∧ IsSmall Y.flat ∅ h K κ x (limitClosureConstantCost d * m) f ∧
      ∀ a, Dom (Y.all.rich H) (K • h) a → Tendsto (fun q => ∑ i, v q.1 i * (F q.1 i).obj.chi a) tripleUltrafilter.1 (𝓝 (f a)) := by
    choose G neat chi sum using fun n => exists_merge ((Y.all.rich H).nef.smul_mem (by linarith [d.cast_nonneg (α := ℝ)]) am.nef) (fine n · |>.1) fun i => ⌊N n * v n i⌋₊
    replace sum (n) {μ} (s : IsSize μ) : μ (G n) ≤ N n * ∑ i, |u n i| * μ (F n i) := by
      grw [sum n μ s, mul_sum]; refine sum_le_sum fun i _ => ?_
      have := s.nonneg (F n i); have := pos n i; have := N0 n; grw [Nat.floor_le (by positivity), le, mul_assoc]
    obtain ⟨E, f, t, lim⟩ := exists_limit (c := m) (w := fun n => 1 / N n) big am hκ l (fun n => one_div_pos.2 (N0 n)) (fun n => div_le_one_of_le₀ (le_trans (by simp) (large n)) (N0 n).le)
      (squeeze_zero (fun _ => (one_div_pos.2 (N0 _)).le) (fun _ => one_div_le_one_div_of_le (by positivity) (large _)) zero) neat
      fun n θ i => by
        have := i.1; have := N0 n
        grw [Transport.gauge, thinAt, sum n (isSize_thin ..), sum n (isSize_size h), div_div_eq_mul_div, div_one, ← tame n, mul_comm _ (N n), mul_left_comm, ← mul_add, mul_assoc,
          mul_sum, sum_mul, ← sum_add_distrib]
        gcongr with j; grw [mul_assoc, ← (fine n j).2 θ i, Transport.gauge]; linarith only
    have first {n} (j : n ∈ range (d + 1)) := lim _ (dom_row (v := 0) am.nef j l (.zero (by simpa using am.nef))).1
    refine ⟨_, .chi E, ⟨Unit, inferInstance, fun _ => E, 1, _, fun _ => ⟨f, t⟩, by simp, ?_, by simp⟩, fun a i => ?_⟩
    · suffices size h E ≤ x by simpa
      rw [size_eq_sum, sum_congr rfl fun _ j => (first j).1]
      refine le_of_tendsto' (tendsto_finsetSum _ fun _ j => (first j).2) fun q => ?_
      have := N0 q.1
      grw [← mul_sum, one_div, inv_mul_le_iff₀ (by positivity), ← small q.1, ← sum _ (isSize_size h), size_eq_sum]
      exact sum_le_sum fun n j => by
        linarith [(abs_le.1 (abs_chi_le (G q.1) (n • h))).2, len_le_row 0 (n • h) (G q.1),
          (neat q.1 (dom_row (v := 0) am.nef j (by linarith [d.cast_nonneg (α := ℝ)]) (.zero (by simpa using am.nef))).1).1]
    refine (lim a i).2.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun ⟨n, _⟩ => ?_) (mul_zero (cost d K) ▸ zero.const_mul _))
    have := N0 n; have := cost_twist_constant_pos d K
    have each (j) : |1 / N n * (⌊N n * v n j⌋₊ * (F n j).obj.chi a) - v n j * (F n j).obj.chi a| ≤ 1 / N n * (cost d K * size h (F n j)) := by
      have e := sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_chi_le ..).trans ((fine n j).1.regular.irreg (i.of_le am.nef (by linarith [d.cast_nonneg (α := ℝ)]))).le))
      have k := Nat.abs_floor_sub_le (mul_nonneg (N0 n).le (pos n j))
      rw [show 1 / N n * (⌊N n * v n j⌋₊ * (F n j).obj.chi a) - v n j * (F n j).obj.chi a = 1 / N n * ((⌊N n * v n j⌋₊ - N n * v n j) * (F n j).obj.chi a) by field_simp]
      grw [abs_mul, abs_mul, abs_of_pos (by positivity), k, one_mul, e, abs_of_nonneg (len_nonneg _), len_le_row, row_le am.nef i]
    dsimp only
    grw [Real.dist_eq, chi, mul_sum, ← sum_sub_distrib, abs_sum_le_sum_abs, sum_le_sum fun j _ => each j, ← mul_sum, ← mul_sum, (le_div_iff₀' n.cast_add_one_pos).2 (huge n)]
    exact le_of_eq (by field_simp)
  obtain ⟨f, a, s, lf⟩ := half (fun n i => max (u n i) 0) (by simp) (by simp [le_abs_self])
  obtain ⟨g, b, t, lg⟩ := half (fun n i => max (-u n i) 0) (by simp) (by simp [neg_le_abs])
  refine ⟨_, a.add (b.smul (-1)), ((s.add (t.smul _)).mono (by simp [two_mul]) (by simp [two_mul, add_mul])).isSlight am.nef (by linarith [d.cast_nonneg (α := ℝ)]), fun a i => ?_⟩
  simpa [eq, ← sum_sub_distrib, ← sub_mul, ← sub_eq_add_neg] using (lf a i).sub (lg a i)

end FormsAsCovers.Summit.Products.Rough
