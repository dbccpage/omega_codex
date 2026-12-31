import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.AnalyticApproximation
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Osgood
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.AlgebraicDirectionLines
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.ThetaConfiguration

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Topology SteinbergForms.Theta
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒦 : Ultrafilter ℕ} {ι κ I A Λ : Type} [Finite ι] [Finite κ]
  {𝒳 : I → Circle K 𝒦} {X : ∀ i, (𝒳 i).P.V.K.Sub ι}

theorem algebraic_const (Y : K.Sub ι) : Algebraic σ 𝒳 fun i => (𝒳 i).P.diag Y := fun ε p =>
  let ⟨e, h⟩ := Expr.exists_const (C := ⊤) (fun _ : Unit => Unit) (X := Y) trivial
  have : HasChart fun _ : σ => Unit := ⟨by simpa using .const 1, .of_forall fun _ => inferInstance⟩
  have int : Local.IsInt fun _ : σ => (0 : Matrix Empty Unit Cl) := by fun_prop
  ⟨Unit, inferInstance, fun _ => ⟨fun _ => Unit, fun _ _ => Empty, fun _ _ _ => 0⟩, e, ∅, by simp,
    ⟨fun _ _ _ => int, fun _ => .of_forall fun _ _ => ⟨fun _ => int, fun _ => nofun, fun _ p => ⟨_, univ_mem, .of_forall fun _ => ⟨∅, by simp [p.le]⟩⟩⟩⟩,
    .of_forall fun _ _ _ _ _ => by rw [h]; exact (dist_self _).trans_le p.le⟩

theorem closed_algebraic : Closed (Algebraic σ 𝒳) where
  top := by simpa using fun {ι} [Finite ι] => algebraic_const (σ := σ) (𝒳 := 𝒳) (ι := ι) ⊤
  inf a b _ p := (a _ (half_pos p)).op₂ (b _ (half_pos p)) (· ⊓ ·) (fun _ => Expr.exists_inf) fun _ _ _ _ _ => (dist_inf_inf ..).trans (by linarith)
  map f _ a ε p := (a ε p).map f fun _ _ => (dist_map_le ..).trans
  comap f _ a ε p := (a ε p).op (fun _ X => X.comap f) (fun _ e => (e.exists_comap f).imp fun _ h _ _ => h _ _) fun _ _ => (dist_comap_le ..).trans
  perm g _ a ε p := by
    obtain ⟨J, n, a, e, S, c, m, h⟩ := a ε p
    refine ⟨J, n, a, ⟨e.α, e.g, perm g e.K, trivial⟩, _, c.image g, m, h.mono fun u h i C l d => ?_⟩
    replace h := h i (C.move g⁻¹) (Local.IsLimit.of_equiv l (C.equiv_move _).symm) ((Set.disjoint_image_iff g.injective).1 (by simpa [Set.image_image] using d))
    beta_reduce at h ⊢
    rw [← (perm g).dist_eq] at h
    convert h using 2; simp [Expr.eval, Hom.toPHom]

theorem Algebraic.settles (h : Algebraic σ 𝒳 X) (f : GaussianFoundations.Mat ι κ) : ConvergesWithoutRankLoss (fun i => (𝒳 i).M) f X := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have graph {L : Lin} (X : L.Sub ι) : (X.map (.pair (1 : GaussianFoundations.Mat ι ι) f)).map .snd = X.map f := by ext; simp
  have same {L : Lin} [Tensor L] [ValuedField L] (X : L.Sub ι) (θ) : test θ .snd (X.map (.pair (1 : GaussianFoundations.Mat ι ι) f)) = test θ f X := by
    rw [test, lat, Hom.map_map, ← Lin.Sub.map_inf_comap, comap_ball_of_section .fst (by simp), graph]; rfl
  have t : Tendsto 𝒳 (comap (fun i => (𝒳 i).M) atTop) (shrink K 𝒦) := tendsto_comap_iff.2 tendsto_comap
  replace h (ε p) := (closed_algebraic.map (.pair (1 : GaussianFoundations.Mat ι ι) f) h ε p).exists_psh
  refine ⟨fun θ p => exists_tendsto (fun i => test_nonneg _ _ (mul_pos p (𝒳 i).pos).le) fun ε e => ?_, fun ε e => ?_⟩
  · obtain ⟨J, β, _, _, A, psh, m, near⟩ := h (ε / 26) (by positivity)
    obtain ⟨r, k⟩ := psh.exists_near (𝒦 := 𝒦) (m := m + 1) (ε := ε / 26) p (by positivity)
    replace k := (t.eventually k).mono fun i k => k _ fun u =>
      have q := mul_pos p (𝒳 i).pos; (abs_test_sub_le _ _ _ q).trans ((distMod_le_dist _ _ q).trans (near i u))
    simp only [same, abs_le] at k
    exact k.mono fun _ a => k.mono fun _ b => by linarith
  obtain ⟨J, β, _, _, A, psh, m, near⟩ := h (ε / 7) (by positivity)
  obtain ⟨D, p, k⟩ := psh.exists_depth (𝒦 := 𝒦) (m + 1) (ε := ε / 7) (by positivity)
  refine ⟨D, p, (t.eventually k).mono fun i ⟨u, k⟩ => ?_⟩
  have q := mul_pos p (𝒳 i).pos
  have a := abs_le.1 ((abs_test_sub_le .snd _ _ q).trans ((distMod_le_dist _ _ q).trans (near i u)))
  have b := abs_le.1 ((abs_rk_sub_le_distMod _ _ q).trans ((distMod_le_dist _ _ q).trans ((dist_map_le .snd _ _).trans (near i u))))
  rw [same] at a; rw [graph] at b; linarith

theorem tendsto_lower {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {x : Λ → Family Ω A} (h : ∀ l, ∀ w > 0, ∀ a, Continuous fun ν => (x l w).ker (a, ν)) (T : Test Ω Λ A) :
    Tendsto (fun η => T.count (.id _) (Local.lower η x)) (𝓝 0) (𝓝 (T.count (.id _) x)) := by
  let k (η b a) := (T.part (Local.lower η x) b).ker a
  have c (b a) : Continuous (k · b a) := (h _ _ (T.degree_pos b) _).comp (continuous_const.sub continuous_id)
  have le (u v) := T.count_le_add (.id _) (x := Local.lower u x) (x' := Local.lower v x) (ε := ∑ b, ∑ a, dist (k u b a) (k v b a)) fun b =>
    (Config.below_sum (x (T.label b) (T.degree b)) (fun a => (T.site a, T.order a - u)) fun a => (T.site a, T.order a - v)).mono
      (le_trans (Finset.sum_le_sum fun _ _ => excess_le_dist₂ ..) (Finset.single_le_sum (f := fun b => ∑ a, dist (k u b a) (k v b a)) (fun _ _ => by positivity) (Finset.mem_univ b)))
  clear_value k
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (g := fun η => T.n * ∑ b, ∑ a, dist (k η b a) (k 0 b a)) (fun _ => dist_nonneg) (fun η => ?_)
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)))
  have a := le η 0; have b := le 0 η
  simp only [Local.lower_zero, dist_comm (k 0 _ _)] at a b
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

open SteinbergForms.Local SteinbergForms.Local.Sections SteinbergForms.Leaf
open SteinbergForms.Leaf.Roots hiding root

variable {n : ℕ} [NeZero n] {H Δ : Type} [Group H] [TopologicalSpace H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin n) ℚ_[ℓ]} (𝒮 : Sections σ A toH mat) {o : Fin n}

theorem exists_analytic {U E r W} (h : Levels o U E r W) (g w) : ∃ (C : ℝ) (M : ℕ → 𝒮.Reader (A × ℝ) (Roots Cl) g w),
    Analytic (fun k => ⟨_, _, fun y => (M k).mat y.1⟩) ∧ ∀ (k : ℕ) (y : Disc), (M k).Good y.1 id (W k y) C k := by
  obtain ⟨R, -, wide, c, ρ⟩ := exists_wide
  obtain ⟨C, C1, H⟩ := h.cut R ρ.lt
  have c0 (k) : (ℓ : ℝ)⁻¹ ≤ ‖c k‖ := le_of_pow_le_pow_left₀ (NeZero.ne (ℓ ^ k)) (norm_nonneg _)
    (ρ.pow k ▸ (pow_le_of_le_one inv_p_pos.le inv_p_lt.le (NeZero.ne _)).trans ρ.le)
  have p (k) := inv_p_pos.trans_le (c0 k)
  have I (k y) : ‖(root k y - 1) / c k‖ ≤ 1 ↔ ‖y‖ ≤ R := by
    rw [norm_div, div_le_one (p k), root, apply_le_iff (c0 k), ← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (NeZero.ne (ℓ ^ k)), norm_root_pow, ρ.pow]
  have onto (k) (w : Unit → Cl) (l : ∀ a, ‖w a‖ ≤ 1) : ∃ y : Roots Cl, ‖y‖ ≤ R ∧ ∀ a, (root k y - 1) / c k = w a := by
    obtain ⟨y, e⟩ := exists_apply_one (c := w () * c k + 1) (by
      grw [add_sub_cancel_right, norm_mul, l, one_mul]; exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (ℓ ^ k))).1 (ρ.pow k ▸ ρ.lt))
    have : (root k ((ℓ : ℚ_[ℓ]) ^ k • y) - 1) / c k = w () := by simp [root, NeZero.ne, e, norm_pos_iff.1 (p k)]
    exact ⟨_, (I k _).1 (this ▸ l ()), fun _ => this⟩
  have sat (k) : Saturated {y | ‖y‖ ≤ R} fun (_ : Unit) y => (root k y - 1) / c k := saturated_of_onto (fun _ y => (I k y).2) (onto k)
  have X (k) := H k _ _ (sat k) (fun _ => id) (limits.congr (add_mem (limits.mul ((sat k).isMap.mem _ (Algebra.subset_adjoin ⟨(), rfl⟩)) (limits.const (toC (c k)))) (one_mem _))
    fun y _ => by simp [root, norm_pos_iff.1 (p k)])
  choose M sl G using fun k => 𝒮.readableOn (X k).1 (sat k) (X k).2 C1 g w k
  have mem (y : Disc) := wide y ((Sheets.Zeros.le_half (norm_nonneg _)).1 y.2)
  have mar (k : ℕ) (θ : ℝ) (l : θ ≤ k) (j) : Filling.Chow.Margins (polys k) (Filling.Chow.weak (polys k)) θ fun y => (M k).mat y.1 j := by
    obtain ⟨-, t, a, i, s, e⟩ := sl k j
    simp only [e]
    exact Filling.Chow.margins_of_slow (u := fun _ (y : Disc) => (root k y.1 - 1) / c k) i s
      (fun _ => (polys k).mul_mem (sub_mem (Algebra.self_mem_adjoin_singleton _ _) (one_mem _)) ((polys k).algebraMap_mem (c k)⁻¹))
      (fun _ y => (I k _).2 (mem y)) (fun y => ⟨y, mem y, rfl⟩) l
  exact ⟨_, M, ⟨fun k y j => (mar k k le_rfl j).int y, fun θ => (tendsto_natCast_atTop_atTop.eventually_ge_atTop θ).mono (mar · θ)⟩, fun k y => G k y (mem y)⟩

theorem eventually_tube (o : Fin n) (B b r) : ∀ᶠ u in 𝓝 (1 : ℚ_[ℓ]), ‖u‖ = 1 ∧ ∀ y ≠ 0, tube (linePt o B b (u • y)) r = tube (linePt o B b y) r := by
  obtain ⟨d, z, h⟩ := ((eventually_ne_atTop 0).and (eventually_stretch o b)).exists
  have := NeZero.mk z
  filter_upwards [Metric.closedBall_mem_nhds 1 (pow_pos (inv_pos.2 ell_gt_zero) d)] with u m
  rw [mem_closedBall_iff_norm] at m
  obtain ⟨ne, int⟩ := h 0 u (by simpa using m)
  refine ⟨norm_unit m, fun y z => ?_⟩
  rw [pow_zero, show stretch o (1 : ℚ_[ℓ]) = 1 from (stretch_eq o 1).trans (map_one _), one_mul] at int
  have e : Shtuka.diag o (u • y) = (Shtuka.diag o y).translate (stretch o u).1 := by
    refine Shtuka.ext (funext₂ fun i j => ?_)
    rw [val_stretch _ ne, Shtuka.entry_translate, Fintype.sum_eq_single j fun _ n => by simp [n]]
    by_cases a : i = j <;> by_cases b : j = o <;> simp_all [Shtuka.diag]
  rw [← tube_integral (z := linePt o B b y) (by simp [linePt, Shtuka.base_smul, Shtuka.base_translate, z, Matrix.GeneralLinearGroup.det_ne_zero]) int]
  simp [linePt, e, Shtuka.translate_smul, ← Shtuka.translate_mul]

theorem exists_problem {B b r g} (p : 0 < r) (off : ∀ i, Local.Off (.range (𝒳 i).F.pt) up) {x : ∀ i, Family (𝒳 i).P.V.K A}
    (h : ∀ i, 𝒮.Converges (𝒳 i).P.V (fun _ => g) (fun m => tube (linePt o B b ((𝒳 i).F.pt m)) r) (x i))
    (cont : ∀ i, ∀ w > 0, ∀ a, Continuous fun ν => (x i w).ker (a, ν)) {w} (w0 : 0 < w) :
    ∃ a : ℕ → Local.Problem σ _ Disc, Analytic a ∧ ∀ᶠ u in 𝓝 1, ∀ i, (𝒳 i).IsLimit a u (x i w) := by
  obtain ⟨E, -, L⟩ := levels_spec o B b p
  choose C M an good using exists_analytic 𝒮 L g
  refine ⟨_, an w, (eventually_tube o B b r).mono fun u ⟨unit, same⟩ i => ?_⟩
  obtain ⟨F, eF⟩ := (𝒳 i).F.exists_multiple (c := u) (by rintro rfl; simp at unit) unit.le
  have off' : Local.Off (.range F.pt) up := by
    obtain ⟨a, b⟩ := off i
    simp only [Set.forall_mem_range, norm_up, log_up, norm_toC] at a b
    constructor <;> simpa only [Set.forall_mem_range, norm_up, eF, Pi.smul_apply, Sheets.norm_unit_smul unit, log_up, norm_toC, map_smul log, norm_smul, unit, one_mul]
  have ne (m) : (𝒳 i).F.pt m ≠ 0 := fun e => let ⟨_, p, l⟩ := (off i).off; (l _ ⟨m, e⟩).not_gt (by simpa)
  have lies : 𝒮.Lies o B b r F g (x i) := Converges.lies (by simpa only [eF, Pi.smul_apply, same _ (ne _)] using h i) p off'
  have ex (w) : ∃ c, (𝒳 i).IsLimit (fun k => ⟨_, _, fun y => (M w k).mat y.1⟩) u c := exists_isLimit ..
  choose x' lim using ex
  have conv : 𝒮.Converges (𝒳 i).P.V (fun _ => g) (fun m => levels o B b r m.1 (F.pt m)) x' := fun w =>
    ⟨C w, fun m => ⟨_, _, fun _ => (M w m.1).mat (toDisc (u • (𝒳 i).F.pt m))⟩, fun _ => (an w).int _ _, fun D =>
      ((tendsto_natCast_atTop_atTop.comp ((𝒳 i).P.tendsto_fst.mono_right (𝒳 i).P.free)).eventually_ge_atTop D).mono fun m l => by
        have k := (good w m.1 (toDisc (u • (𝒳 i).F.pt m))).mono le_rfl l
        nth_rw 2 [coe_toDisc_pt unit] at k
        exact eF ▸ ⟨k.1, k.2, k.3, k.4⟩, lim w⟩
  suffices HaveSameType (.id _) (.id _) (fun _ : Unit => x i) fun _ => x' from IsLimit.of_equiv (lim w) (Config.Equiv.symm (this.sameCounts () w0))
  intro T
  have t := tendsto_lower (fun _ => cont i) T
  have k {u v} := below_levels (u := u) (v := v) T (x := fun _ => x i) (x' := fun _ => x') (fun _ => lies) fun _ => conv
  rw [← lower_zero fun _ => x']
  exact le_antisymm (le_of_tendsto (t.mono_left nhdsWithin_le_nhds) (mem_of_superset (Ico_mem_nhdsLT neg_one_lt_zero) fun _ i =>
      ((k i.1 i.2 zero_le_one).1 T.mark).trans (add_zero _).le))
    (ge_of_tendsto (t.mono_left nhdsWithin_le_nhds) (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun _ i => ((k (by simp) i.1 i.2).2 T.mark).trans (add_zero _).le))

theorem family_problem {B b g} (off : ∀ i, Local.Off (.range (𝒳 i).F.pt) up)
    (tame : ∀ i, Local.Tame (.range fun m => linePt o B b ((𝒳 i).F.pt m))) (l)
    (cont : ∀ i, ∀ w > 0, ∀ a, Continuous fun ν => (𝒮.family (𝒳 i).P.V (fun _ => g) (fun m => linePt o B b ((𝒳 i).F.pt m)) l w).ker (a, ν)) {w} (w0 : 0 < w) :
    ∃ a : ℕ → Local.Problem σ _ Disc, Analytic a ∧ ∀ᶠ u in 𝓝 1, ∀ i, (𝒳 i).IsLimit a u (𝒮.family (𝒳 i).P.V (fun _ => g) (fun m => linePt o B b ((𝒳 i).F.pt m)) l w) := by
  obtain ⟨h, b', r, t⟩ := l
  have conv (i) := 𝒮.converges_limit (𝒳 i).P.V (fun _ => g * h) ((tame i).range_translate b') r.exp_pos
  have e (y) : (linePt o B b y).translate b'.1 = linePt o B (b * b') y := by simp only [linePt, Shtuka.translate_smul, Units.val_mul, Shtuka.translate_mul]
  simp only [Local.Sections.family, e] at cont conv ⊢
  obtain ⟨a, an, lim⟩ := exists_problem 𝒮 r.exp_pos off conv (fun i w p a => by
    simpa [Family.scale, Function.comp_def, mul_div_cancel₀] using (cont i _ (div_pos p t.exp_pos) a).comp (continuous_id.div_const t.exp)) (mul_pos t.exp_pos w0)
  exact ⟨_, an.select fun a : A × ℝ => (a.1, t.exp * a.2), lim.mono fun _ h i => Local.IsLimit.comap (h i) fun a : A × ℝ => (a.1, t.exp * a.2)⟩

end SteinbergForms.Canonical.Types
