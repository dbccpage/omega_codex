import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.ThinEdgeNumber

noncomputable section
namespace SteinbergForms.Crossing.Diagonal
open GaussianFoundations GaussianFoundations.Galois Maass Topology Filling
open RankTwoForms hiding window
open Filter hiding curry
open Function (curry)
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std volume hodge poles)
open Sections (Mapping Acting)
open Lifting.Nets (window)

variable [SteinbergRankThree.Datum] {K : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {G : DimGroup} {μ : Mapping G Y} {U W : Set Site}
  {H D D' : Filling.Divisor n} {ε Θ : ℝ} {S : Bool → Set Site} {q : Bool → ℕ} [∀ c, NeZero (q c)] {Z : Bool → Y.Pt → Bool}
set_option linter.unusedSectionVars false

theorem exists_small_parameters {δ : Bool → ℝ} (p : 0 < ε) (l : ε ≤ 1) (z : 0 < Θ) (d : ∀ c, 0 < δ c) (N) : ∃ θ φ σ η, (∀ c, θ ≤ δ c) ∧ σ ≤ ε ∧ ∀ v > 0, Small v ε Θ θ φ σ η N := by
  have tiny (c : ℝ) {ε} (p : 0 < ε) := (Continuous.tendsto' (f := (c * ·)) (by fun_prop) 0 0 (mul_zero _)).eventually_le_const p
  obtain ⟨θ, θ₀, a, b, c, e⟩ := ((eventually_le_nhds one_pos).and ((tiny 2 z).and ((tiny 8 (mul_pos z p)).and (eventually_all.2 fun c => eventually_le_nhds (d c))))).exists_gt
  obtain ⟨φ, φ₀, f⟩ := (tiny 4000 (mul_pos θ₀ p)).exists_gt
  obtain ⟨σ, σ₀, g, h, i⟩ := ((eventually_le_nhds p).and ((eventually_le_nhds φ₀).and (tiny (2806 * (N * N)) (mul_pos φ₀ φ₀)))).exists_gt
  exact ⟨θ, φ, σ, _, e, g, fun _ v => ⟨⟨v, θ₀, σ₀, mul_pos σ₀ σ₀, p⟩, ⟨l, a, b, c, f, h, le_rfl⟩, i⟩⟩

theorem volume_hodge (k : ℕ) (c) : volume (hodge n (k • c)) = k ^ (2 * (n - 1)) * volume (hodge n c) := by
  rw [← Divisor.volume_smul k.cast_nonneg, hodge, hodge, ← map_smul]; congr 2; ext; simp

theorem beta_volume (κ : ℝ) (k q r : ℕ) : (Lifting.beta n q fun a => Lifting.beta n r fun b => κ * volume (hodge n (k • (a + b)))) =
    κ * k ^ (2 * (n - 1)) * ((-1) ^ (n - 1) * (n - 1).factorial ^ 2 * ∑ j ∈ Finset.range n, (q : ℝ) ^ j * r ^ (n - 1 - j)) := by
  have e (a b : Deg) : volume (hodge n (a + b)) = ∏ i, (a i + b i : ℝ) ^ (n - 1) := by simp [Divisor.volume, hodge, add_nonneg, mul_pow]
  have lin (q) (c : ℝ) (f : Deg → ℝ) : Lifting.beta n q (fun a => c * f a) = c * Lifting.beta n q f := map_smul (Lifting.beta n q) c f
  simp only [volume_hodge, ← mul_assoc κ, lin, e]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  exact congrArg _ (beta_beta m q r)

theorem eventually_large (X : Filling.Divisor n) (N : Deg) (p : 0 < ε) : ∀ᶠ k : ℕ in atTop, ∀ c ≤ N, volume (X + hodge n (k • c)) ≤ volume (hodge n (k • c)) + k ^ (2 * (n - 1)) * ε := by
  obtain ⟨x, le⟩ := Finite.exists_le (deg X)
  filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat x).eventually (eventually_volume n (deg (hodge n N)) p), eventually_gt_atTop 0] with k h z c l
  replace z : (0 : ℝ) < k := Nat.cast_pos.2 z
  rw [← smul_inv_smul₀ z.ne' (X + _), Divisor.volume_smul z.le, volume_hodge k, ← mul_add]
  refine mul_le_mul_of_nonneg_left (h _ _ ⟨fun _ => by simp [hodge], fun i => by simpa [hodge] using l i⟩ fun i => ?_) (by positivity)
  grw [← le i]; simp [hodge, z.ne', div_eq_inv_mul, add_comm]

theorem exists_wide (X : Filling.Divisor n) (p : 0 < ε) : ∃ F ≥ 0, volume (X + F) < volume F * (1 + ε) :=
  have s := Filling.Divisor.ample_std (n := n)
  let ⟨_, a, b⟩ := ((eventually_gt_atTop 0).and ((s.tendsto_volume X).eventually_lt_const (lt_add_of_pos_right 1 p))).exists
  ⟨_, smul_nonneg a.le (Divisor.std_nonneg zero_le_one), (div_lt_iff₀' (s.smul a).volume_pos).1 b⟩

theorem one_lt_width (h : μ.Wide D) (i) : 1 < μ.framed.width (deg D) i := by
  have a := μ.width_mono (h.big 0 n.zero_le) i
  have b : 1 ≤ μ.size 0 := μ.V.one_le_bound.trans (le_sup_right.trans Cycle.le_reach)
  simp only [Mapping.orders, map_nsmul, map_smul, μ.width_eq, Pi.smul_apply] at a
  simp only [nsmul_eq_mul, smul_eq_mul, Pi.one_apply] at a
  exact a.trans_lt' (one_lt_mul (Nat.one_le_cast.2 (pow_pos (NeZero.pos n) _)) (one_lt_mul (by simp) (by linarith)))

theorem exists_end {π : Equiv.Perm Site} (h : H.Ample) (le : Y.sites ⊆ W) (fix : ∀ s ∉ W, π s = s) (u : U.Countable) (l : W ⊆ U) : ∃ E : End Y H, E.π = π ∧ E.home = W ∧ Disjoint U E.spare := by
  have : Nonempty (Fin (Y.dim H)) := Fin.pos_iff_nonempty.1 (by simpa using ((mul_pos Y.unit_pos h.volume_pos).trans_eq (Y.rk_frame H).symm).trans_le (rk_le_card _))
  obtain ⟨P⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Fin (Y.dim H)) u
  obtain ⟨T, t, o⟩ := exists_on_family fun i => (Bop.val (Sum.elim P.u P.w i)).graph
  exact ⟨⟨π, W, T \ U, le, fix, Set.disjoint_sdiff_right.mono_left l, (u.mono l).union (t.mono Set.sdiff_subset),
    { P with on_u i := On.compl (On.inter (o (.inl i)) (P.on_u i)) disjoint_compl_left, on_w i := On.compl (On.inter (o (.inr i)) (P.on_w i)) disjoint_compl_left }⟩,
    rfl, rfl, Set.disjoint_sdiff_right⟩

theorem thin_fork {P : Type} [MulAction G P] {V : Variety K G P} {M N T : Frame K G P} (m : M ∈ V.frames) (a : N ∈ V.frames) (b : T ∈ V.frames) (d : Disjoint M.sites (N.sites ∪ T.sites))
    (d' : Disjoint N.sites T.sites) {c} (lt : G.vol (N.width + M.width + T.width) < c) : ∀ᶠ ψ : Cell G in G.thin, ∀ᶠ γ : Cell G in G.thin,
    exc (N.space ⊓ M.space ⊓ T.space) (N.D M γ ⊓ T.space ⊔ N.space ⊓ M.D T ψ) ≤ N.unit * T.unit * ψ.area * c * (M.unit * γ.area) := by
  have t := (Cell.tendsto_peak_thin (G := G)).prodMap (Cell.tendsto_peak_thin (G := G))
  rw [← nhds_prod_eq] at t
  filter_upwards [(t.eventually (((Continuous.tendsto' (f := fun p : Width × Width => G.vol (M.width + (N.width + V.bound • p.2 + (T.width + V.bound • p.1)))) (by fun_prop) (0, 0) _
    (by simp [add_assoc, add_left_comm])).eventually_le_const lt).and (eventually_all.2 fun i =>
      (Continuous.tendsto' (f := fun p : Width × Width => (V.bound • (p.2 + p.1)) i) (by fun_prop) (0, 0) 0 (by simp)).eventually_le_const (M.width_pos i)))).curry, V.thin_fits b] with ψ h f
  filter_upwards [h, Cell.tendsto_star_thin.eventually (V.thin_fits a)] with γ ⟨vol, wide⟩ g
  have k := V.star_le (T := M) (L := (cond · N T)) (α := (cond · γ.star ψ)) ⟨m, by simpa only [Fintype.sum_bool, cond, Cell.peak_star] using! wide, Bool.rec f g,
    Bool.rec (d.mono_right le_sup_right) (d.mono_right le_sup_left), by simpa [Pairwise] using ⟨d'.symm, d'⟩⟩
  simp only [Fintype.sum_bool, Fintype.prod_bool, cond, Cell.peak_star, Cell.area_star] at k
  refine le_trans ?_ (k.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vol M.unit_pos.le)
    (mul_nonneg (mul_nonneg N.unit_pos.le γ.area_nonneg) (mul_nonneg T.unit_pos.le ψ.area_nonneg))).trans_eq (by ring)))
  rw [sup_comm, ← sup_inf_assoc_of_le _ (inf_le_of_right_le (Frame.D_le_right ..)), Twigs.excess_inf_eq_of_le₂ inf_le_right, inf_sup_assoc_of_le _ (Frame.D_le_left ..),
    inf_comm _ (_ ⊔ _), Twigs.excess_inf_eq_of_le₂ (inf_le_of_left_le inf_le_left)]
  exact excess_mono₃ (by simp [inf_assoc, inf_left_comm]) (by simp)

set_option maxHeartbeats 600000 in
theorem eventually_last (A : ∀ c, Acting (S c) (q c) Y (Z c)) (μ : Mapping G Y) : ∀ᶠ V in atTop, ∃ b ≥ (1 : ℝ), ∀ (B : ScaledJetEmbedding A) {D D' : Filling.Divisor n} {ε c : ℝ} {M : Frame K G μ.P},
    letI F := D + poles n (μ.Φ M.width); letI X (d : Bool × Fin 2 → ℕ) := hodge n (B.k • (curry d true + curry d false))
    (B.E true).Faces (B.E false) → (∀ k, n ≤ Divisor.deg D k) → Divisor.Ample D' → Divisor.deg (B.div true F fun _ => V + n) ≤ Divisor.deg (B.H true) → Divisor.deg (B.div false D' fun _ => V + n) ≤ Divisor.deg (B.H false) →
    M ∈ μ.var.frames → Disjoint B.sites M.sites → 0 < ε → (∀ d ∈ window _ (V + n), volume (F + D' + X d) ≤ volume (X d) + ε) → (0 : ℝ) ≤ c → ∀ g, ∀ᶠ α in G.thin, ∀ x,
    letI κ := (B.E false).mass μ α * (B.E true).unit; letI P d := (B.E true).pair μ (B.div true F d) α g (B.E false) (B.div false D' d)
    B.Holds V (P · |>.1) (P · |>.2) x (c * (κ * ε)) → (∀ d ∈ window _ (V + n), κ * (volume (X d) - ε) ≤ exc (P d).1 (P d).2) → ∀ᶠ γ : Cell G in G.thin,
    B.Holds V (B.whole true D D' M.space) (B.null μ true D D' M.space ⊥ M (M.translate g) γ α.star) (M.unit * γ.area * x) (M.unit * γ.area * (b * ((c + 3) * (κ * ε)))) := by
  filter_upwards [eventually_absorb A μ] with V ⟨b, one, absorb⟩
  refine ⟨b, one, fun B D D' ε c M faces wide ample thick thick' mem off pos vol c₀ g => ?_⟩
  have amp (d) : (B.div true D d).Ample := fun k => ((Nat.cast_pos.2 (NeZero.pos n)).trans_le (wide k)).trans_le (Divisor.deg_le (B.le_div _ D d) k)
  have amp' (d) : (B.div false D' d).Ample := fun k => (ample k).trans_le (Divisor.deg_le (B.le_div _ D' d) k)
  have more (d) : deg (B.div true D d) ≤ deg (B.div true (D + poles n (μ.Φ M.width)) d) := by simpa using μ.nonneg (M.width_pos · |>.le)
  have : Nonempty (Frame K G μ.P) := ⟨M⟩
  choose! N frame using fun d (m : d ∈ window _ (V + n)) => (B.E true).exists_frame μ.framed (amp d) ((more d).trans ((Divisor.deg_le (B.div_mono _ _ m)).trans thick))
  choose! T frame' using fun d (m : d ∈ window _ (V + n)) => (B.E false).exists_frame μ.framed (amp' d) ((Divisor.deg_le (B.div_mono _ _ m)).trans thick')
  have full := μ.V.subset_full (μ.var.subset mem)
  have alg := μ.framed.algebraic (μ.var.subset mem); have alg' : Cover.Algebraic Y μ.φ.pt (M.translate g) := fun _ => alg _
  have fork (d) (m : d ∈ window _ (V + n)) := thin_fork full (frame d m).mem (μ.V.full.translate_mem (frame' d m).mem g⁻¹)
    (((B.off _ off).mono_left (frame d m).sites.le).union_left ((B.off _ off).mono_left (frame' d m).sites.le)).symm (faces.2.mono (frame d m).sites.le (frame' d m).sites.le)
    (c := Y.unit * (volume (hodge n (B.k • (curry d true + curry d false))) + 2 * ε) / μ.framed.degree) (by
      rw [lt_div_iff₀' μ.framed.degree_pos, Frame.translate_width, (frame d m).width, (frame' d m).width, ← μ.width_add, ← map_add, ← map_add,
        ← μ.framed.rk_frame ((amp' d).add_left ((amp d).nonneg.trans (more d))), Y.rk_frame, add_add_add_comm, ← Divisor.hodge_plus, ← smul_add]
      exact mul_lt_mul_of_pos_left (by linarith only [vol d m, pos]) Y.unit_pos)
  filter_upwards [(Minors.Modules.tendsto_conj g⁻¹).eventually ((window _ _).eventually_all.2 fork), Cell.thin_ne_zero, Cell.tendsto_star_thin.eventually
    ((μ.V.full.thin_fits full).and ((window (Bool × Fin 2) (V + n)).eventually_all.2 fun d _ => μ.framed.thin_fits (amp' d)))] with α fork zero ⟨f, f'⟩ x holds ranks
  have κ₀ := mul_pos (mul_pos (show 0 < (B.E false).mass μ α from mul_pos (B.E false).rk_Q_pos (mul_pos μ.framed.degree_pos (Cell.area_pos.2 zero))) (B.E true).unit_pos) pos
  refine (absorb B true (C := fun d => (B.E false).R (B.div false D' d)) (Γ := fun _ => ⊥) (T := (T · |>.translate g⁻¹)) (ψ := (g⁻¹⁻¹ • α).about g⁻¹) wide thick mem
    (B.countable.mono (B.subset false)) off (off.mono_left (B.subset _)) (B.apart.mono_left le_sup_left) le_rfl
    (fun d m => ⟨On.inl (End.on_R ..), Class.bot _, bot_le, fun _ => (frame' d m).algebraic _, le_sup_of_le_left (frame' d m).sites.le⟩) (B.kept_R false D')
    (fun γ => B.kept_null (D := D) (D' := D') (ψ := γ) (γ := α.star) μ true (B.kept_const (On.compl M.on_space off)) (B.kept_const (Class.bot _)) alg alg' off off)
    (fun d m => by rw [faces.val_eq (frame' d m), inf_bot_eq, bot_sup_eq]; exact inf_le_left) (fun d m => ?_) (mul_pos (add_pos_of_nonneg_of_pos c₀ three_pos) κ₀)
    (holds.mono (y := x) (by rw [sub_self, abs_zero]; linarith only [κ₀]) fun _ _ => ⟨rfl, rfl⟩)).mono fun γ h => h.mono (by rw [sub_self, abs_zero, add_zero]) fun _ _ => ⟨inf_assoc .., rfl⟩
  filter_upwards [fork d m, μ.framed.thin_fits (amp d), μ.V.full.thin_fits full] with γ count a b
  have left := (frame d m).tie alg (B.off _ off) a b
  have right : M.D ((T d).translate g⁻¹) ((g⁻¹⁻¹ • α).about g⁻¹) = _ :=
    .trans (by simp [Frame.D_translate_left M, Frame.D_translate_right M, Cell.translate_about]) ((frame' d m).tie alg' (B.off _ off) (f' d m) (f.translate g))
  have eq : B.null μ true D D' M.space ⊥ M (M.translate g) γ α.star d = (N d).D M γ ⊓ (T d).space ⊔ (N d).space ⊓ M.D ((T d).translate g⁻¹) ((g⁻¹⁻¹ • α).about g⁻¹) := by
    conv_rhs => rw [← inf_eq_right.2 ((N d).D_le M γ), ← inf_eq_right.2 (M.D_le ..), left, right, Frame.translate_space, (frame d m).space, (frame' d m).space]
    rw [ScaledJetEmbedding.null, inf_bot_eq, bot_sup_eq]; rw [ScaledJetEmbedding.whole, Bool.not_true]; ac_rfl
  refine ⟨(inf_assoc ..).ge.trans' (sup_le inf_le_left (sup_le inf_le_left inf_le_left)), ?_, ?_⟩ <;> rw [eq]
  · rw [left, (frame d m).space]; exact sup_le (le_sup_of_le_right inf_le_left) (le_sup_of_le_left le_sup_right)
  conv_lhs => rw [← (frame d m).space, ← (frame' d m).space]
  refine count.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg M.unit_pos.le γ.area_nonneg))
  have r := ranks d m; have z := mul_nonneg c₀ κ₀.le
  rw [Frame.translate_unit, (frame d m).unit, (frame' d m).unit, ← mul_div_assoc, div_le_iff₀' μ.framed.degree_pos]
  simp only [mul_assoc μ.framed.degree, End.mass, End.unit, Cell.area_about, Cell.area_translate] at r z ⊢
  exact mul_le_mul_of_nonneg_left (by linarith only [r, z]) μ.framed.degree_pos.le

end SteinbergForms.Crossing.Diagonal
