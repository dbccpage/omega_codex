import Gln.GaussianModel.SteinbergForms.HodgeMetric.RationalSections.NearlyRationalLattices
import Gln.GaussianModel.SteinbergForms.Variety.Stars
import Gln.GaussianModel.SteinbergForms.Variety.Generic
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FractionRing.AlgebraicFunctions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.SmallDenominators

noncomputable section

namespace SteinbergForms.Cover.Rational
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology Lin.Sub Filling
open SteinbergRankThree (Bop)

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {G : DimGroup} [MulAction G P] {V : Variety K G P} {M : Frame K G P} {ε δ r : ℝ} {S : Set Site}

theorem bezout (m : M ∈ V.frames) (e : 0 < ε) : ∀ᶠ β in G.thin, ∀ X ≤ M.space, ∀ᶠ x in V.generic, M.unit * β.area * (rk X / rk M.space - ε) ≤ exc X (M.K x β) := by
  have v₀ := G.vol_pos M.width_pos
  have u₀ := M.unit_pos
  have lim : Tendsto (fun β : Cell G => V.bound • β.peak) G.thin (𝓝 0) := by simpa using Cell.tendsto_peak_thin.const_smul V.bound
  filter_upwards [V.thin_fits m, Cell.thin_ne_zero, Cell.tendsto_star_thin.eventually (Cell.thin_support V.nhd_mem),
    ((Continuous.tendsto' (f := fun p => 2 * (G.vol (M.width + 2 * p) - G.vol M.width) + (G.vol M.width - G.vol (M.width - p))) (by fun_prop) 0 0
      (by simp)).comp lim).eventually_lt_const (mul_pos e v₀)] with β f ne star small X l
  have rank (x) : exc X (M.K x β) = exc (Frame.block (fun _ : Unit => M) (fun _ => β) x) (X.right Unit) + (rk X - rk M.space + M.unit * β.area) := by
    rw [← V.exc_K f x, excess_of_ge₂ (M.K_le ..), excess_swap₂, Frame.block, ← Lin.Sub.right]; simp; ring
  obtain ⟨c, t, top⟩ : ∃ c, Tendsto (fun x => exc X (M.K x β)) V.generic (𝓝 c) ∧ ∀ x, exc X (M.K x β) ≤ c := by
    simp only [rank]
    exact ⟨_, (V.tendsto_excess₂ (fun _ : Unit => f) (X.right Unit)).add_const _, fun x => add_le_add (le_ciSup (f := fun x => exc (Frame.block _ _ x) _)
      ⟨_, Set.forall_mem_range.2 fun _ => (excess_le_rk₂ ..).trans (rk_le_card _)⟩ x) le_rfl⟩
  refine t.eventually_const_le (not_le.1 fun no => ?_)
  have s : V.IsStar M (ι := Empty) nofun nofun := ⟨m, fun i => by simpa using (M.width_pos i).le, nofun, nofun, nofun⟩
  have key := Stars.transfer s (w := M.width) (p := V.bound • β.peak) (φ := nofun) (Y := X) (c := c) (by simp) (by simp) f.wide f ne star nofun nofun
    (by simpa [Stars.spaces]) (by simpa [Stars.kernels])
  simp only [Stars.jets, Stars.spaces, Finset.univ_eq_empty, Finset.prod_empty, Finset.inf_empty, inf_top_eq, excess_of_ge₂ l, mul_one, Function.comp] at key small
  obtain ⟨x, x₁, eq⟩ : ∃ x ≤ 1, rk X = x * rk M.space := ⟨_, div_le_one_of_le₀ (rk_mono l) (rk_nonneg _), (div_mul_cancel₀ _ (by rw [M.rk_space]; positivity)).symm⟩
  rw [eq, M.rk_space] at key no
  rw [mul_div_cancel_right₀ _ (by positivity)] at no
  have mono : G.vol M.width ≤ G.vol (M.width + 2 * V.bound • β.peak) := G.vol_mono (M.width_pos · |>.le) fun i => by
    simpa using mul_nonneg (zero_le_one.trans V.one_le_bound) (mul_nonneg two_pos.le (β.peak_nonneg i))
  have μ₀ := mul_pos u₀ (Cell.area_pos.2 ne)
  nlinarith [mul_le_mul_of_nonneg_left no (v₀.le.trans mono), mul_lt_mul_of_pos_left small μ₀,
    mul_nonneg μ₀.le (mul_nonneg (sub_nonneg.2 mono) (by linarith : 0 ≤ 1 - x + ε))]

variable [SteinbergRankThree.Datum]

theorem exists_pair (s : S.Countable) : ∃ c d : Bop K, c.On Sᶜ ∧ d.On Sᶜ ∧ ‖c‖ ≤ 1 ∧ ‖d‖ ≤ 1 ∧ ∀ {a b : Bop K}, a.On S → b.On S →
    (∀ t, len (a.lattice ⊔ b.lattice) (ball t) = 2 * len (a * c + b * d).lattice (ball t)) ∧ rk ((Bop.val a).range ⊔ (Bop.val b).range) = 2 * (a * c + b * d).rank := by
  obtain ⟨Q⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Bool) s
  refine ⟨Q.w true, Q.w false, Q.on_w _, Q.on_w _, Q.norm_w _, Q.norm_w _, fun {a b} p q => ?_⟩
  have ca := (p.commute Q.on_q disjoint_compl_right).eq; have cb := (q.commute Q.on_q disjoint_compl_right).eq
  have e : (a * Q.w true + b * Q.w false).lattice = (Bop.val Q.q).act (a.lattice ⊔ b.lattice) := by
    rw [act_sup, ← Bop.lattice_mul, ← Bop.lattice_mul, ← ca, ← cb]
    have l (i) := Bop.lattice_mul_le (a * Q.w true + b * Q.w false) (Q.norm_u i)
    have k (a : Bop K) (i) : (a * Q.w i).lattice ≤ (a * Q.q).lattice := by simpa [mul_assoc, Q.q_w] using Bop.lattice_mul_le (a * Q.q) (Q.norm_w i)
    exact ((Bop.lattice_add_le ..).trans (sup_le_sup (k ..) (k ..))).antisymm (by simpa [add_mul, mul_assoc, Q.w_u, Q.w_u_ne, and_comm] using l)
  have l (t) : len (a.lattice ⊔ b.lattice) (ball t) = 2 * len (a * Q.w true + b * Q.w false).lattice (ball t) := by
    rw [e, ← Reduction.ValuationRanks.Valuations.diag_unit (τ := Bop.val Q.q), FilledFibreForms.len_diag_proj Q.on_q Q.norm_q Q.q_q (Class.sup _ p.lattice q.lattice)
      (a.lattice_within.sup b.lattice_within), ← mul_assoc, show 2 * Q.q.rank = 1 by simpa using Q.rank_q, one_mul]
  have := tendsto_nhds_unique (tendsto_len_div_atTop _ (a.lattice_within.sup b.lattice_within))
    (by simpa only [l, mul_div_assoc] using (tendsto_len_div_atTop _ (a * Q.w true + b * Q.w false).lattice_within).const_mul 2)
  exact ⟨l, by simpa only [Hom.map_sup, Bop.span_lattice, Bop.rank] using this⟩

variable {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {e : Y.Pt → Bop K} {D : Filling.Divisor n}

theorem value_pair (m : e ∈ Y.forms D) (o : Off Y.sites e) (i : Y.gauss.Vanishes D (Y.gauss.height D) e) {B} (l : B ≤ ball 0) (off : Lies Y.sitesᶜ B) :
    (∀ t, len (B ⊔ (Y.gauss.value e).lattice) (ball t) = Y.gauss.mean fun y => len ((B ⊔ (e y).lattice) ⊓ ball 0) (ball t)) ∧
      rk (span B ⊔ (Bop.val (Y.gauss.value e)).range) = Y.gauss.mean fun y => rk (span B ⊔ (Bop.val (e y)).range) := by
  obtain ⟨p, op, rfl⟩ : ∃ p : Bop K, p.On Y.sitesᶜ ∧ p.lattice = B := by
    obtain ⟨a, -, e, o⟩ := exists_act_lat_off Y.countable off l.within
    obtain ⟨q, oq, a₁, a₂, range⟩ := Bop.exists_proj_off Y.countable (Lies.span off)
    rw [← range, ← Bop.IsProj.lattice ⟨by simpa, a₂⟩, Bop.lattice, ← act_comp] at e
    obtain ⟨p, eq⟩ := exists_bop_val_eq (e.trans_le l).within
    exact ⟨p, by rw [Bop.On, eq]; exact Class.HasMap.comp o oq, by rw [Bop.lattice, eq, e]⟩
  obtain ⟨S, s, oe⟩ := Y.exists_on m
  obtain ⟨T, t, sub, a, b⟩ := Site.exists_large ((Site.eventually_subset (Y.countable.union s)).and ((eventually_on (Bop.val p).graph).and
    (eventually_on (Bop.val (Y.gauss.value e)).graph)))
  obtain ⟨c, d, oc, od, nc, nd, h⟩ := exists_pair (K := K) t
  replace oc : (p * c).On Y.sitesᶜ := op.mul (oc.mono (by sites)); replace od : d.On Y.sitesᶜ := od.mono (by sites)
  have m₁ := Y.forms_mono (le_sup_left (b := D + 0)) (Y.const_mem (p * c))
  have m₂ := Y.forms_mono (le_sup_right (a := 0)) (Y.mul_mem m (Y.const_mem d))
  have o₂ := o.mul (b := fun _ => d) fun _ => od
  have val := Y.gauss.value_add m₁ m₂ (fun _ => oc) o₂
  rw [Y.gauss.value_const oc, Y.gauss.value_mul m (Y.const_mem d) o fun _ => od, Y.gauss.value_const od] at val
  have k (y) := h a ((oe y).mono (by sites))
  have int {b : Bop K} (h : b.lattice ≤ ball 0) : (p * c + b * d).lattice ≤ ball 0 :=
    (Bop.lattice_add_le ..).trans (sup_le ((Bop.lattice_mul_le _ nc).trans l) ((Bop.lattice_mul_le _ nd).trans h))
  refine ⟨fun t => ?_, ?_⟩
  · rw [(h a b).1, ← FilledFibreForms.lenIn_eq (int (by simpa using (Y.gauss.vanishes_iff_value m o).1 i)), ← val, Y.gauss.lenIn_value _ _ (add_mem m₁ m₂) (.add (fun _ => oc) o₂),
      Frames.List.length, ← Weight.const_mul]
    refine Weight.congr_ae _ (i.ae.mono fun y j => ?_)
    rw [sub_self] at j
    rw [inf_eq_left.2 (sup_le l j), (k y).1, ← FilledFibreForms.lenIn_eq (int j)]; rfl
  · simp only [Bop.span_lattice, (h a b).2, (k _).2, ← val, Y.gauss.rank_value (add_mem m₁ m₂) (.add (fun _ => oc) o₂), Weight.const_mul]; rfl

theorem eventually_balanced {Q : K.Sub Unit} {A : Y.Pt → K.Sub Unit} (near : HodgeMetricFramesVote.Approx Y {Y.gauss.mean} A) (s : S.Countable) (d : Disjoint Y.sites S) (oQ : On S Q)
    (oA : ∀ y, On S (A y)) (r₀ : 0 ≤ r) (r₁ : r ≤ 1) (δ₀ : 0 < δ) (h : ∀ X ≤ Q, r * rk X - δ ≤ Y.gauss.mean fun y => exc X (A y)) :
    ∀ᶠ θ in atTop, ∀ B ≤ lat Q, r * len B (twist θ (lat Q)) - θ * (4 * δ) ≤ Y.gauss.mean fun y => len B (twist θ (lat Q) ⊔ sub (A y)) := by
  obtain ⟨D, e, i, o, close⟩ : ∃ D e, Y.gauss.Vanishes D (Y.gauss.height D) e ∧ Off Y.sites e ∧ (Y.gauss.mean fun y => dist (Bop.val (e y)).range (A y)) ≤ δ := by
    obtain ⟨D, κ, _, a, m, l⟩ := near.spanned (half_pos δ₀)
    obtain ⟨c, k⟩ := Y.gauss.exists_column (a := a) (b := (0 : Matrix Unit Unit _)) (⟨_, m · ·⟩) (fun _ _ => zero_mem _) (half_pos δ₀)
    have me : (∑ j, a () j * fun _ => c j ()) ∈ Y.forms D := sum_mem fun j _ => Y.mul_mem' (m _ j) (Y.const_mem _)
    obtain ⟨t, i⟩ := Y.gauss.exists_vanishes me
    obtain ⟨T, cT, o⟩ := Y.exists_on me
    obtain ⟨g, f, off⟩ := exists_copy s (cT.mono (Set.sdiff_subset (t := S))) Y.countable Set.disjoint_sdiff_right
    refine ⟨D, _, ((i.perm g).vanishes_power_mul (Y.gauss.height D - t)).mono (by simp), Off.pw.mul (HodgeMetricFramesVote.off_smul o (Set.disjoint_right.2 ?_)), le_trans ?_
      ((add_le_add (sub_le_comm.1 k) l).trans (by simp))⟩
    · rintro _ ⟨x, m, rfl⟩; by_cases h : x ∈ S
      exacts [by rw [f x h]; exact Set.disjoint_right.1 d h, Set.disjoint_right.1 off ⟨x, ⟨m, h⟩, rfl⟩]
    rw [← Weight.map_sub, ← Weight.map_add]
    refine Weight.mono _ fun y => ?_
    nth_rw 1 [← On.fixed (oA y) f]
    have le : (Bop.toMap (a.map (· y) * c)).range ≤ (Bop.toMap (a.map (· y))).range := by
      rw [Bop.toMap_mul, Lin.Map.range, Lin.Map.image_comp]; exact Lin.Map.image_mono _ le_top
    rw [← Bop.span_lattice, Pi.mul_apply, FilledFibreForms.lattice_power_mul, span_twist, Pi.smul_apply, Bop.lattice_perm, span_move, Emb.dist_eq, Bop.span_lattice,
      show Bop.val _ = Bop.toMap (a.map (· y) * c) by ext; simp [Bop.toMap_apply, Matrix.mul_apply],
      show Bop.toMap ((0 : Matrix Unit Unit (Y.Pt → Bop K)).map (· y)) = 0 by ext; simp [Bop.toMap_apply]]
    grw [dist_triangle _ (Bop.toMap (a.map (· y))).range, dist_of_le le]; simp [rk_le_one]
  obtain ⟨U, u, dU, sub, oe⟩ : ∃ U : Set Site, U.Countable ∧ Disjoint Y.sites U ∧ S ⊆ U ∧ ∀ y, (e y).On U := have ⟨T, c, t⟩ := Y.exists_on i.mem
    ⟨S ∪ T ∩ Y.sitesᶜ, s.union (c.mono (by simp)), by sites, by simp, fun y => On.inr ((t y).inter (o y))⟩
  have ov : (Y.gauss.value e).On (Y.sites ∪ U) := (FilledFibreForms.Rep.jets Y.gauss 0).on (a := ⟨e, ⟨_, i.mem⟩, o⟩) oe
  have rank : rk (Bop.val (Y.gauss.value e)).range = Y.gauss.mean fun y => rk (Bop.val (e y)).range := Y.gauss.rank_value i.mem o
  obtain ⟨l, hall⟩ := exists_isGeneral (N := (⊤ : K.Sub Unit)) Y.countable u dU (Class.top _) r₀ (by simpa)
  have := hall.neBot
  obtain ⟨W, ⟨-, rW, oW⟩, big⟩ := (hall.mem.and (hall.hall_one (On.mono oQ sub) (Class.HasMap.image ov (Class.top _)) δ₀)).exists
  replace big : r * rk Q - 3 * δ + rk (Bop.val (Y.gauss.value e)).range < rk (span (lat W * lat Q ⊔ (Y.gauss.value e).lattice)) := by
    have le := hallSub_le (S := Y.sites) (N := ⊤) (r := r) (X := Q) (J := (Bop.val (Y.gauss.value e)).image ⊤)
    have off := hallSub_off (N := ⊤) (r := r) (J := (Bop.val (Y.gauss.value e)).image ⊤) (On.mono oQ d.subset_compl_left)
    rw [hallRank] at big
    generalize hallSub Y.sites ⊤ r Q _ = F at le off big
    have a := (value_pair i.mem o i (lat_le_ball F) (lies_lat.2 off)).2
    have b := (h F le).trans (Weight.mono _ fun y => (excess_triangle₄ _ (Bop.val (e y)).range _).trans (add_le_add le_rfl (excess_le_dist₂ ..)))
    simp only [Hom.map_sup, span_mul, span_lat, Bop.span_lattice, exc, pow_unit, inf_top_eq, Weight.map_add, Weight.map_sub, inf_comm W] at a b big ⊢
    linarith
  have WQ : lat W * lat Q ≤ ball 0 := by simpa using mul_le_ball (lat_le_ball W) (lat_le_ball Q)
  have wv := (Y.gauss.value e).lattice_within
  filter_upwards [(tendsto_len_div_atTop _ (WQ.within.sup wv)).eventually_const_le big, eventually_gt_atTop 0] with θ big θ₀ B le
  obtain ⟨T, sT, cT, oW⟩ := On.exists_countable oW
  suffices ∀ B ≤ lat Q, Lies (Y.sites ∪ T)ᶜ B → r * len B (twist θ (lat Q)) - θ * (4 * δ) ≤ Y.gauss.mean fun y => len B (twist θ (lat Q) ⊔ Data.sub (A y)) by
    obtain ⟨g, f, off⟩ := exists_move s (Y.countable.union cT) (by sites) B
    have fix : move g (lat Q) = lat Q := by rw [move_lat, On.fixed oQ f]
    simpa only [← len_move g B, Hom.map_sup, move_twist, fix, move_sub, On.fixed (oA _) f] using this _ (fix ▸ move_le_move_iff.2 le) off
  intro B le off
  have B₀ := le.trans (lat_le_ball Q)
  have a : len (lat W * lat Q ⊔ (Y.gauss.value e).lattice) (ball θ) ≤ r * (θ * rk Q - len B (twist θ (lat Q))) + len (B ⊔ (Y.gauss.value e).lattice) (ball θ) := by
    have p : lat W * lat Q ≲ lat W * (B ⊔ twist θ (lat Q)) := Within.rfl.mul (by within)
    have q : lat W * (B ⊔ twist θ (lat Q)) ≤ B ⊔ ball θ := by grw [lat_mul, inf_le_right, twist_lat, inf_le_right]
    grw [len_triangle (lat W * lat Q ⊔ (Y.gauss.value e).lattice) (B ⊔ ball θ ⊔ (Y.gauss.value e).lattice) (ball θ), len_sup_right (lat W * lat Q) (B ⊔ ball θ),
      len_mono_right _ q p, len_mul_right (lat W) (lat Q) (B ⊔ twist θ (lat Q)),
      sup_right_comm B, len_sup, fibreRank_lat, rW]
    have := len_eq_of_le_left le (twist θ (lat Q))
    rw [len_twist_self _ θ₀.le, span_lat] at this; rw [this, add_sub_cancel_right]
  have b := Y.gauss.mean.mono (f := fun y => len ((B ⊔ (e y).lattice) ⊓ ball 0) (ball θ))
    (g := fun y => θ * (rk (Bop.val (e y)).range + dist (Bop.val (e y)).range (A y)) + len B (twist θ (lat Q) ⊔ Data.sub (A y))) (fun y => by
      have w := (e y).lattice_within
      rw [← len_sup, ← len_split (Data.sub (A y ⊔ (Bop.val (e y)).range)) le_sup_right]
      refine add_le_add ((len_mono_left (Y := lat (A y ⊔ (Bop.val (e y)).range)) (le_inf inf_le_right (inf_le_of_left_le (sup_le inf_le_right (ball_le_ball θ₀.le)))) _).trans ?_) ?_
      · grw [len_lat_ball _ θ₀.le, dist_comm, ← excess_le_dist₂, exc, add_sub_cancel]
      · rw [len_sup_of_le le_sup_left]
        refine (len_mono_left inf_le_left _).trans ((len_sup_of_le (le_sup_of_le_right (span_le_iff.1 (by rw [Bop.span_lattice]; exact le_sup_right)))).trans_le ?_)
        exact len_mono_right _ (sup_le_sup (by simp [twist_lat]) (sub_le_sub_iff_le.2 le_sup_left)))
    (by fun_prop) (.add (by fun_prop) (bdd_len (by within) fun _ => le_sup_left))
  rw [(value_pair i.mem o i B₀ (by sites)).1] at a
  rw [Weight.map_add, Weight.const_mul, Weight.map_add, ← rank] at b
  rw [le_div_iff₀ θ₀] at big; nlinarith

theorem thin_balanced {pt : Y.Pt → P} (m : M ∈ V.frames) (d : Disjoint Y.sites M.sites) (generic : Tendsto pt Y.gauss.mean.ae V.generic)
    (near : ∀ β, HodgeMetricFramesVote.Approx Y {Y.gauss.mean} fun y => M.K (pt y) β) (e : 0 < ε) :
    ∀ᶠ β in G.thin, ∀ᶠ θ in atTop, Pure.Balanced Y.gauss.mean M.space (fun y => M.K (pt y) β) (M.unit * β.area) (lat M.space) θ ε := by
  filter_upwards [bezout m (by positivity : 0 < ε / 4), V.thin_fits m, Cell.thin_ne_zero] with β h f ne
  have μ₀ := mul_pos M.unit_pos (Cell.area_pos.2 ne)
  obtain ⟨x⟩ := V.nonempty
  refine (eventually_balanced (r := M.unit * β.area / rk M.space) (δ := M.unit * β.area * (ε / 4)) (near β) M.countable d M.on_space (fun _ => M.on_K ..)
    (div_nonneg μ₀.le (rk_nonneg _)) (div_le_one_of_le₀ (V.exc_K f x ▸ excess_le_rk₂ ..) (rk_nonneg _)) (by positivity) fun X l => ?_).mono fun θ k B l => by
      linear_combination k B l
  exact le_of_eq_of_le (by simp; ring) (Y.gauss.mean.mono_ae (generic.eventually (h X l)))

end SteinbergForms.Cover.Rational
