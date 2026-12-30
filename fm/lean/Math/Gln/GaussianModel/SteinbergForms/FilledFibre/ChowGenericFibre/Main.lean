import Gln.GaussianModel.SteinbergForms.FilledFibre.ChowGenericFibre.RegularForm
import Gln.GaussianModel.SteinbergForms.FilledFibre.Chow.PatternStep
import Gln.GaussianModel.SteinbergForms.Local.SlowVariation.Defs
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.CoordinateContinuity

noncomputable section
namespace SteinbergForms.Filling.Chow
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Set MeasureTheory MulOpposite Stokes Stokes.Make
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small IsProj power)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Pt Setting Rim Roots)
open scoped Pointwise NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G] [TopologicalSpace G]
  [MeasureSpace G] {L : Setting K (m + 1) Γ G} {b : Stage.Back L} {A : Leaf.Annulus} {Y : Set (Pt (m + 1))} {Q : Problem K (m + 1) G} {c : Rim}
  {α β κ θ δ ε η μ w N : ℝ}
open Limit (Common Outline Level Levels)
variable [IsTopologicalGroup G] [WeaklyLocallyCompactSpace G] [SigmaCompactSpace G] [(m + 1).AtLeastTwo] {I O : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)]
  {out : I → O} {C : Common L} {Z : Levels C 𝒰 out} (R : Z.Orders) {y : O → Roots SteinbergRankThree.Half.Cl} (hy : ∀ o, (Z.outline o).area.centre = Roots.up (y o))
  (V : ValuedPow 𝒰 1 K) [IsScaled V] {a : I → G × Pt (m + 1) → Bop K}

variable (Z c) in
structure _root_.SteinbergForms.Filling.Limit.Levels.OnCircle : Prop where
  home : ∃ b : Stage.Back L, C.leaves ⊆ b.home
  tendsto : Tendsto (fun i => (Z.plan i).area.centre) 𝒰 (generic c)

theorem exists_holds (C : Common L) (c : Rim) : ∃ A : Leaf.Annulus, ∃ μ > 0, A.Holds μ c := by
  obtain ⟨X, -, h⟩ := (((nonempty_stock C.two (Classical.ofNonempty : Stage.Back L)).some.out (V := {c}) (by simp)).and_eventually (Eventually.filter_mono lists_le
    (Setting.eventually_generic (p := fun _ z => ‖z.base - c.centre‖₊ = c.size c.centre) (by simpa using (tendsto_generic c).eventually (generic_mem c c.centre))))).exists
  obtain ⟨j, -⟩ := Finset.nonempty_of_sum_ne_zero ((X.sum_share 1).trans_ne (by simp))
  obtain ⟨A, x, y, z⟩ := Leaf.Potential.exists_annulus { gauss m with centre := c.centre, depth := c.depth / 2, pos := half_pos c.pos }
    (nnnorm_pos.2 ((X.affinoid j).bounded.log_ne (X.point_mem j).2))
  have k (e) (i : e ∈ A.holes) : Leaf.pw (e.2 - 0) < c.size e.1 := lt_of_not_ge fun l => (z e i _ <| sub_sub_sub_cancel_right _ e.1 c.centre ▸ Leaf.nn_sub_le
    ((h j _ (X.point_mem j).2).trans_le (by simpa [Rim.size] using le_sup_right.trans l)) (by simpa using le_sup_left.trans l)).false
  obtain ⟨μ, p, l⟩ := (Eventually.and (Ioo_mem_nhdsGT (half_pos (Rat.cast_pos.2 c.pos))) (A.holes.eventually_all.2 fun e i =>
    ((Limit.continuous_power₂.comp (continuous_sub_left (e.2 : ℝ))).continuousWithinAt (s := Ioi 0)).eventually_le_const (k e i))).exists
  exact ⟨A, μ, p.1, max_le (by simp [x]) (Leaf.negPower_anti (by rw [y]; push_cast; linarith [p.2])), l⟩

theorem range_of_lattice {K : Lin} [Tensor K] [ValuedField K] {a p : Bop K} {t} (h : p.lattice = ball t) : (a * p).val.range = a.val.range := by
  rw [← Bop.span_lattice, Bop.lattice_mul, h, ← add_zero t, ← twist_ball, act_twist, span_twist]; exact a.span_lattice

theorem limited_frac {W D x} (h : R.Frac (1, 0) W D a) (i : x ∈ points 𝒰 Z.disc W) : Limited 𝒰 fun i => a i (x i) := by
  obtain ⟨⟨S, -, s⟩, E, p, n, -, w⟩ := h
  refine ⟨⟨S, s.1, fun _ => s.2 ..⟩, _, show ∀ᶠ i in 𝒰, Deep (-5 - (Finsupp.linearCombination ℝ (limOrd 𝒰 x) D + 1)) (a i (x i)) from ?_⟩
  filter_upwards [w, Z.mem_set i, (n.comb fun l k => Z.based.tendsto_ord i.1 i.2 (.inl k)).eventually_le_const (lt_add_one _)] with j w k l
  exact (w.deep _ k).mono (by rw [Outline.weight_gauss _ (((Z.plan j).inner ..).1.log_ne k.1), Limit.ordAt]; linarith [(Z.plan j).margin_lt_one])

theorem Rounds.exists_form (h : Rounds Q α κ ε w N 𝒰 Z a) : ∃ q ∈ Z.scene.regular (w • border m), α - ε ≤ ((R.twigs hy).filled V).gauss.rank (limFun V q) ∧
    (∀ x ∈ points 𝒰 Z.disc (wallsOf (coords m)), (Limited 𝒰 fun i => q i (x i)) ∧ limFun V a x ∣ limFun V q x) ∧
      ∀ᶠ x in Z.stages.large V, (limFun V q x).val.range = (limFun V a x).val.range := by
  classical
  have sub := support_wallsOf.2 (border_smul_mem (W := coords m) w)
  have std : (Divisor.std (m + 1) 1).support ⊆ wallsOf (coords m) := fun l i => mem_wallsOf.2 (fence_wallsOf (coords m) ▸ (Limit.hasPoles_std 1).mem l i)
  have zero : Z.cross (1, 0) (1, 0) (w • border m) = 0 := tendsto_nhds_unique (Z.tendsto_height _ _) <| tendsto_const_nhds.congr' <| by
    filter_upwards [pieces_walls Z, Z.point_pieces (1, 0) fun i => (Z.level i).first _] with i x k
    rw [Level.height, Outline.weight_gauss _ ((Setting.Listing.affinoid ..).bounded.log_ne (Setting.Listing.point_mem ..).2), ordAt_eq_low,
      low_eq_zero (x _ k) (border_smul_mem w), neg_zero]
  have deep : Deep 0 (Z.stages.value V (1, 0) a) := Z.stages.deep_value V h.clear.mem fun j =>
    ge_of_tendsto (x := 𝓝[<] 0) (f := fun t : ℝ => (ℓ : ℝ) ^ (-t)) (continuous_const.rpow continuous_neg fun _ => .inl Leaf.ell_gt_zero.ne').continuousWithinAt
      (eventually_nhdsWithin_of_forall fun t l => norm_limitBoundedOperator_le V (h.deep j t l))
  obtain ⟨p, u, P, H⟩ := (R.twigs hy).exists_quotient_on V (A := Unit) (v := (1, 0)) ⟨std, std, fun _ => ⟨h.clear, sub⟩⟩ fun _ => deep.mono (neg_nonpos.2 zero.ge)
  obtain ⟨q, F, null⟩ := H ()
  have eq (x) (i : x ∈ points 𝒰 Z.disc (wallsOf (coords m))) : limFun V q x = limFun V a x * limFun V p x := by
    have x₁ := (h.clear.clear x i).1; have x₂ := limited_frac R (Levels.Orders.Frac.mono P (by simpa)) i
    simp only [limFun]
    rw [eq_comm, ← sub_eq_zero, ← limitBoundedOperator_mul V x₁ x₂, ← limitBoundedOperator_sub V (x₁.mul x₂) (limited_frac R (Levels.Orders.Frac.mono F (Finset.union_subset sub std)) i)]
    exact Limit.limitBoundedOperator_of_null V (null x i)
  have range : ∀ᶠ x in Z.stages.large V, (limFun V q x).val.range = (limFun V a x).val.range := by
    filter_upwards [Z.stages.pts_large V (wallsOf (coords m)), Z.stages.unit_large V u] with x i e using eq x i ▸ range_of_lattice e
  refine ⟨q, Levels.Orders.Frac.mem F, (ge_of_tendsto (Z.stages.tendsto_len_value V (1, 0) h.clear.mem 1) h.long).trans ?_, fun x i =>
    ⟨limited_frac R (Levels.Orders.Frac.mono F (Finset.union_subset sub std)) i, _, eq x i⟩, range⟩
  grw [deep.len_le zero_le_one, sub_zero, one_mul, Bop.count_le_rank, Z.stages.rank_value V _ h.clear.mem]
  exact ((Z.stages.mean (1, 0)).congr_ae (f := fun x => (limFun V q x).rank) (g := fun x => (limFun V a x).rank)
    (range.filter_mono (Z.stages.ae_le_large V _) |>.mono fun _ => congrArg rk)).ge

theorem Rounds.range (h : Rounds Q α κ ε w N 𝒰 Z a) {x} (i : x ∈ points 𝒰 Z.disc (wallsOf (coords m))) : ∃ u, Q.AddsSmallColength 𝒰 N κ ε x u ∧ Limited 𝒰 u ∧
    (∀ i, Q.new * u i = u i ∧ ‖u i‖ ≤ 1 ∧ (u i).On Q.freeᶜ) ∧ limitBoundedOperator V u ∣ limFun V a x ∧ limFun V a x ∣ limitBoundedOperator V u := by
  obtain ⟨u, t, c, l, o, e⟩ := h.cheap x i
  have k := (h.clear.clear x i).1
  exact ⟨u, c, l, o, ⟨_, (limitBoundedOperator_congr V (e.mono fun _ e => by simp [e]) k (l.mul (.const (power K t)⁻¹.1))).trans (limitBoundedOperator_mul V l (.const _))⟩, _,
    (limitBoundedOperator_congr V e l (k.mul (.const _))).trans (limitBoundedOperator_mul V k (.const _))⟩

theorem range_of_dvd {K : Lin} [Tensor K] [ValuedField K] {a p : Bop K} : a ∣ p → p.val.range ≤ a.val.range := fun ⟨q, e⟩ =>
  e ▸ (Lin.Map.image_comp q.val a.val ⊤).trans_le (Lin.Map.image_mono _ le_top)

theorem Problem.Fills.nonneg (h : Q.Fills univ α κ) : Q.Fills univ α (max κ 0) := fun Y s t C => (h Y s t C).imp fun _ h Θ => (h Θ).imp fun _ => .imp_right <| .imp fun _ =>
  .imp_right fun h g z i => (h g z i).imp fun _ ⟨a, b, c, d, h⟩ => ⟨a, b, c, d, fun u x y j k θ p Λ n => (h u x y j k θ p Λ n).trans (by have := p.1; gcongr; simp)⟩

theorem Problem.AddsSmallColength.of_max {x : I → G × Pt (m + 1)} {u} (h : Q.AddsSmallColength 𝒰 N (max κ 0) ε x u) (f : Q.Fills univ α κ) (bd : Leaf.Bounded Y) (mem : ∀ᶠ i in 𝒰, (x i).2 ∈ Y)
    (p : 0 ≤ N) (l : ε ≤ β) : Q.AddsSmallColength 𝒰 N κ β x u := fun C => by
  obtain ⟨⟨F, h⟩, Φ, f⟩ := And.intro (h C) (f.member (mem_univ Q))
  obtain ⟨E, e, k⟩ := exists_ge_ge 0 (Φ (Y ∩ univ) C)
  replace k := f.old bd k
  refine ⟨F + E, fun θ o => ?_⟩
  filter_upwards [h θ o, mem] with i h mem Λ n
  have := (len_nonneg ..).trans (k _ ⟨mem, trivial⟩ _ _ (by positivity) Λ n)
  grw [h Λ n, l]; rcases max_choice κ 0 with e | e <;> rw [e] <;> linarith

theorem _root_.SteinbergForms.Filling.Limit.Levels.OnCircle.bounded (h : Z.OnCircle c) {x : I → G × Pt (m + 1)} (p : Proper 𝒰 Z.disc x) :
    ∃ Y, Leaf.Bounded Y ∧ ∀ᶠ i in 𝒰, (x i).2 ∈ Y := by
  obtain ⟨⟨A, μ, o, k⟩, r, l, e⟩ := And.intro (exists_holds C c) p.entry
  refine ⟨{z | ‖z.entry‖ ≤ r ∧ z.base ∈ A.set 0}, ⟨r, l, A.off.imp fun _ h => ⟨h.1, fun z i => ⟨i.1, h.2 _ (by simpa using i.2.1) (by simpa using i.2.2)⟩⟩⟩, ?_⟩
  filter_upwards [e, p.base, disc_subset h.tendsto (generic_holds k)] with i e b s using ⟨e, set_anti _ o.le (s b)⟩

theorem Uniform.hasFormOfSmallImage_filled {𝒬} (u : Uniform L.toG L.toSL univ 𝒬) (h : Z.OnCircle c) : ((R.twigs hy).filled V).HasFormOfSmallImage 𝒬 := fun β p => by
  obtain ⟨⟨⟨b, home⟩, t⟩, A, μ, pμ, holds⟩ := And.intro h (exists_holds C c)
  obtain ⟨_, pN, rfl, w, -, H⟩ := u.exists_rounds R home pμ holds t p
  intro Q i dj α κ f
  obtain ⟨a, H⟩ := H Q i f.nonneg (le_max_right ..) dj
  obtain ⟨q, reg, r, -, e⟩ := H.exists_form R hy V
  refine ⟨_, ⟨_, ((R.twigs hy).filled V).regular_mem ⟨1, q, reg, one_smul ..⟩⟩, r, ?_⟩
  filter_upwards [e, Z.stages.pts_large V (wallsOf (coords m))] with x e i
  obtain ⟨⟨u, c, l, o, d₁, d₂⟩, Y, bd, mem⟩ := And.intro (H.range V i) (h.bounded i.1)
  exact ⟨u, c.of_max f bd mem (by linarith) le_rfl, l, o, e.trans ((range_of_dvd d₁).antisymm (range_of_dvd d₂))⟩

theorem rank_double {K : Lin} [Tensor K] [ValuedField K] {e q : Bop K} {v} (h : Doubles e v) (k : e * q = q) :
    2 * q.rank ≤ rk ((v 0 * q).val.range ⊔ (v 1 * q).val.range) := by
  obtain ⟨w, h⟩ := h
  have im (a b : Bop K) : a.val.image b.val.range = (a * b).val.range := (Lin.Map.image_comp ..).symm
  have x := Lin.Map.excess_image_le₄ (f := (w 0).val) (X := (v 0 * q).val.range) (X' := (v 1 * q).val.range)
  have y := Bop.rank_mul_le_right (w 1) (v 1 * q)
  rw [im, im] at x; simp only [← mul_assoc, h, ↓reduceIte, k, zero_ne_one, zero_mul] at x y
  simp only [exc, Bop.rank, show (0 : Bop K).val.range = ⊥ by simp, sup_bot_eq, rk_bot] at x y ⊢; linarith

open Local (Sections) in
open GaussianFoundations.Galois in
theorem hasSteps {H Δ J : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group Δ] {toH : Δ →* H} {mat : Δ →* GL (Fin (m + 1)) ℚ_[ℓ]} {k K₀ : Lin}
    [Tensor k] [Tensor K₀] [Complete k] [IsRich k] [Complete K₀] [Local.Unbounded 𝒰] {𝒮 : Sections σ J toH mat} {ι : G →* H} {g : Generic (m := m) (H := H) (A := J) k K₀ K}
    (dense : g.IsDense 𝒮 ι) (cont : Continuous ι) (rat : ∀ γ, ∃ δ, toH δ = ι (L.toG γ) ∧ (mat δ).1 = L.toSL γ) (h : Z.OnCircle c) :
    ((R.twigs hy).filled V).HasSteps 𝒮 ι g := fun d s ε pε => by
  classical
  obtain ⟨⟨⟨b, home⟩, t⟩, A, μ, pμ, holds⟩ := And.intro h (exists_holds C c)
  obtain ps | ps := le_or_gt s 0; · exact ⟨1, one_pos, fun _ _ _ _ r => (r.pos.not_ge ps).elim⟩
  obtain ⟨β, pβ, problem⟩ := dense.exists_problem cont d ps pε
  obtain ⟨N, pN, -, w, pw, H⟩ := (Marked.uniform K 𝒮 ι g.adele g.matrix rat (Real.exp_pos g.ratio)).exists_rounds R home pμ holds t
    (lt_min pβ (div_pos pε four_pos))
  refine ⟨w, pw, fun p s t M reg off a₁ a₂ a₃ a₄ a₅ => ?_⟩
  obtain ⟨Q, i, κ, v, rfl, dj, f, two, hv, step⟩ := problem p s t M _ reg (C.countable 4) off a₁ a₂ a₃ a₄ a₅ N (by linarith) _ (half_pos pε)
  obtain ⟨a, H⟩ := H Q i f.nonneg (le_max_right ..) dj
  obtain ⟨q, reg, r, dvd, -⟩ := H.exists_form R hy V
  have split (j) {u} (l : Limited 𝒰 u) : limitBoundedOperator V (v j * u ·) = (limitBoundedOperator V fun _ => v j) * limitBoundedOperator V u := limitBoundedOperator_mul V (.const _) l
  refine ⟨fun j i x => v j * q i x, fun j => ⟨1, _, zero_add ((w * Q.scale) • border m) ▸ Z.stages.mul_mem
    (Z.stages.const_mem (.const (v j)) fun _ => (hv j).2.mono dj.subset_compl_right) reg, one_smul ..⟩, ?_, fun j x pr av good => ?_⟩
  · change _ ≤ Z.stages.mean (1, 0) fun x => (limFun V q x).rank at r
    refine le_trans (by rw [Weight.const_mul]; linarith [min_le_right β (ε / 4)]) ((Z.stages.mean (1, 0)).mono_ae (f := fun x => 2 * (limFun V q x).rank)
      (g := fun x => rk ((limitBoundedOperator V fun i => v 0 * q i (x i)).val.range ⊔ (limitBoundedOperator V fun i => v 1 * q i (x i)).val.range)) ?_)
    filter_upwards [Z.stages.ae_le_large V _ (Z.stages.pts_large V (wallsOf (coords m)))] with x i
    obtain ⟨u, -, l, o, d, -⟩ := H.range V i
    obtain ⟨⟨z, e⟩, w, two⟩ := And.intro (d.trans (dvd x i).2) two
    rw [split 0 (dvd x i).1, split 1 (dvd x i).1]
    exact rank_double (e := limitBoundedOperator V fun _ => Q.new) (q := limFun V q x) (v := fun j => limitBoundedOperator V fun _ => v j) ⟨fun j => limitBoundedOperator V fun _ => w j, fun _ _ => by
      rw [← limitBoundedOperator_mul V, two]; split <;> simp⟩ (by rw [e, ← mul_assoc, ← limitBoundedOperator_mul V (.const _) l]; simp only [(o _).1])
  have i : x ∈ points 𝒰 Z.disc (wallsOf (coords m)) := ⟨pr, fun l i => av l <| i.elim (fun i => by
    obtain ⟨p, -, e⟩ := Finset.mem_image.1 (mem_wallsOf.1 i); exact ⟨p, by cases l; cases e; rfl⟩) id⟩
  obtain ⟨⟨u, c, l, o, d, -⟩, Y, bd, mem⟩ := And.intro (H.range V i) (h.bounded pr)
  obtain ⟨z, hz, e⟩ : ∃ z : I → Pt (m + 1), range z ⊆ Y ∧ ∀ᶠ i in 𝒰.1, z i = (x i).2 := ⟨fun i => if (x i).2 ∈ Y then (x i).2 else (x mem.exists.choose).2,
    range_subset_iff.2 fun _ => by split; exacts [‹_›, mem.exists.choose_spec], mem.mono fun _ h => by simp [h]⟩
  have val : g.value 𝒮 ι V (fun i => ((x i).1, z i)) = g.value 𝒮 ι V x := Cover.Points.limit_congr e ..
  refine le_trans (excess_mono₃ (range_of_dvd ?_) (by rw [val])) (step V (x := fun i => ((x i).1, z i)) (bd.tame.mono hz) (by rwa [Generic.Good, val]) (fun B =>
    (c.of_max f bd mem (by linarith) (min_le_left ..) B).imp fun _ h θ p => by filter_upwards [h θ p, e] with _ h e; rwa [e]) l o j)
  rw [limFun, split j l, split j (dvd x i).1]; exact mul_dvd_mul_left _ (d.trans (dvd x i).2)

end SteinbergForms.Filling.Chow
