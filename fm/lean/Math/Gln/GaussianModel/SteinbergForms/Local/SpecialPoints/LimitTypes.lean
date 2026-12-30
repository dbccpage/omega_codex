import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.MinimalSolutions
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.CountableConditions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.CoordinateContinuity

noncomputable section

namespace SteinbergForms.Local.Choice
open GaussianFoundations.Galois RankTwoForms Filter Set Theta MeasureTheory Sheets
open GaussianFoundations (Lin Tensor World rk exc On Site)
open Maass (Scale IsRich)
open scoped Topology MatrixGroups
open SteinbergForms.Leaf (Roots Shtuka)
open SteinbergForms.Cover.Points (Pos)
open Matrix.SpecialLinearGroup (toGL)

theorem under_pi {K : Lin} [Tensor K] [ValuedField K] {I : Type} {l : Filter I} {m : ℕ} {X : Fin m → K.Sub Unit} {Y : I → Fin m → K.Sub Unit}
    (h : ∀ a, Cover.Points.Under l (X a) (Y · a)) : Cover.Points.Under l (.pi X) (.pi <| Y ·) := by
  induction m with
  | zero => simp only [Subsingleton.elim (Y _) X]; exact .refl _
  | succ m ih =>
    have e (X : Fin (m + 1) → K.Sub Unit) : .pi X = ((X 0).prod (.pi (X ·.succ))).map (.pull fun p => p.1.cases (.inl ()) (.inr ⟨·, ()⟩)) := by
      ext v; rw [Lin.Sub.mem_pi, Lin.Sub.mem_map, Fin.forall_fin_succ]
      refine ⟨fun h => ⟨Sum.elim (v ⟨0, ·⟩) fun p => v (p.1.succ, p.2), by simpa using h, funext fun ⟨i, _⟩ => by cases i using Fin.cases <;> simp⟩, ?_⟩
      rintro ⟨w, h, rfl⟩; simpa [Function.comp_def] using h
    simpa only [e] using ((h 0).prod (ih (h ·.succ))).map _

variable [Datum] [SteinbergRankThree.Datum] {c : Choice} {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K] {o : Fin n} {𝒦 : Ultrafilter ℕ} {P : Power K 𝒦} {F : Fibre P}
  (off : Off (range F.pt) Roots.up) {L : Lin} [World L] [GaussianFoundations.Integers.Large L] {Θ : GaussianFoundations.Integers.Theta L} {Z : GaussianFoundations.Flow} {N : GaussianFoundations.Integers.Cover Θ Z}
  {e : Maass.PPoint N.field K} {φ : Z} {y : Sheet N e φ 𝒦} (lines : y.FromLines) {s : SL(n, ℚ_[ℓ])} {V : GL (Fin n) GaussianFoundations.Motives.Qbar}

variable (c s) in
abbrev towards (z : Pos c.𝔭) : Filter (Gamma D × c.𝔭.G) := comap (fun w => c.rat w.1 * (w.2, s)) (𝓝 z)

include off in
theorem tends_fixed {I : Type} {l : Filter I} {w : I → Pos c.𝔭} {z} (t : Tendsto w l (𝓝 z)) : Cover.Points.Tends (c.tame σ) (Maass.uiter 𝒦 P.inner) l (fun _ => z.1.1)
    (fun m => z.2.1 • Shtuka.diag o (F.pt m)) (fun i _ => (w i).1.1) fun i m => (w i).2.1 • Shtuka.diag o (F.pt m) := by
  have tame := (tame_diag (o := o) off).range_smul (toGL z.2)
  refine Cover.Points.tends_near tame.integral fun U u δ p => ?_
  filter_upwards [t ((by fun_prop : Continuous fun v : Pos c.𝔭 => v.1.1⁻¹ * z.1.1).tendsto' z 1 (by simp) u), t.eventually
    (((Matrix.SpecialLinearGroup.continuous_toGL.comp (continuous_snd.mul_const z.2⁻¹)).tendsto' z 1 (by simp)).eventually
      ((tame.eventually_smul (half_pos p)).and (isOpen_integral.mem_nhds (one_mem _))))] with i u ⟨near, int⟩
  have e (x : Shtuka SteinbergRankThree.Half.Cl n) : (toGL ((w i).2 * z.2⁻¹)).1 • (toGL z.2).1 • x = (w i).2.1 • x := by rw [smul_smul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]; rfl
  exact .of_forall fun m => ⟨⟨1, one_mem _, _, ⟨m, rfl⟩, one_smul ..⟩, ⟨_, int, _, ⟨m, rfl⟩, e _⟩, u, e _ ▸ (near _ ⟨m, rfl⟩).trans_lt (half_lt_self p)⟩

include off in
theorem approaches_fixed {I : Type} {f : Filter I} {w : I → Pos c.𝔭} {z l} (t : Tendsto w f (𝓝 z)) (steady : Cover.Points.Steady (c.fixed P.V o F.pt z l)) (p : Pattern P.V.K Address)
    {r} (q : 0 < r) (ν) : Cover.Points.Approaches f (fun i => p.config (c.fixed P.V o F.pt (w i) l) r ν) (p.config (c.fixed P.V o F.pt z l) r ν) := by
  unfold fixed family at steady ⊢
  generalize c.label l = l at steady ⊢
  have k (z : Pos c.𝔭) := (c.tame σ).converges_limit P.V (fun _ => z.1.1 * l.1) (((tame_diag (o := o) off).range_smul (toGL z.2)).range_translate l.2.1) l.2.2.1.exp_pos
  exact (tends_fixed (o := o) off t l.1 l.2.1 _ l.2.2.1.exp_pos).approaches (k z) (k <| w ·) steady.of_scale (mul_pos (Real.exp_pos _) (add_pos p.degree_pos q)) _

omit [Datum] [SteinbergRankThree.Datum] in
theorem exists_test {k Ω : Lin} [Tensor k] [Tensor Ω] [GaussianFoundations.Complete Ω] {A Λ : Type} (j : SitedFieldEmbedding k Ω) (p : Pattern k A) (l : Λ) {t} (q : 0 < t) (ν) :
    ∃ T : Test k Λ A, ∀ x, ((p.map j).config (x l) t ν).countIn (p.map j).mark ⊤ = T.count j x :=
  ⟨Cover.Points.single l (add_pos p.degree_pos q) (fun a => (p.site a, p.order a - t)) p.mark, fun x =>
    (Config.countIn_top ..).trans (Cover.Points.count_single l _ _ _ x (j <| p.mark ·)).symm⟩

variable (d : c.IsAlgebraicDirection (V.1 0) ((toGL s).1 · o))
include off lines d

theorem sameTests_fixed_rational_mul (γ g) : HaveSameType (.id _) (.id _) (c.fixed P.V o F.pt (g, s)) (c.fixed P.V o F.pt (c.rat γ * (g, s))) := fun T => by
  have t : Continuous fun η => T.count (.id _) (lower η (c.fixed P.V o F.pt (g, s))) := by
    simp only [count_lower, fixed_eq, count_comp]; generalize (fun l : CM.Label => ((c.lift (g, 1)).1 * l.1, l.2)) = ρ
    exact ((c.onLine_family o _ 1 off).continuous (T.relabel ρ) lines d T.mark).comp (f := fun η a => T.order a - η) (continuous_pi fun _ => continuous_const.sub continuous_id)
  replace t := t.tendsto 0
  rw [lower_zero] at t
  refine le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_)
  · obtain ⟨η, p, l⟩ := (t.eventually_const_lt l).exists_lt
    rw [← lower_zero (c.fixed P.V o F.pt (_ * _))] at l
    exact ((eventually_lt off T p l).self_of_nhds γ _ rfl).false
  obtain ⟨η, p, l⟩ := (t.eventually_lt_const l).exists_gt
  exact ((eventually_lt off T p l).self_of_nhds γ⁻¹ (c.rat γ * (g, s)) (by rw [map_inv, inv_mul_cancel_left])).ne (by rw [lower_zero])

theorem regular_fixed : ∃ d κ, ∀ (p : Pattern K Address) g l, (p.map P.diag).Regular (c.fixed P.V o F.pt (g, s) l) d κ := by
  obtain ⟨R, round⟩ := CM.exists_round
  obtain ⟨κ, -, reg⟩ := SteinbergForms.Reduction.exists_regular Abelian.Ix R
  have lim (l) := Family.isLimit_ultralimit (𝒰 := hyperfilter ℕ) fun j => c.adic K (c.adele (toGL s * stretch o (ℓ ^ j) * 1)) V l
  have same : HaveSameType (.ulim _ fun _ => .id K) P.diag _ (c.family P.V (fun _ => 1) (linePt o (toGL s) 1 <| F.pt ·)) := fun T =>
    tendsto_nhds_unique (T.tendsto_count _ lim) (.mono_left (by
      simpa [SteinbergForms.Theta.Test.count] using (c.onLine_family o _ 1 off).tendsto T (fun _ => 1) T.mark lines d fun _ => N.field.top) Nat.hyperfilter_le_atTop)
  simp only [fixed_eq, Function.comp]
  exact ⟨_, κ, fun p g l => same.regular ((lim _).regular (.of_forall fun j => Pattern.regular_push.1 (Pattern.regular_push.1
    (((reg (round (s := ∅) (B := V) (.inl rfl) (by simp) l.2)).1 c.num).regular _))))⟩

theorem ae_tendsto_count {k : Lin} [Tensor k] [GaussianFoundations.Complete k] {j : SitedFieldEmbedding k P.V.K} (le : j.range ≤ P.diag.range ⊔ (y.leg F).range) (T : Test k CM.Label Address) :
    ∀ᵐ z, Tendsto (fun w => T.count j (c.fixed P.V o F.pt (w.2, s))) (c.towards s z) (𝓝 (T.count j (c.fixed P.V o F.pt z))) :=
  Closure.mem_of_mixed (A := (j <| T.mark ·)) (Ranks.isClosed_tendsto (l := ae volume) (L := c.towards s) (C := T.m) (f := fun w => (T.config (c.fixed P.V o F.pt (w.2, s))).count)
    (fun _ X Y => (Config.dist_count_le ..).trans (by simpa using Finset.sum_le_card_nsmul .univ _ _ fun a _ => dist_le_pi_dist X Y a))
    fun z => (T.config (c.fixed P.V o F.pt z)).continuous_count) (fun _ => le (j.range_self _)) fun κ _ m Y X mem =>
      c.ae_tendsto off lines { T with mark a := (P.diag (Y a) ⊓ y.leg F (X a)).map (m a) } (fun a => ⟨κ a, inferInstance, _, _, _, mem a, rfl⟩) d

variable (steady : ∀ᵐ z, ∀ l, Cover.Points.Steady (c.fixed P.V o F.pt z l)) {d₀ : ℕ} {κ : ℝ}
include steady

theorem ae_under {p : Pattern K Address} {l} (reg : ∀ᵐ z, (p.map P.diag).Regular (c.fixed P.V o F.pt z l) d₀ κ) : ∀ᵐ z,
    Cover.Points.Under (c.towards s z) ((p.map P.diag).value (c.fixed P.V o F.pt z l)) fun w => (p.map P.diag).value (c.fixed P.V o F.pt (w.2, s) l) := by
  obtain ⟨_, _, reg'⟩ := regular_fixed off lines d
  have same := sameTests_fixed_rational_mul off lines d
  have this (t ν : ℚ) (q : (0 : ℝ) < t) : ∀ᵐ z, Tendsto (fun w => ((p.map P.diag).config (c.fixed P.V o F.pt (c.rat w.1 * (w.2, s)) l) t ν).countIn (p.map P.diag).mark ⊤)
      (c.towards s z) (𝓝 (((p.map P.diag).config (c.fixed P.V o F.pt z l) t ν).countIn (p.map P.diag).mark ⊤)) := by
    obtain ⟨T, e⟩ := exists_test P.diag p l q ν
    have k (γ g) : T.count P.diag (c.fixed P.V o F.pt (g, s)) = T.count P.diag (c.fixed P.V o F.pt (c.rat γ * (g, s))) := same γ g (T.map P.diag)
    simpa only [e, ← k] using ae_tendsto_count off lines d le_sup_left T
  filter_upwards [reg, steady, ae_all_iff.2 fun t => ae_all_iff.2 fun ν => eventually_all.2 (this t ν)] with z reg steady lim
  have near (r) := approaches_fixed (o := o) (f := c.towards s z) (r := r) off tendsto_comap (steady l) (p.map P.diag)
  clear this; generalize c.fixed P.V o F.pt = x at reg same reg' lim near ⊢
  have := Cover.Points.under_value reg (fun w : _ × _ => (same w.1 w.2).regular (p := p.map P.diag) (reg' p w.2 l)) near fun t q ν _ => (lim t ν q).eventually_const_lt
  exact this.mono le_rfl fun w => ((p.map P.diag).value_congr fun _ => (same w.1 w.2).sameCounts l).ge

variable {m : ℕ} {p : Fin m → Pattern K Address} {l : Fin m → CM.Label} (reg : ∀ᵐ z, ∀ a, ((p a).map P.diag).Regular (c.fixed P.V o F.pt z (l a)) d₀ κ)
include reg

omit steady in
theorem ae_tendsto_rk {Y} (mem : (P.diag.range ⊔ (y.leg F).range) Y) : ∀ᵐ z, Tendsto (fun w => rk (.pi (fun a => ((p a).map P.diag).value (c.fixed P.V o F.pt (w.2, s) (l a))) ⊓ Y))
    (c.towards s z) (𝓝 (rk (.pi (fun a => ((p a).map P.diag).value (c.fixed P.V o F.pt z (l a))) ⊓ Y))) := by
  obtain ⟨_, _, reg'⟩ := regular_fixed off lines d
  set R := P.diag.range ⊔ (y.leg F).range
  have : IsRich R.lin := (P.diag.rich_range.hasPackingsAndSwaps_of_le_of_le (le_sup_left : _ ≤ R) (sup_le GaussianFoundations.Nullstellensatz.Constants.le_baseConstantPart (by
    rintro _ _ _ ⟨X, x, rfl⟩
    exact (GaussianFoundations.Integers.rich le_rfl).compatible_with_map (y.leg F) N.act.constants_le (fun _ _ _ n => Zeros.leg_neutral y F n ▸ P.diag.range_self _) x
      (Maass.exchangeable_of_constants_le le_rfl X)))).isRich_lin
  obtain ⟨⟨Y, rfl⟩, τ, e⟩ := And.intro (R.exists_incl mem) (R.incl.exists_lift P.diag fun _ _ X => R.range_incl.ge (SubField.sup_left (P.diag.range_self X)))
  replace e (a) : (p a).map P.diag = ((p a).map τ).map R.incl := congrArg (p a).map (a₂ := R.incl.comp τ) (SitedFieldEmbedding.ext fun _ _ X => (e X).symm)
  simp only [e] at reg ⊢
  exact Ranks.eventually_tendsto_rk R.incl _ l Y (ae_tendsto_count off lines d R.range_incl.le) reg fun _ a => e a ▸ reg' ..

theorem ae_tendsto_type (E : WeakValuedExtension P.V.K) {Z'} {M : GaussianFoundations.Integers.Cover Θ Z'} {x : PartialFieldEmb M.field E.Ω}
    (low : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Θ.field X → ∃ X', N.field X' ∧ x X = E.emb (y.leg F X')) {Y} (mem : ((E.emb.comp P.diag).range ⊔ x.range) Y) :
    ∀ᵐ z, Tendsto (fun w => rk (E.emb (.pi fun a => ((p a).map P.diag).value (c.fixed P.V o F.pt (w.2, s) (l a))) ⊓ Y)) (c.towards s z)
      (𝓝 (rk (E.emb (.pi fun a => ((p a).map P.diag).value (c.fixed P.V o F.pt z (l a))) ⊓ Y))) := by
  obtain ⟨A, eq⟩ : ∃ A : Pos c.𝔭 → P.V.K.Sub _, ∀ z, (.pi fun a => ((p a).map P.diag).value (c.fixed P.V o F.pt z (l a))) = A z := ⟨_, fun _ => rfl⟩
  have base (Y) := ae_tendsto_rk off lines d reg (Y := Y)
  have under := (ae_all_iff.2 fun a => ae_under off lines d steady (ae_all_iff.1 reg a)).mono fun _ => under_pi
  obtain ⟨S, cS, oA⟩ : ∃ S : Set Site, S.Countable ∧ ∀ z, On S (A z) := by
    choose S c o using fun a => ((p a).map P.diag).exists_on
    exact ⟨_, countable_iUnion c, fun z => eq z ▸ GaussianFoundations.Class.pi _ fun a => On.mono (Pattern.on_value _ (o a)) (subset_iUnion S a)⟩
  simp only [eq] at base under ⊢; clear eq
  have lip (A X Y : E.Ω.Sub (Fin m × Unit)) : dist (rk (A ⊓ X)) (rk (A ⊓ Y)) ≤ dist X Y := by grw [Real.dist_eq, GaussianFoundations.abs_rk_sub_le, GaussianFoundations.dist_inf_inf, dist_self, zero_add]
  refine (Ranks.isClosed_tendsto (l := ae volume) (L := c.towards s) (fun w X Y => (lip (E.emb (A (w.2, s))) X Y).trans (one_mul _).ge)
    fun z => (LipschitzWith.mk_one (lip (E.emb (A z)))).continuous).closure_subset (Metric.mem_closure_iff.2 fun ε q => ?_)
  obtain ⟨ι, _, f, W, X, mX, near⟩ := Closure.exists_mixed mem q
  refine ⟨_, ?_, near⟩
  obtain ⟨T, cT, oW⟩ := GaussianFoundations.exists_on (E.emb (P.diag W))
  obtain ⟨B, μ, mB, _, _, mean⟩ := Split.exists_mean M mX (cS.union cT)
  obtain ⟨B', mB', eB⟩ := low mB
  let u (g : Z'.ker) := (E.emb (P.diag W) ⊓ x (M.act g.1 X)).map f
  have cx := x.continuous (fun g : Z'.ker => M.act.mem g.1 mX) ((M.act.continuous mX).comp continuous_subtype_val)
  have int {f : Z'.ker → ℝ} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)
  filter_upwards [under, base ⊤ (GaussianFoundations.Class.top _), base ((P.diag W ⊓ y.leg F B').map f)
    (GaussianFoundations.Class.map _ (GaussianFoundations.Class.inf _ (SubField.sup_left (P.diag.range_self W)) (SubField.sup_right ((y.leg F).range_self mB'))))] with z under top lim
  have := Ranks.tendsto_of_mean (l := c.towards s z) μ (u := u) (by fun_prop) (f := fun w g => rk (E.emb (A z) ⊓ u g) - rk (E.emb (A (w.2, s)) ⊓ u g)) (fun _ => int (by fun_prop))
    (fun w g h => by linarith [(abs_le.1 (lip (E.emb (A z)) (u g) (u h))).2, (abs_le.1 (lip (E.emb (A (w.2, s))) (u g) (u h))).1]) (fun g r l => ?_) ?_ 1
  · simpa only [u, sub_sub_cancel, sub_zero, OneMemClass.coe_one, M.act.one_apply mX] using! this.const_sub (rk (E.emb (A z) ⊓ u 1))
  · have q : 0 < -r / 3 := by simpa
    obtain ⟨θ, p, deep⟩ := ((eventually_gt_atTop 0).and ((ValuedField.tendsto_excMod_atTop (E.emb (A z)) (u g)).eventually_const_lt (sub_lt_self _ q))).exists
    filter_upwards [(under θ p).eventually_lt_const q, top.eventually_lt_const (lt_add_of_pos_right _ q)] with w a b
    have e := (show IsScalingEmbedding E.emb 1 from ⟨one_pos, by intros; simp [E.test_eq, *]⟩).excMod_eq (A z) (A (w.2, s)) p
    simp only [inf_top_eq, ← E.emb.rk_eq, mul_one] at b e
    linarith [ValuedField.excMod_triangle (E.emb (A z)) (E.emb (A (w.2, s))) (u g) p, ValuedField.reducedExcess_le_excess (E.emb (A (w.2, s))) (u g) p,
      GaussianFoundations.excess_eq_rank_sub_rank_inf₂ (E.emb (A z)) (u g), GaussianFoundations.excess_eq_rank_sub_rank_inf₂ (E.emb (A (w.2, s))) (u g)]
  refine (sub_self (rk (A z ⊓ (P.diag W ⊓ y.leg F B').map f)) ▸ lim.const_sub _).congr fun w => ?_
  have e (A X) : rk (A ⊓ (E.emb (P.diag W) ⊓ X).map f) = exc X (E.emb (P.diag W) ⊓ .ker f) - exc X (E.emb (P.diag W) ⊓ A.comap f) := by
    rw [show A ⊓ (E.emb (P.diag W) ⊓ X).map f = (X ⊓ (E.emb (P.diag W) ⊓ A.comap f)).map f by ext; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_map, Lin.Sub.mem_comap]; grind,
      GaussianFoundations.excess_eq_rank_sub_rank_inf₂, GaussianFoundations.excess_eq_rank_sub_rank_inf₂, ← GaussianFoundations.rk_exact f (X ⊓ (_ ⊓ A.comap f)), inf_assoc, inf_assoc, inf_eq_right.2 (show .ker f ≤ A.comap f from Lin.Sub.comap_mono _ bot_le)]; ring
  simp only [← E.emb.rk_eq, GaussianFoundations.Hom.map_inf, GaussianFoundations.Hom.map_map, ← eB, u, e, sub_sub_sub_cancel_left, fun z => mean x (E.emb (P.diag W) ⊓ (E.emb (A z)).comap f)
    (GaussianFoundations.Class.inf _ (On.mono oW subset_union_right) (GaussianFoundations.Class.comap _ (E.emb.on (On.mono (oA z) subset_union_left))))]
  exact (integral_sub (int (by fun_prop)) (int (by fun_prop))).symm

end SteinbergForms.Local.Choice
