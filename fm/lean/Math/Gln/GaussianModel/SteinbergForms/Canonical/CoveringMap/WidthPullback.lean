import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.Defs
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.Stokes
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SpannedFamilies
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.FrameFarNumber
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.Defs
import Gln.GaussianModel.SteinbergForms.Cycles.TermBundle

noncomputable section
namespace SteinbergForms.Sections
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Cover Cover.Lengths Lin.Sub
open Filling.Divisor (std deg)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {B : SteinbergForms.Frame Ω G P} {ψ : Cell G} {w : Width}

theorem exists_eventually_bundleTermHypotheses [S.Smooth] (F : S.Ground) (big : 1 ≤ w) : ∃ u, ∀ᶠ ψ in G.thin, ∀ B ∈ F.frames, B.width = w → Late F u atTop B ψ fun _ => ⊥ := by
  refine ⟨Cycle.reach G Unit (max ‖w‖ S.bound), ?_⟩
  obtain ⟨T, m, half⟩ := S.exists_frame (w := fun _ => 2⁻¹) fun _ => by simp
  filter_upwards [S.thin_fits m] with ψ fits B mem rfl
  have peak (a) : S.bound * ψ.peak a ≤ 2⁻¹ := (fits.wide a).trans_eq (congrFun half a)
  have valid := Sheaf.IsOver.valid (B := sheaf B ψ ⊥) (F := F) (U := .univ) ⟨fun _ => mem, fun _ => ⟨F.subset mem, fits.small, fun a =>
    (peak a).trans (le_trans (by norm_num) (big a))⟩, F.const.bot⟩ ⟨by simp, on_univ _⟩
  have good := Cycle.Term.isGood_along (v := ‖B.width‖) (l := []) valid ⟨fun _ => mem, fun _ a => ⟨big a, (le_abs_self _).trans (norm_le_pi_norm B.width a)⟩, fun _ => fits.small,
    fun _ a => show 2 * S.bound * ψ.peak a ≤ 1 by linarith [peak a]⟩ (inf_bot_eq _) trivial
  obtain ⟨R, f, b, -, -, onto, e⟩ := (good.mono (v' := ‖B.width‖) (by simp)).exists_sheaf valid
  have : f.ker = ⊥ := rk_eq_zero.1 (by simpa [show f.image ⊤ = ⊤ from onto] using Lifting.rk_image_add f ⊤)
  obtain rfl : R = ⊥ := bot_unique ((Twigs.pow_unit R).ge.trans (e.trans_le (inf_le_right.trans ((Lin.Map.preimage_mono _ inf_le_right).trans this.le))))
  exact ⟨b.within, fun _ => F.const.bot, fun x u o z d i => (split_at b u (o 0) z d x i).mono fun _ h ε p => .of_forall fun _ =>
    (h ε p).imp fun _ => .imp fun _ => And.right⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo]

theorem le_of_volume {a b : Width} (h : ∀ᶠ d in atTop, (std n (d + a)).volume ≤ (std n (d + b)).volume) : a ≤ b := fun k => by
  obtain ⟨d, h⟩ := eventually_atTop.1 (h.and ((eventually_ge_atTop (-a)).and (eventually_ge_atTop (-b))))
  have key (e) (l : d ≤ e) : (e 0 + a 0) * (e 1 + a 1) ≤ (e 0 + b 0) * (e 1 + b 1) := by
    obtain ⟨h, x, y⟩ := h e l
    replace x (k) : 0 ≤ e k + a k := neg_le_iff_add_nonneg.1 (x k)
    replace y (k) : 0 ≤ e k + b k := neg_le_iff_add_nonneg.1 (y k)
    exact le_of_pow_le_pow_left₀ (Nat.sub_ne_zero_of_lt (Nat.AtLeastTwo.one_lt (n := n))) (mul_nonneg (y 0) (y 1)) (by simpa [Filling.Divisor.volume, x, y] using h)
  by_contra! lt
  obtain ⟨t, p, l⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.atTop_mul_const (sub_pos.2 lt)).eventually_gt_atTop
    ((d 0 + b 0) * (d 1 + b 1) - (d 0 + a 0) * (d 1 + a 1)))).exists
  have := key (d + Pi.single (k + 1) t) (by simpa)
  fin_cases k <;> simp at this l <;> linarith

theorem le_of_thin {Φ Ψ : Width →L[ℝ] Width} {a b : ℝ}
    (h : ∃ᶠ ψ : Cell G in G.thin, ∀ᶠ d in atTop, (std n (d + Φ (w - a • ψ.peak))).volume ≤ (std n (d + Ψ (w + b • ψ.peak))).volume) : Φ w ≤ Ψ w := by
  simpa using (isClosed_le (f := fun p => Φ (w - a • p)) (g := fun p => Ψ (w + b • p)) (by fun_prop) (by fun_prop)).mem_of_frequently_of_tendsto
    (h.mono fun _ => le_of_volume) Cell.tendsto_peak_thin

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {v : S.Var} {C : Covering v Y} {Φ Ψ : Width →L[ℝ] Width}

theorem hasRank_of_split {ι : Type} [Fintype ι] {A : ι → Y.Pt → K.Sub Unit} {m c d ε δ} (h : Split atTop (fun _ : ℕ => Y) (fun _ => A) m)
    (r : ∀ o, Reads Y (A o) (value Y (A o))) (big : n ^ 3 • m ≤ d) (lt : ∀ k, c k < d k) (p : 0 < ε) (q : 0 < δ) :
    Y.HasRank (std n c) (std n c + std n (m + 1)) (fun y => Finset.univ.sup (A · y)) ε (Metric.closedBall
      (exc (Y.frame (std n d)) (Finset.univ.sup fun o => sections Y _ (A o)) / Y.unit) ((std n d).volume - (std n c).volume + δ)) := by
  obtain ⟨b, acts, η, u, t, out⟩ := h.exists_presents (std n c)
  obtain ⟨N, small⟩ := eventually_atTop.1 (eventually_all.2 fun k => t.eventually_le_const (sub_pos.2 (lt k)))
  replace t := t.comp (tendsto_add_atTop_nat N)
  have mono {j} {e : Width} (l : ∀ k, η j ≤ e k) : u j ∈ Y.forms (std n e) := Y.forms_mono (sub_nonneg.1 (by
    rw [← map_smul, ← map_sub]; exact Filling.Divisor.std_nonneg fun k => by simpa using l k)) (out j).2.narrow.mem
  have pu (j) : Y.Acts (std n c) (std n d) (u (j + N)) := .of_mem (mono (e := d - c) (small _ (by simp))) (out _).2.off (by simp)
  have near := (Asymptotics.isLittleO_const_iff Y.unit_pos.ne').1 (near_kernels h (by simpa using big) (fun _ => r) (fun _ => bounded_const _)
    ⟨t, fun _ => (out _).1.le, fun _ => (out _).2.narrow, fun _ => (out _).2.off⟩ (fun j => (out (j + N)).2) pu fun _ => acts _)
  obtain ⟨j, a, k⟩ := ((t.eventually_le_const p).and (((t.mul_const (Y.unit * (std n c).volume)).add near).eventually_le_const (u := δ * Y.unit)
    (by simpa using mul_pos q Y.unit_pos))).exists
  have o := (out (j + N)).2
  refine ⟨_, _, ⟨⟨by simpa using mono (e := ε • 1) (by simpa using a), by grw [← o.narrow.rank, ← a]; rfl⟩, o.off, o.near.trans a⟩, acts _, ?_⟩
  rw [Metric.mem_closedBall, Real.dist_eq, ← sub_div, abs_div, abs_of_pos Y.unit_pos, div_le_iff₀ Y.unit_pos, ← (acts _).image_frame, Lin.Map.rk_image,
    ← Filling.excess_inf_of_le_ranked le_rfl, inf_comm, abs_le]
  generalize (Finset.univ.sup fun o => sections Y (std n d) (A o)) = X at k ⊢
  have x := (excess_triangle₄ _ _ X).trans (add_le_add (Fibre.excess_frame_image_act_le_of_narrow o.narrow (pu j)) le_rfl)
  have y := excess_mono₃ ((pu j).image_le (Y.frame _)) (le_refl X)
  have z := (exc_nonneg ..).trans (Fibre.excess_frame_image_act_le_of_narrow o.narrow (pu j))
  rw [Filling.excess_image_eq₃ _ (Y.frame (std n c)), ← Filling.excess_inf_of_le_ranked (X := Y.frame (std n c)) le_rfl, inf_comm] at x y
  simp only [Function.comp_apply, dist_eq_excess_add_excess] at k
  generalize Y.frame (std n c) ⊓ (Y.act _ _ (u (j + N))).preimage X = U, Y.frame (std n c) ⊓ (Y.act _ (std n c + std n (m + 1)) (b (j + N))).ker = V at *
  constructor <;> linarith [excess_triangle₄ (Y.frame _) U V, excess_triangle₄ (Y.frame _) V U, exc_nonneg U V, exc_nonneg V U]

theorem _root_.SteinbergForms.Cover.Framed.le_of_framed {Q : Type} [MulAction G Q] {V : Variety K G Q} {pt} (F F' : Framed Y V pt) (a : ∀ w, F.width (Φ w) = w)
    (b : ∀ w, F'.width (Ψ w) = w) (p : w.Pos) : Φ w ≤ Ψ w := by
  obtain ⟨N, m, rfl, d⟩ := V.exists_frame_off Y.countable p
  refine le_of_thin (n := n) (a := V.bound) (b := V.bound) (((V.full.thin_fits (V.subset_full m)).and Cell.thin_ne_zero).frequently.mono fun ψ ⟨f, z⟩ => ?_)
  filter_upwards [eventually_ge_atTop (Φ N.width), eventually_ge_atTop (Ψ N.width)] with e x y
  exact le_of_mul_le_mul_right ((F.excess_std a (F.algebraic m) d.symm f x).1.trans (F'.excess_std b (F.algebraic m) d.symm f y).2)
    (mul_pos Y.unit_pos (mul_pos N.unit_pos (Cell.area_pos.2 z)))

omit [SteinbergRankThree.Datum] in
theorem ext_wide (h : ∀ w ≥ 1, Φ w = Ψ w) : Φ = Ψ := ContinuousLinearMap.ext fun w => by
  simpa [h (1 ⊔ (1 - w)) le_sup_left] using h (1 ⊔ (1 - w) + w) (sub_le_iff_le_add.1 le_sup_right)

namespace Covering

variable (C) in
theorem exists_pulls [C.V.Smooth] (flags : C.T.Flags) (dim : G.m + 1 = n) (all : C.var.frames = C.V.frames) {x : C.Q} (dense : ∃ᶠ y in C.V.generic, ∃ g : G, g • x = y)
    (ne : ∀ j, ¬C.φ.Collapses j) : ∃ Φ, C.Pulls Φ := by
  have key {𝒜} (h : C.var.IsForms (hyperfilter ℕ) 𝒜) : ∃ Φ, Lengths.Pulls C.φ h C.ergodic Φ ∧ ∃ F : Framed Y C.V C.φ.pt, ∀ w, F.width (Φ w) = w := by
    obtain ⟨Φ, mono, triv⟩ := (C.φ.hasLimits h C.ergodic flags).exists_pullback
    have p : Lengths.Pulls C.φ h C.ergodic Φ := ⟨mono, triv⟩
    exact ⟨Φ, p, (p.exists_framed dim all (C.φ.tendsto_pt all dense _ C.φ.chow.le) (p.pos ne)).imp fun _ => And.right⟩
  obtain ⟨Φ, -, F, a⟩ := key (C.var.exists_isForms Nat.hyperfilter_le_atTop).choose_spec
  refine ⟨Φ, fun h => ?_, F, a⟩
  obtain ⟨Ψ, p, F', b⟩ := key h
  exact ext_wide (fun w l => have p : w.Pos := (one_pos.trans_le <| l ·); (F.le_of_framed F' a b p).antisymm (F'.le_of_framed F b a p)) ▸ p

omit [IsRich Ω] in
theorem Pulls.stretch (p : C.Pulls Φ) {κ} (l : Φ 1 ≤ κ) : C.Stretch κ := fun h => ⟨Φ, (p.pulls h).mono, l, (p.pulls h).triv⟩

end Covering
end

theorem Covering.Joined.eq [S.Smooth] {v : S.Var} {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {𝒜 : Annulus Y}
    {C : ∀ i, Covering v (Y i)} {Φ : Fin 2 → _} (h : Joined 𝒜 C w) (three : 2 < n) (stokes : 𝒜.DeepStokes) (rich : 𝒜.Rich) (p : ∀ i, (C i).Pulls (Φ i)) (big : 1 ≤ w) :
    Φ 0 w = Φ 1 w := by
  suffices ∀ i j, Φ i w ≤ Φ j w from (this 0 1).antisymm (this 1 0)
  intro i j
  obtain ⟨u, late⟩ := exists_eventually_bundleTermHypotheses v.toGround big
  obtain ⟨T, mem, wide⟩ := S.exists_frame (w := w) (one_pos.trans_le <| big ·)
  refine le_of_thin (n := n) (a := (C i).V.bound) (b := (C j).V.bound) ((h.and_eventually (late.and ((S.thin_fits mem).and Cell.thin_ne_zero))).mono
    fun ψ ⟨⟨r, h⟩, late, fits, ne⟩ => ?_)
  obtain ⟨κ, one, le⟩ := ((eventually_ge_atTop 1).and (eventually_all.2 fun i => eventually_ge_atTop (Φ i 1))).exists
  have pos : 0 < r * ψ.area := let ⟨_, _, B, Q, k, _⟩ := h 1 one_pos; (Q 0).exists_ne_bot.elim fun a _ => mul_pos ((k 0 a).2.2.1 ▸ (B 0 a).unit_pos) (Cell.area_pos.2 ne)
  filter_upwards [eventually_ge_atTop (n ^ 3 • (n + 1) • (u + 4) • κ), eventually_all.2 fun i => eventually_ge_atTop (Φ i w)] with d large above
  refine le_of_mul_le_mul_right (le_of_forall_pos_le_add fun δ pδ => ?_) pos
  have := Filling.Divisor.continuous_volume (-std n 1) (std n d)
  obtain ⟨t, pt, small⟩ := (ContinuousAt.eventually_lt (x₀ := 0) (f := fun t : ℝ => (std n d).volume - (t • -std n 1 + std n d).volume) (continuous_const.sub this).continuousAt
    (continuousAt_const (y := δ / 5)) (by simpa)).exists_gt
  rw [← map_neg, ← map_smul, ← map_add] at small
  obtain ⟨ε, pε, η, pη, near⟩ := stokes.exists_near (δ := δ / 5) rich (t • -1 + d) (std n (t • -1 + d) + std n ((n + 1) • (u + 4) • κ + 1)) (by positivity)
  obtain ⟨α, _, B, Q, k, meets⟩ := h η pη
  choose m width unit off on using k
  obtain ⟨x, mx, close⟩ := near (s := fun i => .Icc
      ((std n (d + Φ i (w - (C i).V.bound • ψ.peak))).volume * (r * ψ.area) + (std n d).volume * (1 - r * G.vol w) - 2 * (δ / 5))
      ((std n (d + Φ i (w + (C i).V.bound • ψ.peak))).volume * (r * ψ.area) + (std n d).volume * (1 - r * G.vol w) + 2 * (δ / 5))) meets fun i => by
    refine .mix (fun k => ?_) (convex_Icc ..) (Set.countable_iUnion fun l => (B i l).countable)
      (fun k _ => On.mono (Frame.on_K ..) (Set.subset_iUnion_of_subset k ((C i).hom.sites_eq (m i k)).le)) (on i)
    obtain ⟨F, inv⟩ := (p i).framed
    have f := (C i).fits (m i k) ⟨v.subset (m i k), fits.small, fits.wide.trans_eq (wide.trans (width i k).symm)⟩
    have sites := (C i).hom.sites_eq (m i k) ▸ off i k
    have reads := (F.algebraic f.mem).reads sites ψ
    have parts : (C i).parts (B i k) ψ ⊥ = Option.elim' (fun _ => ⊥) fun _ y => ((C i).hom.frame (B i k)).K ((C i).φ.pt y) ψ := by ext1 (_ | _) <;> ext1 <;> simp [Covering.parts]
    have sup {L : Type} [SemilatticeSup L] [OrderBot L] (f : Option Unit → L) : Finset.univ.sup f = f none ⊔ f (some ()) :=
      eq_of_forall_ge_iff (by simp [Option.forall, Unique.forall_iff])
    have has := hasRank_of_split (c := t • -1 + d) (δ := δ / 5) ((late _ (m i k) (width i k)).split_on (fun _ => C i) three (one_pos.trans_le <| one ·)
      (fun _ => (p i).stretch (le i)) tendsto_id fun _ => ⟨(off i k).symm, Class.bot _⟩)
      (parts ▸ Option.rec ((Reads.bot (Y := Y i) (ι := Unit)).value_eq.symm ▸ Reads.bot) fun _ => reads) large (by simpa) pε (by positivity)
    simp only [parts, sup, Option.elim'_none, Option.elim'_some, bot_sup_eq, sup_eq_right.2 (Reads.bot.sections_mono reads fun _ => bot_le)] at has
    refine has.imp fun _ => .imp fun b => .imp_right <| .imp_right fun l => ?_
    have e : ((C i).hom.frame (B i k)).unit = r := by simpa [unit] using (C i).hom.unit_eq (m i k)
    have a := F.excess_std inv (F.algebraic f.mem) sites ⟨(C i).V.subset_full f.mem, f.small, f.wide⟩ (d := d) (by simpa [(C i).hom.width_eq (m i k), width] using above i)
    have c := (F.algebraic f.mem).excess_frame_mixed_eq_add sites (std n d) ψ
    simp only [Frame.rk_space, (Y i).rk_frame, e, (C i).hom.width_eq (m i k), width, Scaling.one_scale, one_mul] at a c
    have pu := (Y i).unit_pos
    obtain ⟨z, hz⟩ : ∃ z, z * (Y i).unit = exc ((Y i).frame _) (mixed (Y i) (C i).φ.pt (std n d) ((C i).hom.frame (B i k)) ψ) := ⟨_, div_mul_cancel₀ _ pu.ne'⟩
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le, ← hz, mul_div_cancel_right₀ _ pu.ne'] at l
    constructor <;> refine le_of_mul_le_mul_left ?_ pu
    · linear_combination a.1 - c - hz + (Y i).unit * (l.1 + small.le)
    · linear_combination a.2 + c + hz + (Y i).unit * (l.2 + small.le)
  have : x i ≤ x j + δ / 5 := by rw [abs_le] at close; fin_cases i <;> fin_cases j <;> simp <;> linarith
  linarith [(mx i).1, (mx j).2]

end SteinbergForms.Sections
