import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.GoodTest.WallDivisor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Assembly.TotalSpace.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Good
open Filter Topology Summit.Main _root_.FormsAsCovers.Summit.Joint Far.Short
open Real (exp exp_pos)
open Grand (resGL frank)
open Grand.Limit (Divisors IsConvex majorant)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Fibres (polars)
open FormsAsCovers.Summit.Transport (IsAmple Dom cost cost_twist_constant_pos)
open FormsAsCovers.Summit.Exact (Pulls)
variable {G : Given} {C : Choices G} {u v : C.T.P → ℝ}

variable (C) in
abbrev baseOf := C.T.toBase C.target.square.full

variable (C) in
abbrev tameSize := (C.T.tameBase C.target.square.full).size

theorem tameSize_mem (p) : tameSize C p ∈ Set.Icc 0 (majorant p) := ⟨(C.T.tameBase _).nonneg p, (C.T.tameBase _).le p⟩

variable (C u) in
def IsSolid : Prop := IsConvex u ∧
  ∀ ε > 0, ∃ Δ, Grand.IsPolytope Δ ∧ ∀ p, Δ ((baseOf C).val p) - ε * tameSize C p ≤ u p ∧ u p ≤ Δ ((baseOf C).val p) + ε * majorant p

namespace IsSolid
theorem convex (h : IsSolid C u) : IsConvex u := h.1

theorem of_limit (cv : IsConvex u) (h : ∀ ε > 0, ∃ v, IsSolid C v ∧ ∀ p, |u p - v p| ≤ ε * tameSize C p) : IsSolid C u := ⟨cv, fun ε z =>
  let ⟨v, k, l⟩ := h _ (half_pos z); (k.2 _ (half_pos z)).imp fun _ => .imp_right fun i p => by
    constructor <;> linarith [i p, abs_le.1 (l p), mul_le_mul_of_nonneg_left (tameSize_mem p).2 z.le]⟩

theorem unit (ψ) : IsSolid C ((baseOf C).val · ψ) := ⟨Divisors.unit_mem ((C.T.mem_units _).2 ⟨_, rfl⟩), fun _ z => ⟨(· ψ), ⟨{ψ}, by simp⟩, fun p =>
  ⟨sub_le_self _ (mul_nonneg z.le (tameSize_mem p).1), le_add_of_nonneg_right (mul_pos z (Grand.Limit.majorant_pos p)).le⟩⟩⟩

theorem zero : IsSolid C 0 := by simpa using! unit (C := C) 0

theorem add (a : IsSolid C u) (b : IsSolid C v) : IsSolid C (u + v) := ⟨a.1.add b.1, fun _ z =>
  let ⟨⟨x, i, l⟩, y, j, k⟩ := And.intro (a.2 _ (half_pos z)) (b.2 _ (half_pos z)); ⟨_, i.add j, fun p => by simp only [Pi.add_apply]; constructor <;> linarith [l p, k p]⟩⟩

theorem sup (a : IsSolid C u) (b : IsSolid C v) : IsSolid C (u ⊔ v) := ⟨Divisors.sup_mem a.1 b.1, fun _ z => let ⟨⟨_, i, l⟩, _, j, k⟩ := And.intro (a.2 _ z) (b.2 _ z)
  ⟨_, i.sup j, fun p => ⟨(max_sub_sub_right ..).ge.trans (max_le_max (l p).1 (k p).1), (max_le_max (l p).2 (k p).2).trans (max_add_add_right ..).le⟩⟩⟩

theorem exists_abs_le {Δ} (q : Grand.IsPolytope Δ) : ∃ M, ∀ p, |Δ ((baseOf C).val p)| ≤ M * tameSize C p := by
  obtain ⟨s, ne, rfl⟩ := q
  choose M l using (C.T.isTame C.target.square.full).bound
  refine ⟨s.sup' ne M, fun p => ?_⟩
  obtain ⟨ψ, m, e⟩ := s.exists_mem_eq_sup' ne ((baseOf C).val p)
  exact (congrArg abs e).trans_le ((l ψ p).trans (mul_le_mul_of_nonneg_right (s.le_sup' M m) (tameSize_mem p).1))

theorem smul (a : IsSolid C u) {t : ℝ} (pos : 0 ≤ t) : IsSolid C (t • u) := ⟨Divisors.smul_mem pos a.1, fun ε z => by
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt (half_pos z) t
  obtain ⟨Δ, poly, l⟩ := a.2 δ δ0
  obtain ⟨M, le⟩ := exists_abs_le poly
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (half_pos z) M
  obtain ⟨q, x, y⟩ := exists_rat_btwn (lt_add_of_pos_right t η0)
  refine ⟨_, poly.ratCast_smul (Rat.cast_pos.1 (pos.trans_lt x)).le, fun p => ?_⟩
  obtain ⟨s0, s1⟩ := tameSize_mem (C := C) p
  have near : |(q - t) * Δ ((baseOf C).val p)| ≤ ε / 2 * tameSize C p := by
    rw [abs_mul, abs_of_pos (sub_pos.2 x)]
    linarith only [mul_le_mul (sub_le_iff_le_add'.2 y.le) (le p) (abs_nonneg _) η0.le, mul_le_mul_of_nonneg_right tiny.le s0]
  simp only [Pi.smul_apply, smul_eq_mul]
  constructor <;> linarith only [abs_le.1 near, mul_le_mul_of_nonneg_left (l p).1 pos, mul_le_mul_of_nonneg_left (l p).2 pos, mul_le_mul_of_nonneg_right small.le s0,
    mul_le_mul_of_nonneg_right small.le (s0.trans s1), mul_le_mul_of_nonneg_left s1 z.le]⟩

theorem size : IsSolid C (tameSize C) := ⟨(C.T.tameBase _).convex, fun ε z => ((C.T.isTame _).below ε z).imp fun _ => .imp_right fun l p =>
  ⟨(sub_le_self _ (mul_nonneg z.le (tameSize_mem p).1)).trans (sub_nonneg.1 (l p).1), sub_le_iff_le_add'.1 (l p).2⟩⟩

theorem det (f) : IsSolid C fun p => (C.pr p).det.G f := let ⟨ψ, e⟩ := C.T.exists_exp C.target.square.full f; (congrArg _ (funext e)).mp (unit ψ)

theorem leg {c : C.T.P → Grand.Chain (Graph.base G.n)} (k : ∀ f, IsSolid C fun p => (c p).G f) : IsSolid C (c · |>.z) :=
  have neg (f) : IsSolid C fun p => -(c p).G f := by simpa only [map_neg] using k (-f)
  (congrArg _ (funext fun _ => inv_mul_eq_div ..)).mp (((show IsSolid C fun p => -(c p).anomaly 2 from neg _).sup zero).smul (inv_pos.2 (Real.log_pos one_lt_two)).le)

theorem fast : IsSolid C C.fast := leg det

theorem slow : IsSolid C C.slow := leg fun f => by simpa only [Grand.Chain.mirror_G] using det _

variable {A : C.T.counted.Atlas} {R : Far.ModelWithoutLines C.o C.𝓖 A.model (fun (g : Unit → Special G.n) p => (g ())⁻¹ • p) (C.T.place · |>.1.det)}
  (k : Summit.Total.IsInnerBase C.target.square.full R.toFooted)
include k

theorem own {Y : Type} [Divisors Y] {c : Y → _} {υ u} (h : Summit.Exact.IsOwn C.o c υ u) {ρ : C.T.P → Y} (g : GL (Fin (Graph.base G.n)) Grand.𝔸) (chain : ∀ p, c (ρ p) = g • (C.pr p).det)
    (line : υ ∘ ρ = 0) (cv : IsConvex (u ∘ ρ)) : IsSolid C (u ∘ ρ) := .of_limit cv fun ε z => by
  obtain ⟨M, M0, gauge⟩ := R.seeded.gauge_smul g
  rw [show R.seeded.size = tameSize C from k.size_eq] at gauge
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z M
  obtain ⟨v, built, near⟩ := h.near δ pos
  replace built : Summit.Exact.IsBasePolytope (fun p => g • (C.pr p).det) 0 (v ∘ ρ) := line ▸ funext chain ▸ built.comp ρ
  have each (f) : IsSolid C fun p => (g • (C.pr p).det).G f := by
    simpa only [Grand.Chain.smul_G, map_sub, map_smul, smul_eq_mul] using
      det (C := C) (g⁻¹ • f - f 0 • g⁻¹ • Grand.Chain.origin (Graph.base G.n) - (∫ x, f x) • g⁻¹ • Grand.Test.mirror (Grand.Chain.origin (Graph.base G.n)))
  refine ⟨v ∘ ρ, built.rec each (fun _ => by simpa using zero) (fun _ _ => add) (fun z _ a => a.smul z) fun _ _ => sup, fun p => ?_⟩
  have := (tameSize_mem (C := C) p).1
  exact (near (ρ p) (M * tameSize C p) (by positivity) (chain p ▸ (gauge · p))).trans (by grw [show υ (ρ p) = 0 from congrFun line p, abs_zero, ← small]; linarith)

theorem wall (s : ℝ) : IsSolid C fun p => C.classes.far.Z (Summit.Exact.place C.k (-s) p, 0) :=
  own k C.classes.far.own (ρ := fun p => (Summit.Exact.place C.k (-s) p, 0)) _ (fun p => (Far.exists_scale (G := G) (-s)).choose_spec (C.pr p)) rfl
    (Summit.Exact.pulls_place (k := C.k) (-s) (Line.isConvex_middle (convex_wall C)))

theorem isSolid_neg_of_isConvex (s : ℝ) (cv : IsConvex (-C.bandData.B s)) : IsSolid C (-C.bandData.B s) := (congrArg (IsSolid C <| -·) (C.classes.class_params_eq.2.2.2 s)).mpr <|
  own k C.classes.outer.own (ρ := Summit.Exact.place C.k (-s)) _ (fun p => (Far.exists_scale (G := G) (-s)).choose_spec (C.pr p)) rfl ((congrArg (IsConvex <| -·) (C.classes.class_params_eq.2.2.2 s)).mp cv)
end IsSolid

variable (C) in
theorem exists_vertices : ∃ E : Submodule ℚ (baseOf C).counted.E, Countable E ∧ ∀ ⦃u⦄ ⦃a : ℝ⦄, IsSolid C u → 0 < a → tameSize C ≤ a • u → ∀ θ > 0, ∃ s : Finset E,
    ∀ p, (∀ ψ ∈ s, (baseOf C).val p ψ.1 ≤ u p) ∧ ∃ ψ ∈ s, u p ≤ (baseOf C).val p ψ.1 + θ * majorant p := by
  classical
  obtain ⟨D, count, dense⟩ := Summit.Total.inner_dense C.target.square.full
  have := count.to_subtype
  refine ⟨.span ℚ (.range (Subtype.val : D → (baseOf C).counted.E)), inferInstance, fun u a k a0 large θ θ0 => ?_⟩
  obtain ⟨M, bound⟩ := Divisors.exists_le k.1
  obtain ⟨ε, ε0, small, tiny⟩ := (((continuous_const_mul (3 * a * M + 2)).tendsto 0 |>.eventually_le_const (u := θ) (by simpa)).and
    ((continuous_const_mul (3 * a)).tendsto 0 |>.eventually_le_const (u := 1) (by simp))).exists_gt
  obtain ⟨_, ⟨s, ne, rfl⟩, near⟩ := k.2 ε ε0
  choose χ mem close using (dense · ε ε0)
  replace close (ψ p) : |(baseOf C).val p (χ ψ) - (baseOf C).val p ψ| ≤ ε * tameSize C p := by
    have := (C.T.innerBase C.target.square.full).isPull.abs_sub_le (close ψ) p
    erw [(Counted.Base.descends_unit (B := C.T.innerBase _) _).pull_eq, (Counted.Base.descends_unit (B := C.T.innerBase _) _).pull_eq, Counted.Base.descends_size.pull_eq] at this
    exact this
  obtain ⟨r, lo, hi⟩ := exists_rat_btwn (show 1 - 3 * a * ε < 1 - 2 * a * ε by linarith only [mul_pos a0 ε0])
  have r0 : (0 : ℝ) ≤ r := by linarith only [lo, tiny]
  refine ⟨s.image fun ψ => r • ⟨χ ψ, Submodule.subset_span ⟨⟨_, mem ψ⟩, rfl⟩⟩, fun p => ?_⟩
  obtain ⟨s0, s1⟩ := tameSize_mem (C := C) p
  replace large : tameSize C p ≤ a * u p := large p
  have u0 := nonneg_of_mul_nonneg_right (s0.trans large) a0
  have val (ψ) : (baseOf C).val p (r • χ ψ) = r * (baseOf C).val p (χ ψ) := map_rat_smul ..
  obtain ⟨ψ, m, e⟩ := s.exists_mem_eq_sup' ne ((baseOf C).val p)
  refine ⟨Finset.forall_mem_image.2 fun ψ m => (val ψ).trans_le ?_, _, Finset.mem_image_of_mem _ m, le_of_le_of_eq ?_ (congrArg (· + _) (val ψ).symm)⟩
  · have : (baseOf C).val p (χ ψ) ≤ (1 + 2 * a * ε) * u p := by
      linarith only [(abs_le.1 (close ψ p)).2, (near p).1, s.le_sup' ((baseOf C).val p) m, mul_le_mul_of_nonneg_left large ε0.le]
    grw [this, hi]; nlinarith only [mul_nonneg (sq_nonneg (a * ε)) u0]
  have : u p - 2 * ε * majorant p ≤ (baseOf C).val p (χ ψ) := by linarith only [(abs_le.1 (close ψ p)).1, (near p).2, e, mul_le_mul_of_nonneg_left s1 ε0.le]
  have m0 := s0.trans s1
  linarith only [mul_le_mul_of_nonneg_left this r0, mul_le_mul_of_nonneg_right lo.le u0, mul_le_mul_of_nonneg_right small m0,
    mul_le_mul_of_nonneg_left (le_of_abs_le (bound p)) (mul_pos a0 ε0).le, mul_le_mul_of_nonneg_right (show (r : ℝ) ≤ 1 by linarith only [hi, mul_pos a0 ε0]) (mul_nonneg ε0.le m0)]

end FormsAsCovers.Summit.Robustness.Good
