import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RegularPairs.JoiningFamily

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.RegularPairs
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt)
open scoped ENNReal NNReal
open Diagonal (Native IsLarge)
open Covers (Cvx In Respects total)
open Transport.Frame (rowsOf)

section
variable {P P₀ κ : Type} [Divisors P] [Divisors P₀] {d d₀ N : ℕ} {X : Summit.Model P d} {X₀ : Summit.Model P₀ d₀} {Y : X.Over} {H h : (convex P).Convex} {θ : ℝ}
local notation "𝐡" => Tests.Space.polar h

theorem exists_offset {M : Bool → Y.Mod H} (dom : h.1 ∈ Deg H) (large : IsLarge h.1) (big : X.IsBig H) (am : IsAmple (Y.all.rich H) (down dom 𝐡)) (mem : θ ∈ Set.Ioc 0 1)
    (few : ∀ k a, {x : ℝ | ¬IsSteady (M k) (a + x • (convex P).polar H)}.Countable) (a) : ∃ v, IsOffset θ v ∧ ∀ k, IsSteady (M k) (-down dom (a + v)) := by
  obtain ⟨c, le⟩ := (large.eventually_le H.2).exists
  obtain ⟨b, p, small⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 ((Covers.eventually_narrow am (half_pos mem.1)).and
    (nhdsWithin_le_nhds (((continuous_mul_const c).tendsto' 0 0 (zero_mul _)).eventually_le_const one_half_pos)))
  obtain ⟨x, good, m⟩ := ((Set.countable_iUnion (few · (-down dom (a + (θ / 2) • 𝐡)))).dense_compl ℝ).exists_between (neg_lt_zero.2 p)
  obtain ⟨⟨z, narrow⟩, (tiny : -x * c ≤ 1 / 2)⟩ := small (x := -x) ⟨neg_pos.2 m.2, neg_lt.1 m.1⟩
  have wide : In 1 (down dom 𝐡) (-x • (convex P).polar H) := (In.of (Cvx.polar.smul z.le) narrow).mono am.nef (by linarith [mem.2])
  let g : Deg h := ⟨-x • H.1, 1, by first | exact wide | (rw [Nat.cast_one]; exact wide) | (rw [In, one_smul] at wide; rw [one_smul]; exact wide)⟩
  refine ⟨(θ / 2) • 𝐡 + g, ⟨mem, (Cvx.of (a := g) (big.smul z).1).congr, (Cvx.of (a := (θ / 2) • 𝐡 - g) narrow).congr,
    add_nonneg (smul_nonneg (half_pos mem.1).le large.nonneg) (big.smul z).nonneg, fun p => ?_⟩, fun k => ?_⟩
  · change θ / 2 * h.1 p + -x * H.1 p ≤ _
    nlinarith [mul_le_mul_of_nonneg_left (show H.1 p ≤ c * h.1 p from le p) z.le, show 0 ≤ h.1 p from large.nonneg p, mem.2]
  convert not_not.1 fun bad => good (Set.mem_iUnion.2 ⟨k, bad⟩) using 1
  simp only [map_add, show down dom g = -x • (convex P).polar H from rfl]; module

theorem eventually_growth (d : ℕ) (m : ℝ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ((1 + δ) ^ d - 1) * m ≤ ε :=
  nhdsWithin_le_nhds (((by fun_prop : Continuous fun δ : ℝ => ((1 + δ) ^ d - 1) * m).tendsto' 0 0 (by simp)).eventually_le_const pos)

theorem tendsto_ev (D) : Tendsto ev ((X.self.nearby D).comap X.self.embed) ((X.self.nearby D).comap X.self.embed) :=
  tendsto_comap_iff.2 (((Covers.nearby_move TestsBoundedBy.even D).comp tendsto_comap).congr fun c => (map_ev X.self.embed c).symm)

theorem quotient_mono {A : Native X} {T} {g : κ → Deg h} {δ m η η' ζ Γ Z x} (q : A.Quotient T g N δ m η ζ Γ Z x) (l : η ≤ η') : A.Quotient T g N δ m η' ζ Γ Z x :=
  have tame {Z x} (t : A.Tame T N δ m η Z x) : A.Tame T N δ m η' Z x :=
    ⟨t.1, ⟨t.fair.1, fun a p q => (t.fair.2 a p q).trans (by gcongr)⟩, t.has.mono le_rfl l, fun n o => (t.margin n o).trans (by gcongr), t.bounded⟩
  { q with tame := q.tame.imp fun _ => .imp tame tame }

variable {ι : Type} {pull : (P₀ → ℝ) → P → ℝ} {U : P → ℝ} {f : X₀.Hom X pull} {l : Filter ι} {L : ι → Compare.Level X pull U} {Y : ι → X.Over} {M : ∀ i, Bool → (Y i).Mod (L i).H}
  {R : ∀ i a, Submodule (Y i).Cᵐᵒᵖ ((total (M i)).obj a)} {w ζ : ℝ}

variable (f) in
abbrev pulled (L : Compare.Level X pull U) (e : ℝ) := {s | s ∈ X.self.secs (e • L.Z.1) ∧ IsPulled f (e • L.z.1) s}

theorem eventually_linear (akin : Compare.Akin f l L w ζ M R) (large : IsLarge U) (up : ∀ i, 0 ≤ (L i).Z.1) (far : N + 1 ≤ w) : ∀ᶠ i in l, IsLinear (pulled f (L i)) (N + 1) (R i) := by
  have low : -w ≤ 0 := by linarith [N.cast_nonneg (α := ℝ)]
  filter_upwards [akin.const, akin.base] with i const base
  refine ⟨⟨(L i).fixed.symm ▸ large.nonneg, up i⟩, ⟨⟨1, X.self.all.one (by simp), map_one X.self.fn⟩, 1,
    by simpa using nearby_sec (Y := X₀.self) (l := iteratedPairUltrafilter.1) (.of_forall fun _ => X₀.self.all.one le_rfl), by simpa using! map_one mk₂⟩, fun m => m.1, const, ?_⟩
  rintro a b e p q x y z _ ⟨-, c, lim, rfl⟩
  exact ⟨_, rfl, fun δ pos => (base (le_trans ⟨low, low⟩ p) (q.trans ⟨far, far⟩) x y z δ pos).imp fun _ => .imp_right fun k =>
    (((tendsto_ev _).comp (tendsto_comap_iff.2 lim)).eventually k).mono fun q k => map_ev f.change.hom (c q) ▸ k⟩

theorem isSlowFamily {h : ι → (convex P).Convex} {A : ι → Native X} {Φ : ∀ i, ℝ × ℝ → (A i).Sub} {m} {𝔅 : (P → ℝ) → _} (akin : Compare.Akin f l L w ζ M R) (large : IsLarge U) (far : N ≤ w)
    (base : ∀ᶠ i in l, ∀ e > (0 : ℝ), 𝔅 (e • (L i).Z.1) ⊆ pulled f (L i) e) (mono : ∀ i, Monotone (Φ i)) (full : ∀ i a, (A i).Full (Φ i a))
    (k : ∀ᶠ i in l, Follows N (h i) (pulled f (L i)) m (R i) (A i) (Φ i)) : Diagonal.IsSlowFamily 𝔅 U l (L · |>.Z.1) h A N ↑(m + m) Φ := by
  refine ⟨N.cast_nonneg, mono, full, k.mono fun _ => (·.bounded), ?_, fun {u t θ} pu pt pθ top ε pε => ?_⟩
  · filter_upwards [base, k] with i base k a b e c p q r lt _ s m using Gauge.eq_zero _ (k.base p.1 q r.le lt s (base e r m))
  obtain rfl | _ := l.eq_or_neBot
  · exact ⟨1, one_pos, fun _ _ => eventually_bot⟩
  have big : X.IsBig U := large.isBig (L k.exists.choose).nef le_rfl
  obtain ⟨⟨x, y⟩, x', y'⟩ : (0 ≤ u.1 ∧ 0 ≤ u.2) ∧ u.1 + (t + θ) ≤ N ∧ u.2 + θ ≤ N := ⟨pu, top⟩
  obtain ⟨e, pe, rfl⟩ : ∃ e : ℝ≥0, 0 < e ∧ ↑(e + e + e) = ε := ⟨⟨ε / 3, by positivity⟩, NNReal.coe_pos.1 (div_pos pε three_pos), add_thirds ε⟩
  obtain ⟨ω, pω, letters⟩ := akin.letters (a := (u.1 + θ / 2, u.2 + θ / 2)) (b := u + (t + θ, θ)) (by constructor <;> dsimp <;> linarith) (top.trans ⟨far, far⟩) pt
    (by dsimp; linarith) (by dsimp; linarith) e pe
  obtain ⟨ν, small, ⟨pν, one⟩, ⟨-, narrow⟩, -, tiny⟩ := ((eventually_growth d m (NNReal.coe_pos.2 pe)).and (inter_mem (Ioc_mem_nhdsGT one_pos) 
    (inter_mem (Ioo_mem_nhdsGT pω) (Ioo_mem_nhdsGT (NNReal.coe_pos.2 pe))))).exists
  obtain ⟨η, pη, near⟩ := ((hasBasis_nearby _).comap _).eventually_iff.1 (((tendsto_ev _).eventually letters).and
    (tendsto_comap.eventually (eventually_fraction (Divisors.smul_mem pt big.1) (big.smul pν).1 (big.smul pν).3 (half_pos pν))))
  refine ⟨η, pη, fun c o => ?_⟩
  obtain ⟨letter, σ, den, β, num, rank, near⟩ := near o
  obtain ⟨τ, den, close⟩ := Compare.exists_near_unit (s := X.self.fn σ) (big.smul pν).1 ⟨σ, den, rfl⟩
  replace near : ‖X.self.embed c * τ - X.self.fn β‖ ≤ ν := by
    grw [norm_sub_le_norm_sub_add_norm_sub _ (X.self.embed c * X.self.fn σ), ← mul_sub, OpField.rank_mul_le_right]; linarith
  filter_upwards [letter, k] with i letter k
  refine ⟨_, near.trans (by push_cast; linarith [e.coe_nonneg]), (k.takes (t := t) (a := (u.1 + θ / 2, u.2 + θ / 2)) (by constructor <;> constructor <;> dsimp <;> linarith)
    (by constructor <;> dsimp <;> linarith) (by constructor <;> dsimp <;> linarith) (by constructor <;> dsimp <;> linarith) letter ⟨pν.le, one⟩ narrow τ.isUnit den
      ⟨β, num, rfl⟩ near small).trans (by simp only [ENNReal.ofReal_coe_nnreal, ENNReal.coe_add, le_rfl])⟩

end

set_option maxHeartbeats 800000 in
theorem exists_hasRegularLatticePairs (d N : ℕ) [NeZero d] : ∃ K, ∀ᶠ w in atTop, HasRegularLatticePairs d N w K := by
  obtain ⟨K, C, far, two, quotient⟩ := exists_quotient d N
  have c := Transport.cost_twist_constant_pos d K
  refine ⟨.mk (cost d K) c.le, (eventually_ge_atTop (K + 1)).mono fun w wide => ?_⟩
  intro P P₀ ι κ _ _ _ d₀ X X₀ pull U f l L Y E R h dom T g 𝔅 ζ s large plain kills base smooth akin size ε pε
  choose eq up plain γ using plain
  obtain ⟨d0, N0⟩ := And.intro (d.cast_nonneg (α := ℝ)) (N.cast_nonneg (α := ℝ))
  have above i : U ≤ (h i).1 := (L i).fixed.ge.trans ((le_add_of_nonneg_right (up i)).trans (eq i).ge)
  have suits i : IsSuited (T i) := ⟨plain i, large.imp fun c k => ⟨k.1, k.2.trans (smul_le_smul_of_nonneg_left (above i) k.1.le)⟩, γ i, ‹_›⟩
  have vol i := (large.isBig (X := X) (h i).2 (above i)).3
  obtain ⟨η, pη, rfl⟩ : ∃ η > 0, (2 * C + 4) * η = ε := ⟨ε / (2 * C + 4), by positivity, mul_div_cancel₀ _ (by positivity)⟩
  generalize es : NNReal.mk (cost d K) c.le * s = S
  obtain ⟨θ, ready, mem⟩ := ((eventually_all.2 fun k => eventually_ready (s := S) (smooth k) wide (fun i => (suits i).large.nonneg.trans (eq i).le)
    (size.mono fun _ o => es ▸ mul_le_mul_of_nonneg_left (o k) c.le) pη).and (Ioc_mem_nhdsGT one_pos)).exists
  have pθ := mem.1
  obtain ⟨μ, pμ, many⟩ := ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop (S * S / (η * (θ / 2) ^ d)))).exists
  have scale i {t : ℝ} (p : 0 ≤ t) : μ / X.vol (h i) * X.vol (t • (h i).1) = μ * t ^ d := by rw [Summit.Free.vol_smul X (h i).2 p]; have := vol i; field_simp
  obtain ⟨m, em⟩ : ∃ m : ℝ≥0, μ * (2 * N + 3 * d + 2) ^ d = m := ⟨_, (Real.coe_toNNReal _ (by positivity)).symm⟩
  have pos i := div_pos pμ (vol i)
  refine ⟨m, _, pos, ?_⟩
  filter_upwards [eventually_growth d m (NNReal.coe_pos.2 pη), Icc_mem_nhdsGT pθ] with δ small narrow
  let Good i v (Z : Bool → _) Φ := Follows N (h i) (pulled f (L i)) m (R i) (RegularPairs.two (Y i) (pos i)) Φ ∧ IsOffset θ v ∧ ∀ k,
    (RegularPairs.two (Y i) (pos i)).Quotient (T i) (g i) N δ m ((2 * C + 4) * η) S (free (Y i) (pos i) v k) (Z k) (testOf (T i) ((E i k).obj.chi <| down (dom i) ·)) ∧
      Joins (Y i) (pos i) U (L i).Z.1 N (ζ + (2 * C + 4) * η) v Z Φ k
  let Families i := {Φ : ℝ × ℝ → _ // Monotone Φ ∧ ∀ a, (RegularPairs.two (Y i) (pos i)).Full (Φ a)}
  have _ i : Nonempty (Families i) := ⟨⊥, monotone_const, fun _ _ => bot_le⟩
  suffices good : ∀ᶠ i in l, ∃ (v Z : _) (Φ : Families i), Good i v Z Φ.1 by
    simp only [Filter.skolem] at good
    obtain ⟨v, Z, Φ, good⟩ := good
    exact ⟨v, Z, _, isSlowFamily akin large (by linarith) base (Φ · |>.2.1) (Φ · |>.2.2) (good.mono fun _ => And.left), good.mono fun _ k => ⟨k.2.1.cvx, k.2.1.mem, k.2.2⟩⟩
  filter_upwards [eventually_all.2 ready, kills, akin.graph, eventually_linear (N := N) akin large up (by linarith)] with i ready kills graph lin
  choose M j ready using ready
  have polar : (L i).p = down (dom i) ((convex P).polar (h i)) := Subtype.ext (eq i).symm
  have F k : Flat fun _ => M k := (nonempty_flat (L i).big (fun a => (ENNReal.exists_nat_gt ((ready k).plain.isOver a).finite).imp fun _ l _ => l.le) (ready k).thick).some
  have thick := areThick_total F (ready · |>.thick)
  obtain ⟨v, o, steady⟩ := exists_offset (dom i) (suits i).large (L i).big (polar ▸ (L i).ample) mem (ready · |>.steady) ((3 * d : ℝ) • (convex P).polar (h i))
  choose φ onto q using fun k => quotient (ζ := S) (m := m) (F k) (pos i) (suits i) (L i).big (polar ▸ (L i).ample) (polar ▸ ready k) o (steady k) kills
    (fun a m => (ready k).size ((polar ▸ m : In _ (L i).p a).mono (L i).ample.nef (by linarith)))
    (by rw [scale i (by positivity)]; rw [div_le_iff₀ (by positivity)] at many; linarith) (by rw [scale i (by positivity), ← em]; gcongr μ * ?_ ^ d; linarith) narrow small
  refine ⟨v, fun k D => ((φ k).ker (down (dom i) (D + -(3 * d : ℝ) • (convex P).polar (h i)))).map (into _ (pos i) k),
    ⟨_, (lifts φ).mono (lin.comap (totalMap j)), fun _ c => Submodule.map_le_iff_le_comap.1 ((lifts φ).full (lin.comap (totalMap j)) c)⟩,
    follows φ lin (totalMap j) thick (eq i) (.of ((L i).base ▸ f.isPull.convex (L i).z.2)) o ((scale i (by positivity)).trans em).le, o,
    fun k => ⟨quotient_mono (quotient_into k (plain i) (q k)) (by gcongr; grw [← le_self_add, two_mul, ← le_self_add]), ?_⟩⟩
  rw [show ζ + (2 * C + 4) * η = ζ + 2 * (η + η) + (C * η + C * η) by ring]
  refine joins φ (lin.comap (totalMap j)) thick (dom i) (eq i) mem k (fun t ⟨p, q⟩ => ?_) (polar ▸ onto) fun t ⟨p, q⟩ => ?_
  · have off k : Exact.off Rk ((j k).app (t • (L i).p)).hom ≤ η := add_le_of_nonpos_of_le (Rk.eq_zero (LinearMap.ker_eq_bot.2 ((ready k).injective _)).le).le
      ((ready k).onto (in_ray (L i).ample.nef ⟨by linarith, by linarith⟩ rfl))
    refine (Exact.projectionDefect_comap_le Rk (f := fun k => ((j k).app (t • (L i).p)).hom)).trans ?_
    grw [graph t ⟨by linarith, by linarith⟩, Fintype.sum_bool, off, off]; simp
  exact ((ready _).ker_le _ (in_ray (L i).ample.nef ⟨by linarith, by linarith⟩ rfl) (smul_le_smul_of_nonneg_right (by linarith) (add_nonneg lin.pos.1 lin.pos.2)) Cvx.zero.congr).trans
    (ENNReal.coe_le_coe.2 (le_mul_of_one_le_left' (one_le_two.trans two)))

end FormsAsCovers.Summit.Robustness.RegularPairs
