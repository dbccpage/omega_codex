import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.OddRowSpanning
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.LatticeVolumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.FineSheafDeepModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.HalvesExistence.MonomialCombinations

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open GaussianFoundations.Galois
open scoped Grand.Volume
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d}

theorem alike_empty {Y : X.Over} {H} (p Q Z : Deg H) (𝓕 J 𝓑 ε) (M : Bool → Y.Mod H) (R) : Alike p Q Z 𝓕 J ∅ 𝓑 ε M R := ⟨nofun, nofun⟩

variable (X) in
theorem exists_presented_fine {K : ℝ} (K0 : 0 ≤ K) : ∀ᶠ K' : ℝ in atTop, ∀ {ω T η} (s), Tendsto ω (𝓝[>] 0) (𝓝 0) → T ∈ Set.Ioc 0 1 → 0 < η →
    ∃ c : Numbers, c.K = K ∧ c.T = T ∧ c.η = η ∧ c.s = s ∧ ∀ {Y : X.Over} {H} (g : Degrees X H) {𝒵} {E : Y.Cx H}, Transport.IsFine 𝒵 (K' • g.p) E → Transport.HasModulus g.p ω s E →
      ∃ M : Y.Mod H, (∀ a, In (c.range d) g.p a → dim M a = E.obj.chi a) ∧ Nonempty (Presented (M := fun _ => M) g c (c.step d) 𝒵 (fun _ => ⊥) Y.flat.flat) := by
  obtain ⟨K₁, main, l⟩ := ((exists_presented X K0).and (eventually_ge_atTop ((d + 2) * (K + 8)))).exists
  filter_upwards [exists_deep X (K := K₁) (l.trans' (by positivity))] with K' deep ω T η s lim mem z
  obtain ⟨c, rfl, a, b, e, main⟩ := main (ω := (s * ω ·)) s (by simpa using lim.const_mul s) mem z
  exact ⟨c, rfl, a, b, e, fun g _ _ fine mod => (deep g.big (g.ap _) fine mod lim).imp fun M h => ⟨fun a i => h.2.1 a (i.mono g.cp l), main g _ (c.step_spec d).1 fun _ => h.1⟩⟩

variable {Ω : Lin} [World Ω] [Arith Ω] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] {𝔠 : Blur.ModuleRanks.Setup Ω n} {P₀ : Type} [Divisors P₀] {d₀ : ℕ} [NeZero d]
  {X₀ : Summit.Model P₀ d₀} {π : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} {half : Far.Halves.Half X₀ X π} {Q : ℕ → P₀ → ℝ} {H : (convex P).Convex} (R : Robustness.Whole.Rays half Q H)
  (B : half.AveragingModelData 𝔠.M.X Q) {k : ℝ} (z : 0 < k)

include z in
theorem volumes_scene (F : Polarises (2 * frank n - 2) X R.Z) (deep : ∀ E ∈ half.cone, ∃ x ≥ (0 : ℝ), X.Effective (x • R.Z.1 - E)) (deg : ∀ j, π (Q j) ∈ Deg H ∧ B.Z.W j ∈ Deg H)
    {w : ℕ × ℕ → Deg H} (cw : ∀ i, Cvx (w i) ∧ 0 ≤ (w i).1) (small : ∀ ε > (0 : ℝ), ∀ᶠ i in Robustness.Whole.pairs, (w i).1 ≤ ε • B.Z.W i.2) {b y : ℝ} (b0 : 0 < b) (y0 : 0 < y) :
    HasVolumes (2 * frank n - 2) B.Z (π ∘ Q) Robustness.Whole.pairLevelIndexing.fst Robustness.Whole.levels (fun q => ↑(b • (k * R.scale q) • R.Z + y • w q.1))
      (fun q => X.vol (π (Q q.1.2) + ↑((k * R.scale q) • R.Z) + ↑(w q.1))) (b ^ F.e) :=
  have le {a b : Deg H} (h : half.Below a b) : Polarises.GenericFibreLe X R.Z a b := fun t p =>
    let ⟨E, m, h⟩ := h t p; (deep E m).imp fun _ => .imp_right fun k => (h.add k).mono (le_of_eq (by push_cast; module))
  let ⟨j, close⟩ := (B.close 2 one_lt_two).exists
  F.hasVolumes deg (fun j => half.pull (B.convex j)) B.holds.mono B.holds.nonneg ⟨(2 : ℝ) • ⟨_, (deg j).1⟩, Cvx.smul (a := ⟨_, (deg j).1⟩) (half.pull (B.convex j)) two_pos.le, fun m => le (close m)⟩
    (B.narrow.imp fun _ => .imp_right fun h m => (h m).imp fun _ => le) Robustness.Whole.runs (fun _ h => Robustness.Whole.eventually_levels.2 (Robustness.Whole.map_levels ▸ h))
    (fun i => (tendsto_natCast_atTop_atTop.comp (R.top i)).const_mul_atTop z) cw (Robustness.Whole.map_levels ▸ small) b0 y0

variable (F : Robustness.Whole.Level → Type) [∀ q, OpField (F q)] [∀ q, Algebra ℚ (F q)] (U : Set (X.self.all.Alg H)) (Z : Robustness.Whole.Level → Set (RamanujanBound.Axes.Form (X.self.all.deg H)))
  {N : ℕ} (N0 : 0 < N) {𝓑 : Finset ℕ} (mem : ∀ t ∈ Finset.Icc 1 N, t * R.k ∈ 𝓑)

theorem valued_scene (Y : Robustness.Whole.Level → X.Over) : letI := B.consts; valued (R.scene B F U Z N N0 𝓑 mem) Y = R.scene B (Y · |>.C) U Z N N0 𝓑 mem := rfl

def coefficients (large : ∀ q, 0 < R.scale q) (s : ℝ) : letI := B.consts
    Coefficients (R.scene B F U Z N N0 𝓑 mem) (.range (emb half.B.L (Far.Halves.moved X₀ X half.change).F)) (fun q => ↑((k * R.scale q) • R.Z)) fun b => b.1 / k + s := by
  letI := B.consts
  have Z0 : 0 ≤ R.Z.1 := let ⟨s, _, e⟩ := R.base.out; e ▸ (Far.Halves.Half.le_span₀ s).1
  refine ⟨fun _ => .id _, fun _ _ => rfl, fun _ => (UltraPower.mk_surjective tripleUltrafilter).forall.2 fun c => ⟨_, tendsto_inf.2 ⟨tendsto_comap_iff.2 ?_,
    tendsto_principal.2 (.of_forall fun q => half.B.ground_le ⟨c q, rfl⟩)⟩, (emb_mk c).symm⟩, fun i D m _ => .imp fun f => .imp_left fun h =>
      tendsto_inf.2 ⟨tendsto_comap_iff.2 ((Far.Halves.tendsto_singleton (half.convex m.1)).1 h.1), tendsto_principal.2 (h.2.mono fun _ m => (B.weaves i.1).base.le m)⟩, fun q D ⟨_, x, l⟩ => ?_, fun i D ⟨_, x, l⟩ θ p => ?_, ?_⟩
  · exact (nearby_sec (Y := X.self) (.of_forall fun q => X.self.const_mem_sec fun _ => UltraPower.diag late (c q))).congr fun q => (fn_const ..).trans (X.self.full.change.const (c q)).symm
  · have := large q
    exact ⟨x / (k * R.scale q), by positivity, l.trans_eq (by push_cast; match_scalars; field_simp)⟩
  · exact ((((tendsto_natCast_atTop_atTop.comp (R.top i)).const_mul_atTop z).const_mul_atTop p).eventually_ge_atTop x).mono fun _ k =>
      l.trans ((Nat.cast_smul_eq_nsmul ℝ x R.Z.1).ge.trans ((smul_le_smul_of_nonneg_right k Z0).trans (mul_smul ..).le))
  rintro a b q _ ⟨_, ⟨⟨t, m, e⟩, f, rfl⟩, rfl⟩ -
  have := large q
  obtain lt | le := lt_or_ge (b.1 : ℝ) a.1
  · obtain ⟨x, big, x0⟩ := ((R.base.big.eventually_gt_atTop (X.vol X.first)).and (eventually_gt_atTop 0)).exists
    rw [← e, sec_neg (s := t) (t := (b.1 - a.1) * R.scale q / x) (Divisors.smul_mem x.cast_nonneg (half.convex R.base.mem)) ⟨_, X.isConvex_first, big⟩
      (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.2 lt) (by positivity)) (by positivity)) (by rwa [smul_smul, div_mul_cancel₀ _ (by positivity)])]; simp
  exact .inr ⟨by gcongr, fun _ => emb half.B.L (Far.Halves.moved X₀ X half.change).F f, tendsto_inf.2 ⟨tendsto_comap_iff.2 ((nearby_sec (.of_forall fun _ =>
    X.self.sec_le (le_of_eq (by push_cast; match_scalars; field_simp; ring)) m)).congr fun _ => e), tendsto_principal.2 (.of_forall fun _ => ⟨f, rfl⟩)⟩, (Diagonal.Seeds.raise_mk fun _ => _).symm⟩

structure Geometry (k x y : ℝ) where
  base : Polarises (2 * frank n - 2) X R.Z
  deep : ∀ E ∈ half.cone, ∃ x ≥ (0 : ℝ), X.Effective (x • R.Z.1 - E)
  deg (j : ℕ) : π (Q j) ∈ Deg H ∧ B.Z.W j ∈ Deg H
  j₀ : ℕ
  close (m : ℕ) : half.Below (π (Q m)) ((2 : ℝ) • π (Q j₀))
  grows : ∃ U, IsConvex U ∧ X.vol U < X.vol (U + π (Q j₀))
  large (q : Robustness.Whole.Level) : 0 < R.scale q
  w : ℕ × ℕ → Deg H
  ample (i : ℕ × ℕ) : IsAmple (X.self.all.rich H) (w i) ∧ 0 ≤ (w i).1
  small : ∀ ε > (0 : ℝ), ∀ᶠ i in Robustness.Whole.pairs, (w i).1 ≤ ε • B.Z.W i.2
  p : Robustness.Whole.Level → Deg H
  le (q : Robustness.Whole.Level) : Cvx (p q - (⟨_, (deg j₀).1⟩ + (k * R.scale q) • R.Z + w q.1))
  pos : 0 < k
  near : x ∈ Set.Icc 0 1 ∧ y ∈ Set.Icc 0 1

namespace Geometry
variable {R B} {x y : ℝ} (G : Geometry R B k x y) (q : Robustness.Whole.Level)

theorem cQ : Cvx (⟨_, (G.deg G.j₀).1⟩ : Deg H) := half.pull (B.convex _)

include G in
theorem cZ : Cvx ((k * R.scale q) • R.Z) := G.base.cvx.smul (mul_nonneg G.pos.le (Nat.cast_nonneg _))

abbrev degrees : Degrees X H where
  p := G.p q
  u := ⟨_, (G.deg G.j₀).1⟩ + (k * R.scale q) • R.Z + G.w q.1
  h := -(x • ⟨_, (G.deg G.j₀).1⟩ + (y • (k * R.scale q) • R.Z + G.w q.1))
  big := R.big
  ample := ample_of (G.ample q.1).1 one_pos (G.cQ.add (G.cZ q)).congr _
  le := G.le q
  near := ⟨(((G.le q).add (G.cQ.smul (sub_nonneg.2 G.near.1.2))).add ((G.cZ q).smul (sub_nonneg.2 G.near.2.2))).congr,
    ((((G.le q).add (G.cQ.smul (add_nonneg zero_le_one G.near.1.1))).add ((G.cZ q).smul (add_nonneg zero_le_one G.near.2.1))).add ((cvx (G.ample q.1).1).smul two_pos.le)).congr⟩

abbrev ray : Ray (G.degrees q) := ⟨_, _, _, G.cQ, G.cZ q, (G.ample q.1).1, ⟨B.holds.nonneg _, smul_nonneg (mul_nonneg G.pos.le (Nat.cast_nonneg _))
  (let ⟨s, _, e⟩ := R.base.out; (Far.Halves.Half.le_span₀ s).1.trans e.le), (G.ample _).2⟩, rfl, G.grows⟩

theorem vol_near : ∀ᶠ q in Robustness.Whole.levels, letI v := X.vol (π (Q q.1.2) + ↑((k * R.scale q) • R.Z) + ↑(G.w q.1)); letI v' := X.vol (G.degrees q).u; 0 < v' ∧ v' ≤ v ∧ v ≤ 2 ^ d * v' := by
  refine Robustness.Whole.eventually_levels.2 ((Robustness.Whole.map_levels ▸ Robustness.Whole.runs.later fun _ => G.j₀).mono fun i (l : _ ≤ i.2) => ?_)
  obtain ⟨E, m, one⟩ := G.close i.2 1 one_pos
  obtain ⟨s, -, two⟩ := G.deep E m
  filter_upwards [((tendsto_natCast_atTop_atTop.comp (R.top i)).const_mul_atTop G.pos).eventually_ge_atTop s] with n (le : s ≤ k * R.scale (i, n))
  have cv := (Cvx.add (a := ⟨_, (G.deg i.2).1⟩) (half.pull (B.convex _)) (G.cZ (i, n))).add (cvx (G.ample i).1)
  have cu := (G.degrees (i, n)).cu
  refine ⟨vol_pos R.big (G.degrees _).ample, Free.vol_mono X cu cv (add_le_add (add_le_add (B.holds.mono l) le_rfl) le_rfl), ?_⟩
  rw [← X.vol_smul cu two_pos.le]
  exact Effective.vol_le (((one.add two).add (.of_convex ((G.base.cvx.smul (sub_nonneg.2 le)).add (cvx (G.ample i).1)))).mono (le_of_eq (by push_cast; module))) cv (cu.smul two_pos.le)

abbrev setting {c : Numbers} {T : ℚ} {l 𝓣 ε s} {J : Site ↪ Site} {Y Y' : Robustness.Whole.Level → X.Over} {𝒵 : Robustness.Whole.Level → _} {M : ∀ q, Bool → (Y q).Mod H}
    {Rel : ∀ q a, Submodule (Y q).Cᵐᵒᵖ ((total (M q)).obj a)} (S : ∀ q, Presented (G.degrees q) c (c.step d) (𝒵 q) (Rel q) (Y' q)) (eqT : T = c.T) (small : c.T ≤ 1 / 2) (one : 1 ≤ c.K)
    {z : Fin l → Robustness.Whole.Level → Deg H} (kills : ∀ i q, (G.ray q).Kills c.T (𝒵 q) (z i q)) (levels : ∀ b ∈ 𝓑, 3 * c.T ≤ b / k + s ∧ b / k + s ≤ c.K)
    (rows : ∀ t ∈ (𝓣 : Finset ℚ), 2 * c.T ≤ t ∧ t ≤ c.K) (off : (Robustness.Bridge.placed Middle.taken)ᶜ ⊆ .range J)
    (alike : ∀ q, Alike (G.p q) (G.ray q).Q (G.ray q).Z (fun e => nearIn (.range (emb half.B.L (Far.Halves.moved X₀ X half.change).F)) (e • (G.ray q).Z.1)) (J.trans third)
      ((fun t : ℚ => t - x) '' 𝓣) (.Icc (2 * c.T - y) (c.K - y)) ε (M q) (Rel q)) (stretch : ℚ := 1) : letI := B.consts; Setting (R.scene B F U Z N N0 𝓑 mem) H c T l 𝓣 ε :=
  letI := B.consts
  { Y, Y', 𝒵, M, S, eqT, one, z, kills, rows, off, x, y, alike, stretch
    g := G.degrees
    r := G.ray
    R := Rel
    half := small
    level b := b.1 / k + s
    mem b := levels _ b.2
    𝓐 := _
    copy _ := Set.forall_mem_range.2 fun a => ⟨_, Transport.hom_move (emb half.B.L (Far.Halves.moved X₀ X half.change).F) _ a⟩
    sites := J
    coeff := coefficients R B G.pos F U Z N0 mem G.large s
    polarisation_eq_neg_row _ := rfl
    hosts := hosts_freeLatticeLimit B
    deg := G.deg
    j₀ := G.j₀
    eqQ _ := rfl
    dom i := by
      obtain ⟨⟨t, z, am : Cvx (G.w i - t • Tests.Space.polar H)⟩, m, l⟩ := And.intro (G.ample i).1 (Tests.Space.eventually_convex (-⟨_, (G.deg i.2).1⟩ : Deg H)).exists
      have p : 0 ≤ m / t := by positivity
      exact ⟨_, p, fun n => show Cvx ((m / t) • (G.degrees (i, n)).u - ⟨_, (G.deg i.2).1⟩) from
        ((((G.cQ.add (G.cZ (i, n))).add am).smul p).add (.of l)).congr (by match_scalars <;> field_simp <;> ring)⟩
    volumes b m _ y := ((volumes_scene R B G.pos G.base G.deep G.deg (fun i => (G.ample i).imp_left cvx) G.small m.1 y.1).rescale G.vol_near).imp fun _ => .imp_left fun l => by
      grw [l, mul_pow, pow_le_pow_left₀ m.1.le m.2, pow_le_pow_right₀ one (Nat.le.intro ((add_comm ..).trans G.base.dim))] }

end Geometry

end FormsAsCovers.Summit.Robustness.Covers
