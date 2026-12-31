import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.FrameVolumes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.ApproximateGraphAlongPencil
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.FormulaPreservation

noncomputable section

namespace FormsAsCovers.Summit.Products.Bridges

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage
open Summit.Model (dim)
open Summit.Model.Over (Kernels)
open Roofs (Cv)

variable {P ι κ : Type} [Divisors P] {d n₀ : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {g : Point} {s : ℚ≥0} {η : ℝ}

def sheaf (E : Stage F) (n : ι) : (E.Y n).Sheaf H := ⟨E.M n, E.isTame.plain n, E.isTame.regular n, (E.isTame.regular n).thick (fun _ => Rk_finite ⊤ ⊥) (E.isTame.thick n)⟩

structure Site.IsGood {Y : X.Over} (E : Y.Sheaf H) {a : κ → Deg H} (S : Site n₀ E.M a) (R : ℕ) (B : ℝ) : Prop where
  like : S.E.IsLike E
  free : ∃ ρ ≤ B, S.F.IsFree ρ
  comm {t} (g : E.M ⟶ E.M.twist t) (c b) : (S.Λ c).app b ≫ (S.C.hom g).app b = (S.C.hom g).app b ≫ (S.Λ c).app (b + t)
  separate : ∃ (z : ℕ → ℤ) (n : ℤ), n ≠ 0 ∧ ∀ c b, ∑ i ∈ .range (R + 1), z i • ((S.Λ c).app b).hom ^ i = ↑(if c = false then n else 0)

structure Site.Obeys {E : Stage F} {n : ι} {V : Finset (Node F s)} {a : V → Deg H} (S : Site F.n₀ (E.M n) a) (R : ℕ) (w : ℚ≥0) (T : Finset Point)
    (Δ : Finset (EndomorphismTwistData E s)) (δ : ℝ) : Prop where
  graph (i : V) : ∀ t ∈ T, ∀ r, i.1.a n + F.deg t n = r → S.IsGraph R ((w : ℚ) • F.fast.vertex n 1) (F.deg (Dir.fast.by ((R + 1 : ℕ) * (2 * w))) n) i r δ
  leak : ∀ r ∈ Δ, ∀ p q, xs (((S.copy.hom (r.u n)).map (S.roof ⟨r.src, p⟩)).1 (r.tgt.a n)) ((S.roof ⟨r.tgt, q⟩).1 _) ≤ δ

theorem eventually_convex_smul_add_deg_sub {a} (h : F.Near g a) (c : ℝ) (p q : Point) (l : ∀ i, q i < c * g i + p i) : ∀ᶠ n in F.𝒰, Cv (c • a n + F.deg p n - F.deg q n) := by
  obtain ⟨θ, z, l⟩ := (eventually_all.2 fun i => eventually_mul_lt |c| (sub_pos.2 (l i))).exists_gt
  refine (h θ (mod_cast z)).mono fun n k => (((Cv.smul k.1 ((|c| + c) / 2) (by linarith [neg_abs_le c])).add (Cv.smul k.2 ((|c| - c) / 2) (by linarith [le_abs_self c]))).add
    (convex_sum_smul_dir F _ (fun i => sub_nonneg.2 (l i).le) n)).is ?_
  simp [Frame.deg, show (Finset.univ : Finset Dir) = {Dir.one, Dir.two, Dir.fast, Dir.slow, Dir.round, Dir.rest} from rfl]; module

set_option maxHeartbeats 2000000 in
theorem exists_sites (roofs : HasRoofs X F.n₀) (full : F.IsFull) (E : Stage F) (s0 : 0 < s) (V : Finset (Node F s)) {T : Finset Point} {Δ : Finset (EndomorphismTwistData E s)}
    (flat : ∀ t ∈ T, ∀ i, i ≠ .one → i ≠ .two → t i = 0) (mem : ∀ r ∈ Δ, r.src ∈ V ∧ r.tgt ∈ V ∧ r.t ∈ T) (pos : 0 < η) :
    ∃ R, ∀ᶠ w in 𝓝 0, 0 < w → ∃ (β : ℕ → Point) (e : Point) (C : ℝ), (e.Pos ∧ e .slow = s ∧ e .fast = w ∧ ∀ x ∈ V, e ≤ x.g) ∧ (∀ i, Tendsto (fun k => (β k i : ℝ)) atTop (𝓝 (e i))) ∧
      ∀ k, ∀ᶠ n in F.𝒰, ∃ S : Site F.n₀ (E.M n) fun i : V => i.1.a n - F.deg (β k) n,
        S.IsGood (sheaf E n) R (C * E.unit n / X.vol (F.deg 1 n)) ∧ S.Obeys R w T Δ (η * E.unit n) := by
  obtain ⟨δ, δ0, rfl⟩ : ∃ δ > 0, (d + 4) * δ = η := ⟨η / (d + 4), by positivity, by field_simp⟩
  obtain ⟨μ, μ0, low⟩ := (V.eventually_all.2 fun x _ => eventually_all.2 fun i => eventually_mul_lt 2 (NNRat.cast_pos.2 (x.pos i))).exists_gt
  obtain ⟨L, L0, sL, μL, high, long⟩ : ∃ L : ℚ≥0, 0 < L ∧ (s : ℝ) ≤ L ∧ (μ : ℝ) ≤ L ∧ (∀ x ∈ V, ∀ i, (x.g i : ℝ) ≤ L) ∧ ∀ t ∈ T, ∀ i, (μ + t i : ℝ) ≤ L := by
    have big (x : ℝ) : ∀ᶠ L : ℕ in atTop, x ≤ (L : ℚ≥0) := by simpa only [NNRat.cast_natCast] using tendsto_natCast_atTop_atTop.eventually_ge_atTop x
    obtain ⟨L, p, h⟩ := ((eventually_gt_atTop 0).and <| (big s).and <| (big μ).and <| (V.eventually_all.2 fun x _ => eventually_all.2 fun i => big (x.g i)).and <|
      T.eventually_all.2 fun t _ => eventually_all.2 fun i => big (μ + t i)).exists
    exact ⟨L, mod_cast p, h⟩
  have μ1 : (0 : ℝ) < μ := mod_cast μ0
  have big (x) {y : ℝ} (p : 0 < y) : ∀ᶠ N : ℕ in atTop, x < N * y := (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_gt_atTop x
  obtain ⟨j, j0, sizes⟩ := ((eventually_gt_atTop 0).and (V.eventually_all.2 fun x _ => T.eventually_all.2 fun t _ => big (Sub.size (⊤ : E.Sub) (x.g + t)) δ0)).exists
  obtain ⟨e, poly, cardV, cardΔ, je, Le⟩ := ((eventually_ge_atTop ((F.r₁ + 1) * ((F.r₂ + 1) * 4))).and <| (eventually_ge_atTop (Fintype.card V)).and <|
    (eventually_ge_atTop (Fintype.card Δ)).and <| (eventually_gt_atTop j).and (big L μ1)).exists
  have j1 : (1 : ℝ) ≤ j := mod_cast j0
  replace je : (j : ℝ) < e := mod_cast je
  obtain ⟨A, A0, slim⟩ := exists_eventually_isSlim E (K := 3 * L) (by positivity)
  obtain ⟨ε, ε0, roofs⟩ := roofs e _ (div_pos δ0 A0)
  obtain ⟨θ, θ0, slim, θL, θj⟩ := (((continuous_cast.tendsto' 0 0 (by simp)).eventually (slim ε ε0)).and
    ((eventually_mul_lt (3 * L) μ1).and (eventually_mul_lt (3 * j) one_pos))).exists_gt
  have θ1 : (0 : ℝ) < θ := mod_cast θ0
  have θ2 : (θ : ℝ) ≤ 1 := by nlinarith
  obtain ⟨R, B, RB, roofs⟩ := roofs θ ⟨θ1, θ2⟩
  refine ⟨R, ((eventually_mul_lt 1 μ1).and (eventually_mul_lt B (show (0 : ℝ) < θ * (3 * L) by positivity))).mono fun w ⟨wμ, wB⟩ w0 => ?_⟩
  obtain ⟨C, C0, share⟩ := exists_share full L0 w0 (half_pos s0)
  obtain ⟨N, N0, free⟩ := ((eventually_gt_atTop 0).and (big ((R + 1) * ((5 * L) ^ d * (C * B * A))) δ0)).exists
  obtain ⟨ρ, ρ0, ρμ, ρN⟩ := ((eventually_mul_lt (d + 1) μ1).and (eventually_mul_lt 1 (show (0 : ℝ) < (N : ℝ)⁻¹ * L by positivity))).exists_gt
  have dρ := mul_nonneg (d.cast_nonneg (α := ℝ)) (cast_nonneg ρ)
  have (k : ℕ) : ∃ α : ℚ≥0, 0 < α ∧ (α + (k + 1) * (j * α) : ℝ) = s := ⟨s / (1 + (k + 1) * j), by positivity, by push_cast; field_simp⟩
  choose α α0 total using this
  refine ⟨fun k => point μ μ w ((k + 1) * (j * α k)) ρ, point μ μ w s ρ, C * B * A, ⟨fun i => by cases i <;> assumption, rfl, rfl, fun x m i => NNRat.cast_le (K := ℝ).1 ?_⟩,
    fun i => ?_, fun k => ?_⟩
  · have := low x m i
    cases i <;> simp only [point, x.slow] <;> linarith
  · cases i <;> try exact tendsto_const_nhds
    have : Tendsto (fun k => (α k : ℝ)) atTop (𝓝 0) := squeeze_zero (fun _ => cast_nonneg _) (fun k => by
      rw [mul_one_div, le_div_iff₀' k.cast_add_one_pos, ← total k]; grw [← j1]; simp) (mul_zero (s : ℝ) ▸ tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (s : ℝ))
    exact (sub_zero (s : ℝ) ▸ this.const_sub (s : ℝ)).congr fun k => by simp [← total k]
  specialize α0 k; specialize total k; beta_reduce; generalize α k = α at α0 total
  have α1 : (0 : ℝ) < α := mod_cast α0
  have σ0 : 0 < j * α := by positivity
  have jα : (α : ℝ) ≤ j * α := by nlinarith
  have kσ : (0 : ℝ) ≤ k * (j * α) := by positivity
  let β := point μ μ w ((k + 1) * (j * α)) ρ
  let Q := point L L w (j * α) 0
  let h := point (3 * L) (3 * L) (3 * L) (3 * (j * α)) (3 * L)
  let b := point μ μ w (j * α) 0
  let v := point 0 0 0 0 ρ
  have h0 : h.Pos := fun i => by cases i <;> simp only [h, point] <;> positivity
  have one (x : V) := eventually_convex_smul_add_deg_sub x.1.near e 0 ((e : ℚ≥0) • β + Q) fun i => by
    have := mul_lt_mul_of_pos_left (low _ x.2 i) (by linarith : (0 : ℝ) < e)
    cases i <;> simp [β, Q, x.1.slow, ← total] <;> nlinarith
  have two (x : V) := eventually_convex_smul_add_deg_sub x.1.near 1 0 (β + θ • h) fun i => by
    have := low _ x.2 i
    cases i <;> simp [β, h, x.1.slow, ← total, -NNRat.cast_lt] <;> nlinarith
  have three (x : V) := eventually_convex_smul_add_deg_sub x.1.near (-1) (β + h) Q fun i => by
    have := high _ x.2 i
    cases i <;> simp [β, h, Q, x.1.slow, ← total] <;> linarith [cast_nonneg ρ]
  have four (x : V) := eventually_convex_smul_add_deg_sub x.1.near 1 0 (β + (d : ℚ≥0) • v) fun i => by
    have := low _ x.2 i
    cases i <;> simp [β, v, x.1.slow, ← total, -NNRat.cast_lt] <;> first | assumption | linarith
  have linear (x : V) (t : T) : ∀ᶠ n in F.𝒰, (k + 1) * (dim (E.M n) (x.1.a n + F.deg t n - F.deg (Dir.slow.by (k * (j * α))) n) / E.unit n) <
      dim (E.M n) (x.1.a n + F.deg t n) / E.unit n + δ := by
    obtain ⟨p, p0, slow, eq⟩ : ∃ p : Point, p.Pos ∧ p .slow = α + j * α ∧ p + Dir.slow.by (k * (j * α)) = x.1.g + t :=
      ⟨Function.update (x.1.g + t) .slow (α + j * α), fun i => by cases i <;> simp [x.1.pos _, α0], by simp, funext fun i => NNRat.cast_injective (α := ℝ) <| by
        cases i <;> simp [x.1.slow, flat _ t.2 .slow, ← total, -NNRat.cast_inj]; ring⟩
    refine ((tendsto_dim E p0 (Frame.Tiny.congr x.1.near fun n => ?_)).const_mul _).eventually_lt
      ((tendsto_dim E (x.1.pos.add t) (x.1.near.near_add (F.near_deg t))).add_const δ) ?_
    · have := congrArg (F.deg · n) eq
      simp only [F.deg_add, Pi.sub_apply] at this ⊢; linear_combination (norm := module) -this
    · have l := (Family.Def.top (𝒟 := E.plain) p0).size_slow (k * (j * α))
      rw [eq, slow, ← Order.Ideal.principal_top, Sub.size_principal, Sub.size_principal] at l
      have z : 0 ≤ Sub.size (⊤ : E.Sub) p := (Sub.size_bot p).ge.trans (Sub.size_mono p bot_le)
      have l : (1 + j) * Sub.size (⊤ : E.Sub) (x.1.g + t) = (1 + j + k * j) * Sub.size (⊤ : E.Sub) p := mul_left_cancel₀ α1.ne' (by push_cast at l; linarith)
      exact lt_of_mul_lt_mul_left (a := (j : ℝ)) (by linarith [sizes _ x.2 _ t.2]) j.cast_nonneg
  filter_upwards [eventually_degrees full L0 w0 σ0 poly h0 fun i => NNRat.cast_le (K := ℝ).1 (by cases i <;> simp only [h, point] <;> push_cast <;> linarith),
    slim h k h0 fun i => by cases i <;> simp [h]; linarith, share, eventually_all.2 one, eventually_all.2 two, eventually_all.2 three, eventually_all.2 four,
    eventually_all.2 fun x => eventually_all.2 (linear x)] with n deg slim share one two three four linear
  have unit := E.pos n
  obtain ⟨Y', E', c, G, like, rank, comm, graph⟩ := roofs deg (F.convex_sub (fun i => by cases i <;> simp [h, wB.le] <;> positivity) n) (sheaf E n) _ (by positivity) slim
    (fun i : V => i.1.a n - F.deg β n) (fun r : Δ => ⟨⟨_, (mem _ r.2).1⟩, ⟨_, (mem _ r.2).2.1⟩, _, -F.deg r.1.t n, (r.1.u n).toHom, by rw [← r.1.eq n]; abel,
      by rw [sub_neg_eq_add, ← F.deg_add]; exact isPoly_deg F (by simp [r.1.flat]) (by simp [r.1.flat]) poly n,
      (convex_smul_deg_sub_deg F (K := e) (g := r.1.t) (e := Q) (fun i => by
        have := long _ (mem _ r.2).2.2 i
        cases i <;> simp [Q, r.1.flat] <;> first | positivity | nlinarith) n).is⟩) cardV cardΔ fun x =>
      ⟨(one x).is (by simp only [F.deg_add, deg_smul, F.deg_zero]; push_cast; module), (two x).is (by simp only [F.deg_add, deg_smul, F.deg_zero]; module),
        (three x).is (by simp only [F.deg_add]; module)⟩
  replace rank : G.r * X.vol (F.deg 1 n) ≤ C * B * A * E.unit n := by
    have z : 0 ≤ G.r := nonneg_of_mul_nonneg_left (ENNReal.toReal_nonneg.trans_eq (G.free.size (F.convex_deg 1 n))) (vol_pos F n)
    have : X.vol (F.deg (point L L w (s / 2) 0) n) ≤ X.vol (F.deg (Q + Dir.slow.by (k * Q .slow)) n) := Summit.Free.vol_mono X (F.convex_deg ..) (F.convex_deg ..) fun p => by
      simp [deg_eq, Q]; exact mul_le_mul_of_nonneg_right (by linarith) ((full.nonneg n).2.2 p)
    rw [← mul_div_assoc, le_div_iff₀ k.cast_add_one_pos] at rank
    grw [share, this, vol_slow]; nlinarith
  have window {t : Point} (f : ∀ i, i ≠ .one → i ≠ .two → t i = 0) (l : ∀ i, (μ + t i : ℝ) ≤ L) : F.deg (b + t) n ∈ window θ (F.deg Q n) :=
    ⟨Cv.is (F.convex_sub (s := θ) (t := 1) (g := Q) (e := b + t) (fun i => by
      cases i <;> simp [Q, b, f] <;> nlinarith [cast_nonneg (t .one), cast_nonneg (t .two), cast_nonneg w]) n),
      (convex_smul_deg_sub_deg F (K := 1) (g := b + t) (e := Q) (fun i => by cases i <;> simp [Q, b, f, l]) n).is⟩
  have path t : Path Y' k (F.deg (b + t) n) (F.deg (Dir.slow.by (j * α)) n) (F.deg v n) (F.deg β n + F.deg t n) :=
    ⟨(divides_pencil F Y' (i := .slow) rfl _ n).imp fun _ k => ⟨_, k⟩, cv_frame_deg .., (convex_smul_deg_sub_deg F (K := 1) (g := Dir.slow.by (j * α)) (e := b + t)
      (fun i => by cases i <;> simp [b] <;> positivity) n).is, cv_frame_deg .., by simp [deg_eq, b, v, β]; module⟩
  have small : (k + 1) * (δ / A * (A * E.unit n / (k + 1))) ≤ δ * E.unit n := le_of_eq (by field_simp)
  have tame {t} (m : t ∈ T) : (R + 1) * (dim G.F.M (F.deg β n + F.deg t n) - dim G.F.M (F.deg (b + t) n + k • F.deg (Dir.slow.by (j * α)) n)) ≤ δ * E.unit n := by
    have := (abs_le.1 (abs_growth G.F.regular ((isAmpleDegree_deg F (g := 1) (fun _ => one_pos) n).mono (x := L) (mod_cast L0) .zero (add_zero _)) N0
      ((cv_frame_deg F (b + t) n).add ((cv_frame_deg F (Dir.slow.by (j * α)) n).nsmul k)) ((convex_smul_deg_sub_deg F (K := L) (g := b + t + Dir.slow.by (k * (j * α))) (e := 1) (fun i => by
        have := long _ m i
        cases i <;> simp [b, flat t m, -NNRat.cast_le] <;> linarith) n).is (by simp only [F.deg_add, F.deg_by]; push_cast; module)) (cv_frame_deg F v n)
      (convex_smul_deg_sub_deg F (K := (N : ℝ)⁻¹ * L) (g := v) (e := 1) (fun i => by cases i <;> simp [v] <;> linarith [cast_nonneg ρ]) n).is)).2
    rw [(path t).eq, smul_smul, show dim G.F.M ((5 * L : ℝ) • F.deg 1 n) = _ from G.free.size ((cv_frame_deg F 1 n).smul _), Submodule.coe_smul,
      X.vol_smul (F.convex_deg ..) (by positivity), mul_left_comm] at this
    grw [this, rank, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  refine ⟨.of c G, ⟨like, ⟨_, (le_div_iff₀ (vol_pos F n)).2 rank, G.free⟩, comm, G.separate false⟩, ?_⟩
  rw [mul_assoc]
  refine ⟨fun x t m r eq => Site.isGraph c G (path t) (by positivity) small (tame m) ((graph _ (window (flat t m) (long t m))).1 x) (fun l le p => ?_)
    (fun p => by have := (le_max_left ..).trans_eq (deg.fibre p).symm; simp [F.deg_by] at this ⊢; linarith) ((four x).is (by simp only [F.deg_add, deg_smul, F.deg_zero]; push_cast; module)) (by rw [← eq]; abel) ?_,
    fun r m p q => Site.leak_excess_map_generatorImage_le c G (path r.t) (by positivity) small (tame (mem r m).2.2) _ ((graph _ (window r.flat (long _ (mem r m).2.2))).2 ⟨r, m⟩
      (by simpa [F.deg_add] using window (t := 0) (by simp) (by simpa using fun _ => μL))) (by dsimp only; linear_combination (norm := module) r.eq n) (by dsimp only; linear_combination (norm := module) r.eq n)⟩
  · have : (l : ℝ) ≤ R := mod_cast le
    simp only [map_nsmul, AddSubmonoidClass.coe_nsmul, Pi.smul_apply, deg.fibre]; simp only [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left (le_max_right 0 _) l.cast_nonneg).trans (by gcongr)
  · have c : Cv (F.deg (b + t) n + (x.1.a n - F.deg β n)) := (((four x).add ((cv_frame_deg F v n).smul d)).add (cv_frame_deg F (b + t) n)).is
      (by simp only [F.deg_add, deg_smul, F.deg_zero]; push_cast; module)
    have le := dim_le (E.isTame.regular n) c (b := x.1.a n + F.deg t n - F.deg (Dir.slow.by (k * (j * α))) n)
      (IsAmpleDegree.mono (h := F.rest n) (F.ample n) (x := ρ) (mod_cast ρ0) (Cv.smul (F.isConvex n) ρ) (by simp [deg_eq, b, β]; module))
    have l := linear x ⟨t, m⟩
    rw [show dim E'.M _ = dim (E.M n) _ from like.size c, show dim E'.M r = dim (E.M n) r from like.size
      (((c.add ((path t).step.nsmul k)).add (path t).last).is (by rw [← eq]; linear_combination (norm := module) (path t).eq)), ← eq]
    rw [← mul_div_assoc, div_add' _ _ _ unit.ne', div_lt_div_iff_of_pos_right unit] at l
    grw [le]; exact l.le

end FormsAsCovers.Summit.Products.Bridges
