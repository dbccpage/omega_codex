import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.LineBundleCut
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.IdealCut.WallProducts
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.MeanSlope
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.FiltrationProducts
import Gln.GaussianModel.RankTwo.Descent.Classes.Order

namespace SteinbergRankThree.Descent.Walls.Cut
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Roofs RankTwoForms RankTwoForms.Surf RankTwoForms.Descent Filter Topology Real

section
variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {u : ℕ → ℕ} {C : ℕ → Sys (Fun k)} {G X : Sys (Fun k)} {b v : ℝ}

theorem slow_dot (g : S.Fixed G) (x : S.Fixed X) : ∀ᶠ u in S.V.family.slow, letI 𝓖 := S.V.family.scale u
    𝓖.dot (𝓖.cls (bundle u fun _ => G)) (𝓖.cls (bundle u fun _ => X)) = dot (S.cls G) (S.cls X) := by
  filter_upwards [lifts g, lifts x, dot_lift (S.V.family.cls fun _ => G) (S.V.family.cls fun _ => X)] with u g x h
  rw [g.cls, x.cls, h, Varieties.dot_apply, ← dot_cls]

theorem slow_degree (x : S.Fixed X) : ∀ᶠ u in S.V.family.slow, letI 𝓖 := S.V.family.scale u
    𝓖.dot 𝓖.rulings (𝓖.cls (bundle u fun _ => X)) = dot (1, 0) (S.cls X) := (lifts x).mono fun u h => by
  simp [Varieties.dot_rulings_cls h.even.rational, h.even.deg_eq, x.cls_fst, add_comm]

theorem sq_le_of_terms (p : ∀ n, 0 < u n) (c : ∀ᶠ n in hyperfilter ℕ, S.Fixed (C n) ∧ dot (1, 0) (S.cls (C n)) ≤ b * u n) : letI 𝓖 := S.V.family.scale u
    𝓖.Rational C ∧ ∀ v, (∀ᶠ n in hyperfilter ℕ, dot (S.cls (C n)) (S.cls (C n)) ≤ v * u n ^ 2) → 𝓖.dot (𝓖.cls C) (𝓖.cls C) ≤ v := by
  have unit n : (S.V.family.scale u).unit n = u n := (S.V.family.unit_scale p n).trans (one_mul _)
  obtain ⟨r, -, h⟩ := Varieties.Over.rational_of_terms (𝓕 := S.V.family.scale u) (X := C) (a := fun _ => b) (c.mono fun _ h => h.1.isOver)
    (c.mono fun _ h => h.1) fun i d lt => c.mono fun n ⟨x, h⟩ => (x.cls_fst i).ge.trans (by
      grw [unit, ← lt.le, ← h]; fin_cases i <;> simp [(nef_cls (S := S) (C n)).fst_nonneg])
  refine ⟨r, fun v l => ?_⟩
  have := h (v / 2) (l.mono fun n l => by
    change S.V.family.vol (S.V.family.cls _) ≤ _
    rw [Varieties.vol_eq_dot, Varieties.dot_apply, ← dot_cls, unit]; linarith)
  rw [Varieties.vol_eq_dot] at this
  linarith

theorem dot_le_of_terms (g : S.Fixed G) : ∀ᶠ u in S.V.family.slow, letI 𝓖 := S.V.family.scale u
    ∀ (C : ℕ → _) (b v : ℝ), (∀ᶠ n in hyperfilter ℕ, S.Fixed (C n) ∧ dot (1, 0) (S.cls (C n)) ≤ b * u n) →
      (∀ᶠ n in hyperfilter ℕ, dot (S.cls G) (S.cls (C n)) ≤ v * u n) → 𝓖.dot (𝓖.cls (bundle u fun _ => G)) (𝓖.cls C) ≤ v := by
  filter_upwards [slow_pos, lifts g, slow_dot g g] with u p r same C b v c h
  refine le_of_forall_nat_mul (s := b ^ 2 / 4) fun m => ?_
  have eq n (x : S.Fixed (C n)) : S.cls (((bundle u fun _ => G) ^ m * C) n) = (m : ℝ) • (u n : ℝ) • S.cls G + S.cls (C n) :=
    (cls_mul ((g.pow _).pow m) x).trans (by rw [cls_pow (g.pow _), cls_pow g])
  have key := (sq_le_of_terms (S := S) (C := (bundle u fun _ => G) ^ m * C) (b := m * dot (1, 0) (S.cls G) + b) p (c.mono fun n ⟨x, h⟩ =>
    ⟨((g.pow _).pow m).mul x, by simp only [eq n x, dot_add_right, dot_smul_right]; linarith⟩)).2 (m ^ 2 * dot (S.cls G) (S.cls G) + 2 * m * v + b ^ 2 / 2) (by
      filter_upwards [c, h] with n ⟨x, d⟩ h
      have z := (nef_cls (S := S) (C n)).fst_nonneg
      simp only [eq n x, dot_add_right, dot_smul_right, dot_add_left, dot_smul_left, dot_comm (S.cls (C n)) (S.cls G), dot_self (S.cls (C n))]
      simp only [dot_rulings_left, Pi.one_apply, one_mul] at d
      linarith [pow_le_pow_left₀ (add_nonneg (z 1) (z 0)) d 2, sq_nonneg ((S.cls (C n)).1 0 - (S.cls (C n)).1 1), sq_nonneg ‖(S.cls (C n)).2‖,
        mul_le_mul_of_nonneg_left h (mul_nonneg m.cast_nonneg (u n).cast_nonneg)])
  have nef := Varieties.Nef.cls (𝓕 := S.V.family.scale u) C
  rw [Varieties.cls_mul (r.even.rational.pow m) (sq_le_of_terms p c).1, Varieties.cls_pow r.even.rational] at key
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, same, Varieties.dot_comm ((S.V.family.scale u).cls C)
    ((S.V.family.scale u).cls (bundle u fun _ => G))] at key
  linarith [nef.dot_nonneg nef]

end

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {X Z L G : Sys (Fun F.k)} {μ μ' ν ω ε t s σ τ c : ℝ}

theorem meanWall_mono (h : MeanWall e μ X) (le : μ ≤ ν) : MeanWall e ν X :=
  let ⟨N, A, l, n, f, t, p, eq⟩ := h; ⟨N, A, l, n, f, t.trans (by gcongr), p, eq⟩

theorem eventually_meanWall {u j V C Y} (p : ∀ n, 0 < u n) (cut : (F.S.V.family.scale u).IsCut V j σ C Y) (time : (F.S.V.family.scale u).Timed V j τ)
    (s0 : 0 < s) (big : s * exp (-τ) ≤ σ) (t0 : 0 < t) (w : ∀ᶠ n in hyperfilter ℕ, Wall e (μ * u n) (Y n))
    (b : ∀ᶠ n in hyperfilter ℕ, Blade e (V n) (t / u n) (exp (-(1 + t * ν) * (V n).rank)) (exp (c * (V n).rank))) (lt : μ - τ * ν + log (2 / s) / t < μ') :
    ∀ᶠ n in hyperfilter ℕ, F.S.Fixed (C n) ∧ ∃ X, F.S.cls X = F.S.cls (C n) ∧ MeanWall e (μ' * u n) X := by
  have σ0 : 0 < σ := lt_of_lt_of_le (by positivity) big
  have lim (c : ℝ) : Tendsto (fun n => exp (c * (V n).rank) ^ j n) (hyperfilter ℕ) (𝓝 (exp (c * τ))) :=
    (time.time.const_mul c).rexp.congr fun n => by rw [← exp_nat_mul, mul_left_comm]
  have lim := ((lim (-(1 + t * ν))).add ((lim c).const_mul (exp (-(1 + t * ν) * τ) ^ 2 / exp (c * τ))).sqrt).div cut.share σ0.ne'
  rw [div_mul_cancel₀ _ (exp_ne_zero _), sqrt_sq (exp_nonneg _), ← two_mul] at lim
  have lt : log (2 * exp (-(1 + t * ν) * τ) / σ) < (μ' - μ) * t := by
    grw [← big, mul_div_mul_comm, log_mul (by positivity) (by positivity), ← exp_sub, log_exp]
    linarith [(div_lt_iff₀ t0).1 (lt_sub_iff_add_lt'.2 lt)]
  filter_upwards [w, b, cut.cut (exp (-(1 + t * ν) * τ) ^ 2 / exp (c * τ)) (by positivity), cut.over_left σ0,
    (lim.log (by positivity)).eventually_le_const lt] with n w b cut o le
  have z := div_pos t0 (Nat.cast_pos.2 (p n))
  obtain ⟨x, X, eq, h⟩ := b.meanWall z w cut o.pos
  refine ⟨x, X, eq, meanWall_mono h ?_⟩
  rw [Pi.div_apply, div_div_eq_mul_div] at le
  grw [le]
  have := p n
  field_simp; linarith

theorem exists_cut_fixed (wall : Wall e μ X) (z : F.S.Fixed Z) (l : F.S.Fixed L) (g : F.S.Fixed G) (p : 0 < ω)
    (le : F.S.cls L + F.S.cls Z + ω • (1, 0) ≼ F.S.cls X) (v0 : 0 < dot (F.S.cls L) (F.S.cls L)) (t0 : 0 < t) (e0 : 0 < ε)
    (blade : ∀ᶠ k in iteratedSlowFilter (hyperfilter ℕ : Filter ℕ), ∀ δ > (0 : ℝ), ∃ T a C, (K.S.V.family.scale k).Even T a ∧ (∀ i, a i ∈ Set.Ioc 0 δ) ∧
      ∀ᶠ n in hyperfilter ℕ, letI V := e.change.toChange.sys (T n) * Z ^ k n; Blade e V (t / k n) (exp (-(1 + t * ν) * V.rank)) (exp (C * V.rank))) :
    ∃ k > (0 : ℝ), ∃ Y, MeanWall e (k * (μ - ν + ε)) Y ∧ k * (dot (F.S.cls G) (F.S.cls L) - ε) ≤ dot (F.S.cls G) (F.S.cls Y) ∧
      k ^ 2 * (dot (F.S.cls L) (F.S.cls L) - ε) ≤ dot (F.S.cls Y) (F.S.cls Y) := by
  have x := fixed_of_wall wall
  have : ∀ᶠ θ in 𝓝 0, θ < 1 ∧ θ ^ 2 / 2 * dot (F.S.cls L) (F.S.cls L) < ε ∧ 2 * θ * (dot (1, 0) (F.S.cls L) + 1) * dot (1, 0) (F.S.cls G) < ε := by
    simp only [eventually_and]
    refine ⟨?_, ?_, ?_⟩ <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [e0])
  obtain ⟨θ, θ0, θ1, θ2, θ3⟩ := this.exists_gt
  obtain ⟨W, w⟩ := F.S.V.family.exists_box (a := fun _ => ω) fun _ => p.le
  have r := w.even.rational
  have prec : F.S.V.family.Precedes (W * (fun _ => Z) * fun _ => L) fun _ => X := precedes_of_le (ε := ω) (l.mul z) x
    (le.congr (by rw [cls_mul l z]; ext <;> simp)) ((r.mul z).mul l) x (by
      rw [Varieties.cls_mul (r.mul z) l, Varieties.cls_mul r z, cls_box w, show (F.S.V.family.cls fun _ => L * Z) = _ from Varieties.cls_mul l z]; module)
  obtain ⟨τ, roof, τ0, long⟩ := ((settled_padded_cut prec w p z x l).and
    (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and (eventually_gt_atTop (2 * (log (2 / 64⁻¹) / t) / ε))))).exists
  have vol : F.S.V.family.vol (F.S.V.family.cls fun _ => L) = dot (F.S.cls L) (F.S.cls L) / 2 := by rw [Varieties.vol_eq_dot, Varieties.dot_apply, ← dot_cls]
  have c0 := mul_nonneg (sq_nonneg (τ : ℝ)) (Varieties.Growth.vol_nonneg (Varieties.Nef.cls (𝓕 := F.S.V.family) fun _ => X))
  refine eventually_const (f := iteratedSlowFilter (hyperfilter ℕ : Filter ℕ)).1 ?_
  filter_upwards [roof (θ ^ 2 * (τ ^ 2 * (dot (F.S.cls L) (F.S.cls L) / 2)) * (1 / 2 * exp (-τ)) / 32) (by positivity), blade,
    iteratedSlowFilter_of_slow (slow_pos.and <| (lifts x).and <| (lifts z).and <| (lifts l).and <| (hull_bundle (Varieties.Rational.pow x τ) (Varieties.cls_pow x τ)).and <|
      hull_bundle (Varieties.Rational.pow l τ) (Varieties.cls_pow l τ)),
    iteratedSlowFilter_of_slow ((slow_dot l l).and <| (slow_dot g l).and <| (slow_degree l).and <| (slow_degree g).and (dot_le_of_terms g))]
    with u roof blade ⟨pos, x', z', l', many, full⟩ ⟨ll, gl, dl, dg, falls⟩
  obtain ⟨δ, d0, roof⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 roof
  obtain ⟨T, a, c, even, small, blade⟩ := blade (min δ (ε / 12)) (by positivity)
  let f := e.change.toChange.family.scale u
  have o := f.even even
  obtain ⟨j, time⟩ := Varieties.exists_timed (o.mul z'.even).over ((o.mul z'.even).thin fun h =>
    (add_pos_of_pos_of_nonneg (small 0).1 (z'.even.nonneg 0)).ne' (congrFun h 0)) τ0.le
  obtain ⟨R, b, s, D, r, i, few, cut, big, i'⟩ := roof (x := a) (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg d0.le).2 fun i =>
    (norm_of_nonneg (small i).1.le).trans_le ((small i).2.trans (min_le_left ..)))) _ j o time
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) big
  rw [Varieties.cls_pow x, Varieties.vol_smul, Fintype.card_fin] at few
  rw [map_pow] at i i' many full
  rw [vol] at full
  have line := Varieties.cls_pow l'.even.rational τ
  have y := x'.even.rational.pow τ
  obtain ⟨P, cut, thin⟩ := ((eventually_hasCutAbove (d := τ * (dot (1, 0) (F.S.cls L) + 1)) (v := τ ^ 2 * (dot (F.S.cls L) (F.S.cls L) / 2)) f cut time s0 r i i'
    ((o.rational.pow τ).mul y) (l'.even.rational.pow τ) (fun Λ l => (few Λ l).trans_le (by grw [← big])) c0
    (((many _ c0).trans (min_self _)).ge.trans (hull_le_mul (o.over.pow τ) y.over c0)) (by rw [line, Varieties.vol_smul, Varieties.vol_eq_dot, ll]; rfl)
    (by positivity) ((full _ (by positivity)).trans (min_self _)).ge (by rw [line, map_smul, dl, smul_eq_mul]; linarith only [τ0]) θ0 θ1.le).and
      (Varieties.eventually_width_le_of_mem _ (show 0 < τ * (ε / 12) by positivity))).exists
  obtain ⟨Y, into, back, walls⟩ := exists_walls (α := τ * ε / 6) (ν := τ * ε / 2) e (P.isPad.box.even.mul (even.pow τ)) (fun i => by
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]; grw [thin i (by simp), (small i).2, min_le_right]; linarith only) (by positivity) (by linarith only [mul_pos τ0 e0])
  have eq : e.change.toChange.family.sys (P.sys * T ^ τ) = f.sys P.sys * f.sys T ^ τ := funext fun n => by
    change e.change.toChange.sys (P.sys n * T n ^ τ) = e.change.toChange.sys _ * e.change.toChange.sys _ ^ τ
    simp only [e.change.toChange_sys, funSys_eq, map_mul, map_pow]
  rw [eq] at into back
  obtain ⟨Q, σ, C, q, cut, share, large, above⟩ := cut (Y * (bundle u fun _ => X) ^ τ) (mul_assoc (f.sys P.sys) _ _ ▸ into.mul_right y.over)
    (mul_assoc (f.sys P.sys) _ _ ▸ back.mul_right y.over) (.mul (walls.mono fun _ w => (fixed_of_wall w).isOver) y.over)
  have mean := eventually_meanWall (μ := τ * (ε / 2 + μ)) (μ' := τ * (μ - ν + ε)) (s := 64⁻¹) pos cut time (by norm_num) (by linarith only [share, big]) t0 (by
    filter_upwards [walls, q] with n w q
    convert! wall_mul (wall_mul w (wall_pow (wall_pow wall (u n)) τ)) (wall_const q.1 q.2) using 1
    rw [Varieties.unit_scale _ pos, Variety.family_unit]; ring) blade (by linarith only [(div_lt_iff₀ e0).1 long])
  have bound : ∀ᶠ n in hyperfilter ℕ, F.S.Fixed (C n) ∧ dot (1, 0) (F.S.cls (C n)) ≤ τ * (μ - ν + ε) * u n :=
    mean.mono fun n ⟨x, _, eq, h⟩ => ⟨x, eq ▸ h.degree_le.2⟩
  replace above := Varieties.numLe_add_rulings.1 above _ (.cls (bundle u fun _ => G))
  rw [line, map_smul, gl, dg, smul_eq_mul] at above
  rw [Varieties.vol_eq_dot] at large
  obtain ⟨n, ⟨-, Y, eq, h⟩, h₁, h₂⟩ := (mean.and <| (Ultrafilter.eventually_not.2 <| mt (falls C _ (τ * (dot (F.S.cls G) (F.S.cls L) - ε)) bound) <| not_le.2 <| by
    linarith only [above, mul_lt_mul_of_pos_left θ3 τ0]).and <| Ultrafilter.eventually_not.2 <|
      mt ((sq_le_of_terms pos bound).2 (τ ^ 2 * (dot (F.S.cls L) (F.S.cls L) - ε))) <| not_le.2 <| by
        linarith only [large, mul_lt_mul_of_pos_left θ2 (pow_pos τ0 2)]).exists
  rw [← eq, not_le] at h₁ h₂
  exact ⟨τ * u n, mul_pos τ0 (mod_cast pos n), Y, mul_right_comm (τ : ℝ) _ _ ▸ h, by linarith only [h₁], by linarith only [h₂]⟩

end SteinbergRankThree.Descent.Walls.Cut
