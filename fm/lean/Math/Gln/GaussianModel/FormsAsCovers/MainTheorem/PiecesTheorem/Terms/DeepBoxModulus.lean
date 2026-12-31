import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.UniformModulus
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.QuotientKernelBounds

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)

local notation "Cv" => Grand.Limit.IsConvex

variable {P F ρ ι : Type} [Divisors P] [OpField F] [Fintype ρ] [DecidableEq ρ] {d p q : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} {ε t : ℝ}

section
variable [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {M : Y.Mod H} {L : Flat fun _ => M} {a b o : Deg H}

open Link in
variable (T L) in
theorem IsDeep.uniform_onto {N : Link A S.toTwin} (h : IsDeep S.toTwin N.Φ) (z : 0 < t) (lt : t < ε / 2) (R : ℕ) : ∃ r > (0 : ℝ), ∀ {a b k l} (U : T.Frame L N.order a k) (V : T.Frame L N.order b l)
    (m : ℕ) (n : ℚ) (c : B.Cell tripleUltrafilter) (f : T.Maps M a b), l ≤ R → 0 < n → n ≤ r * m → (∀ x, ‖c.ρ m x‖ = B.rank tripleUltrafilter m x) → Rk ⊤ (f.lim L (n, n)).range ≤ .ofReal (t / 2 * area (n, n)) →
      Mx.rk V.P ≤ Mx.rk (N.on c m (NearSectionPair.mat U V f)) + ε := by
  obtain ⟨δ, δ0, le⟩ := exists_pos_mul_lt (sub_pos.2 lt) R
  obtain ⟨r, h, (r0 : 0 < r)⟩ := ((h δ δ0).and self_mem_nhdsWithin).exists
  refine ⟨r, r0, fun {a b k l} U V m n c f few pos low box onto => ?_⟩
  replace le : l * δ < ε / 2 - t := le.trans_le' (by gcongr)
  have narrow (q : Matrix (Fin l) (Fin l) (Up F)) (all : ∀ a b, S.IsSample (n, n) (q a b)) (large : l - t ≤ Mx.rk q) : l - ε / 2 ≤ Mx.rk (N.on c m q) := by
    obtain rfl | _ := eq_zero_or_neZero l
    · exact le_trans (by push_cast at le ⊢; linarith) (Mx.rk_nonneg _)
    obtain ⟨V, y, sq, x, s⟩ := N.exists_folded (.of fun i j => ⟨_, N.mem_ring.2 (N.sample (all i j)).1⟩)
    obtain ⟨a, eq, deep⟩ := h m n pos (by linarith) y (s _ all)
    replace large : l - t ≤ l * ‖y.1‖ := large.trans ((rk_folded N.ring.subtype sq x).trans (by simp)).le
    refine le_trans ?_ ((rk_folded (N.hom c m) sq x).trans (congrArg (_ * ‖·‖) ((congrArg (c.loc m) eq).trans (N.splits.loc_mk a)))).ge
    rw [Fintype.card_fin, box]
    linarith only [le, large, mul_le_mul_of_nonneg_left deep l.cast_nonneg]
  have ar : 0 < area (n, n) := by rw [area_diag (mod_cast pos.le)]; positivity
  have step {α : Type} [Fintype α] {y : Matrix (Fin l) (Fin l) (Up F)} {z : Matrix (Fin l) α (Up F)} (a : N.Local y) (b : N.Local z) (f : S.Frac (n, n) t y z) :
      Mx.rk (N.on c m y) ≤ Mx.rk (N.on c m z) + ε / 2 := by
    obtain ⟨q, p, i, j, e, large⟩ := f
    have := Mx.rk_sylvester (N.on c m y) (N.on c m q)
    rw [← on_mul c m a fun _ _ => N.mem_ring.2 (N.sample (i ..)).1, e, on_mul c m b fun _ _ => N.mem_ring.2 (N.sample (j ..)).1, Fintype.card_fin] at this
    linarith [Mx.rk_mul_le_left (N.on c m z) (N.on c m p), narrow q i (by simpa using large)]
  have const (c) : emb (Up Y.C) (Up F) c ∈ N.ring := N.mem_ring.2 (N.isLocal (N.order.const _))
  obtain ⟨⟨_, e, -, small, -⟩, _, e', -, -, first⟩ := And.intro (U.narrow pos (half_pos z)) (V.narrow pos z)
  obtain ⟨w, -, u, C, int, -, -, eq⟩ := V.coords.exists_frame (k := l) (T.isRow L b) N.order e' (by simpa using Mx.rk_le_rows (mx V.G e'))
  have loc := (local_G V e').mul (y := w) fun i j => let ⟨_, _, e⟩ := C i j; e ▸ const _
  replace first := step (y := V.one) (fun _ _ => const _) (local_G V _) first
  have second := step loc (local_G V fun i => NearSectionPair.Letter.map (e i) f) <| V.coords.obeys.frac (T.isRow L b) (C · · |>.poly) e' <| by
    refine (NearSectionPair.Rk_map_le f e _).trans_lt ((ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top ENNReal.ofReal_ne_top onto) onto small).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, add_halves]
  rw [← NearSectionPair.mat_mul_matrix U, on_mul c m (local_mat U V f) (local_G U e)] at second
  rw [← eq, on_mul c m loc fun _ _ => N.mem_ring.2 (N.isLocal (int ..)), rk_const] at first
  linarith [Mx.rk_mul_le_left (N.on c m (mx V.G e' * w)) (N.on c m u), Mx.rk_mul_le_left (N.on c m (NearSectionPair.mat U V f)) (N.on c m (mx U.G e))]

omit [Serves Y.C F] in
theorem NearSectionPair.Spans.le_mul {a : ρ → Deg H} (h : T.Spans L a) {N} (k : T.IsKept L a N) {i j : ℕ} (p0 : 0 < p) (q0 : 0 < q) (i0 : 0 < i) (j0 : 0 < j) :
    (Rk ⊤ (N (whole (i * p, j * q)))).toReal ≤ i * (j * (Rk ⊤ (N (whole (p, q)))).toReal) := by
  have key {c : ℕ → ℝ} (h : ∀ a > 0, ∀ b > 0, c (a + b) ≤ c a + c b) {p i} (p0 : 0 < p) (i0 : 0 < i) : c (i * p) ≤ i * c p := by
    induction i, i0 using Nat.le_induction with
    | base => simp
    | succ i z ih => rw [add_one_mul]; push_cast; linarith [h _ (mul_pos z p0) _ p0]
  exact (key (c := fun m => (Rk ⊤ (N (whole (m, j * q)))).toReal)
    (fun _ x _ => h.1.le k ⟨zero_le_one, le_rfl⟩ (fun m => whole (m, j * q)) (by simp [whole_apply]) ⟨Nat.cast_one.ge, Nat.one_le_cast.2 (mul_pos j0 q0)⟩ x) p0 i0).trans <|
    mul_le_mul_of_nonneg_left (key (c := fun m => (Rk ⊤ (N (whole (p, m)))).toReal)
      (fun _ x _ => h.2.le k ⟨le_rfl, zero_le_one⟩ (fun m => whole (p, m)) (by simp [whole_apply]) ⟨Nat.one_le_cast.2 p0, Nat.cast_one.ge⟩ x) q0 j0) i.cast_nonneg

omit [Serves Y.C F] in
theorem NearSectionPair.Spans.coker_le (h : T.Spans L fun _ : Unit => b) (f : T.Maps M a b) {n : ℕ} (p0 : 0 < p) (q0 : 0 < q) (n0 : 0 < n) (ε0 : 0 ≤ ε)
    (l : Rk ⊤ (f.lim L (whole (n * p, n * q))).range ≤ .ofReal ε) {v} (e : whole (q * (n * p), p * (n * q)) = v) : Rk ⊤ (f.lim L v).range ≤ .ofReal (q * (p * ε)) := by
  have k := h.le_mul (N := fun v => (f.lim L v).range.comap (.proj (φ := fun _ : Unit => L.mod.obj (b + T.deg v)) ())) (by
    rintro v w z m _ ⟨y, ⟨x, e⟩, rfl⟩
    obtain ⟨x, rfl⟩ := L.lim_surjective x
    have k (c : Deg H) : z.1 ∈ Y.all.sec ↑(c + T.deg w - (c + T.deg v)) := by rwa [add_sub_add_left_eq_sub, ← map_sub]
    refine ⟨Free.act L _ _ (Y.steady z) (L.lim _ x), ?_⟩
    rw [LinearMap.proj_apply, on_scalar, show y () = _ from e.symm, steady_apply, Free.act_lim L (fun _ => k _) (steady_mem (k _)), Maps.lim_lim, Maps.lim_lim,
      Free.act_lim L (fun _ => k _) (steady_mem (k _))]
    exact congrArg _ (funext fun q => f.comm q (add_sub_cancel v w).le m (.of_fixed (Inner.central_fixed · z)) _)) (mul_pos n0 p0) (mul_pos n0 q0) q0 p0
  have same (v) := Rk.comap_eq (LinearMap.proj_surjective (R := Y.flat.Cᵐᵒᵖ) (φ := fun _ : Unit => L.mod.obj (b + T.deg v)) ()) ⊤ (f.lim L v).range
  simp only [Submodule.comap_top] at same
  rw [same, same, e] at k
  exact (ENNReal.le_ofReal_iff_toReal_le (Rk_finite _ _) (by positivity)).2 (by grw [k, ENNReal.toReal_le_of_le_ofReal ε0 l])

variable {N : Sites T A} {deg : ρ → Deg H} (σ : Scaled M N o deg)

theorem Scaled.tendsto_twist (h : T.Spans σ.L fun _ : Unit => a + o) (c : Cv a.1) (p0 : 0 < p) (q0 : 0 < q) :
    Tendsto (fun n : ℕ => σ.w / (p * q) * (dim M (a + o + n • T.deg (p, q)) / n ^ 2)) atTop (𝓝 (Mx.rk (σ.R a c).P)) := by
  have e (v) : T.total σ.L (fun _ : Unit => a + o) v - mass (⊥ : Submodule Y.flat.Cᵐᵒᵖ (T.Rows σ.L (fun _ : Unit => a + o) v)) = dim σ.Q (a + o + T.deg v) := by
    rw [mass, Rk.eq_zero le_rfl, ENNReal.toReal_zero, sub_zero, NearSectionPair.total, mass, Rk_power, Fintype.card_unit, Nat.cast_one, _root_.one_mul]
    exact tendsto_nhds_unique (σ.L.tendsto_dim (a + o + T.deg v)) tendsto_const_nhds
  refine (Tendsto.comp (f := fun i : ℕ => (i * p, i * q))
    (h.grows (N := fun _ => ⊥) (fun _ _ _ _ => (Submodule.map_bot _).le) (((σ.R a c).generates.tendsto_dim (σ.R a c).1.1).congr fun _ => by rw [e]))
    (tendsto_atTop_mono (fun i => Prod.mk_le_mk.2 ⟨by nlinarith, by nlinarith⟩) tendsto_atTop_diagonal)).congr fun i => ?_
  dsimp only [Function.comp]
  rw [e, σ.multiple.dim, show whole (i * p, i * q) = i • ((p, q) : ℝ × ℝ) by simp [whole_apply], map_nsmul]; push_cast; ring

theorem Scaled.tendsto_length (h : T.Spans σ.L fun _ : Unit => a + o) (c : Cv a.1) (p0 : 0 < p) (q0 : 0 < q) :
    Tendsto (fun i : ℕ => σ.w / (p * q) * (dim M (a + o + T.deg (p, q) + 2 ^ i • T.deg (p, q)) / (2 ^ i + 1) ^ 2)) atTop (𝓝 (Mx.rk (σ.R a c).P)) :=
  ((σ.tendsto_twist h c p0 q0).comp (tendsto_atTop_mono (g := (2 ^ · + 1)) (fun i : ℕ => i.lt_two_pow_self.le.step) tendsto_id)).congr fun i => by
    rw [Function.comp, succ_nsmul', ← add_assoc]; push_cast; rfl

theorem Scaled.length_twist (h : T.Spans σ.L fun _ : Unit => a + o) (h' : T.Spans σ.L fun _ : Unit => b + o) (c c') (p0 : 0 < p) (q0 : 0 < q) (k : ℕ) (e : b = a + k • T.deg (p, q)) :
    Mx.rk (σ.R b c').P = Mx.rk (σ.R a c).P := by
  have t := ((σ.tendsto_twist h c p0 q0).comp (tendsto_add_atTop_nat k)).mul (((tendsto_const_div_atTop_nhds_zero_nat (k : ℝ)).const_add 1).pow 2)
  rw [add_zero, one_pow, _root_.mul_one] at t
  refine tendsto_nhds_unique_of_eventuallyEq (σ.tendsto_twist h' c' p0 q0) t ((eventually_gt_atTop 0).mono fun n z => ?_)
  dsimp only [Function.comp]; rw [show a + o + (n + k) • T.deg (p, q) = b + o + n • T.deg (p, q) by rw [e]; module]; push_cast; field_simp

end

section
variable {M Q : Y.Mod H} {a b : Deg H} {s : Y.Ring}

theorem le_of_loss (h : IsPlain M) (l : loss M a b s ≤ ε) : dim M a ≤ reach M a b s + ε := by
  have := h.space; have k := mass_map (Over.mul M a b s).hom ⊤
  rw [Submodule.map_top, top_inf_eq] at k
  exact k.ge.trans (add_le_add le_rfl ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans l))

variable [∀ a, IsLat Y.C (M.obj a)] (Z : Products.GradedSubmodules M)

omit [∀ a, IsLat Y.C (M.obj a)] in
theorem Rk_quot (a) (U) : Rk (⊤ : Submodule Y.Cᵐᵒᵖ ((Products.GradedSubmodules.quot Z).obj a)) U = Rk ⊤ (U.comap (Z.1 a).mkQ) := (Rk.comap_eq (Z.1 a).mkQ_surjective ⊤ U).symm

theorem length_quot_ne_top (a) : RamanujanBound.elen ((Products.GradedSubmodules.quot Z).obj a) ≠ ⊤ := (Rk_quot Z a ⊥).trans_ne (Rk_finite _ _)

theorem dim_quot_le (a) : dim (Products.GradedSubmodules.quot Z) a ≤ dim M a := ENNReal.toReal_mono (Rk_finite _ _) ((Rk_quot Z a ⊥).trans_le (Rk.anti_right bot_le))

variable {Z} in
theorem coker_multiple {w} (m : IsMultiple (Y := Y) w (Products.GradedSubmodules.quot Z) Q) (h : IsPlain Q) (w0 : 0 ≤ w) (ε0 : 0 ≤ ε) (l : Rk ⊤ (Over.mul M a b s).hom.range ≤ .ofReal ε) :
    Rk ⊤ (Over.mul Q a b s).hom.range ≤ .ofReal (w * ε) := by
  have := h.space
  have e {Q : Y.Mod H} (fin : RamanujanBound.elen (Q.obj b) ≠ ⊤) : (Rk ⊤ (Over.mul Q a b s).hom.range).toReal = dim Q b - reach Q a b s := by
    have k := Rk.add_of_le (le_top (a := (Over.mul Q a b s).hom.range)) bot_le
    obtain ⟨i, j⟩ := ENNReal.add_ne_top.1 (k.trans_ne fin)
    exact eq_sub_of_add_eq ((ENNReal.toReal_add i j).symm.trans (congrArg _ k))
  rw [ENNReal.le_ofReal_iff_toReal_le (Rk_finite _ _) (by positivity), e (h.isOver b).finite, m.dim, m.reach, ← mul_sub, ← e (length_quot_ne_top Z b), Rk_quot]
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal ε0 ((Rk.anti_right (by rintro _ ⟨v, rfl⟩; exact ⟨(Z.1 a).mkQ v, rfl⟩)).trans l)) w0

end

variable [NeZero d] {𝔉 : Products.Lat.Frame ι X H} (W : Products.Lat.Stage 𝔉) {μ : ℝ} (pos : μ ∈ Set.Ioc 0 1) (K : ℝ)

variable (Y) in
structure AreLegs (G u v : Deg H) : Prop where
  pencil : Generic.IsPencil Y u ∧ Generic.IsPencil Y v
  flat : Generic.IsPencil Y.flat u ∧ Generic.IsPencil Y.flat v
  twice (i : ℕ) : Ends.IsPencil Y (2 ^ i • u) ∧ Ends.IsPencil Y (2 ^ i • v)
  big : X.IsBig G
  nonneg : 0 ≤ (u + v).1
  le : (u + v).1 ≤ K • G.1 ∧ Cv (K • G - (u + v)).1

omit [NeZero d] in
theorem isPencil_leg (Y : X.Over) {n₀} {φ : X.E n₀} {u : Deg H} (c : Cv u.1) (h : ∀ p, u.1 p = max 0 (X.val n₀ p φ)) : Generic.IsPencil Y u := ⟨c, Products.Lat.unit Y φ, (d + 1 : ℝ) ^ 2 • u, by
  have top (p) : IsGreatest (.range fun j => X.val n₀ p (![0, φ] j)) (u.1 p) := ⟨by simp [h, le_total], Set.forall_mem_range.2 (by simp [h])⟩
  convert! Products.Lat.divides_units Y top using 1
  ext1 j; fin_cases j <;> simp⟩

omit [NeZero d] in
theorem AreLegs.of {n₀} {φ ψ : X.E n₀} {G u v : Deg H} (c : Cv u.1 ∧ Cv v.1) (x : ∀ p, u.1 p = max 0 (X.val n₀ p φ)) (y : ∀ p, v.1 p = max 0 (X.val n₀ p ψ)) (big : X.IsBig G)
    (le : (u + v).1 ≤ K • G.1 ∧ Cv (K • G - (u + v)).1) : AreLegs Y K G u v :=
  have two {u : Deg H} {φ} (i : ℕ) (c : Cv u.1) (x : ∀ p, u.1 p = max 0 (X.val n₀ p φ)) : Ends.IsPencil Y (i • u) :=
    (isPencil_leg Y (φ := i • φ) (u := i • u) ((convex P).Convex.nsmul_mem c i) fun p => by simp [x, mul_max_of_nonneg]).imp_right fun ⟨_, h⟩ => ⟨_, h⟩
  ⟨⟨isPencil_leg _ c.1 x, isPencil_leg _ c.2 y⟩, ⟨isPencil_leg _ c.1 x, isPencil_leg _ c.2 y⟩, fun _ => ⟨two _ c.1 x, two _ c.2 y⟩, big,
    fun p => add_nonneg ((le_max_left ..).trans (x p).ge) ((le_max_left ..).trans (y p).ge), le⟩

theorem exists_dim : ∃ V ≥ (0 : ℝ), ∀ᶠ n in 𝔉.𝒰, ∀ a : Deg H, Cv a.1 → Cv (K • 𝔉.deg 1 n - a).1 → dim (W.M n) a ≤ V * W.unit n :=
  (W.eventually_kernels K).exists.elim fun _ h => ((eventually_ge_atTop 0).and h).exists.imp fun _ => .imp_right (·.mono fun _ h a x y => (h a x y).1)

include pos

theorem exists_corank_mul_unit_le (ε0 : 0 < ε) : ∃ t > (0 : ℝ), ∀ᶠ n in 𝔉.𝒰, ∀ {u v a : Deg H}, AreLegs (W.Y n) K (𝔉.deg 1 n) u v → Cv (a - (u + v) - (3 * μ) • 𝔉.deg 1 n).1 → Cv ((3 * K) • 𝔉.deg 1 n - a).1 →
    ∀ θ ∈ Set.Ioo 0 t, ∀ j k : ℕ, k ≤ t * j → ∀ b c, b = a + j • (u + v) → c = b + θ • μ • 𝔉.deg 1 n + k • (u + v) → ∀ s ∈ (W.Y n).all.sec ↑(c - b), IsUnit s →
      Rk ⊤ (Over.mul (W.M n) b c s).hom.range ≤ .ofReal (ε * W.unit n * (j + 1) ^ 2) := by
  obtain ⟨⟨m, κ, κ0, loss⟩, V, -, size⟩ := And.intro (Ends.exists_modulus W pos (3 * K)) (exists_dim W (3 * K))
  obtain ⟨δ, ⟨δ0, δ1⟩, t, t0, slim⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (Generic.rank_range_unit_le_uniform (ω := (m * · ^ κ)) (C := |K| / μ) d V (div_nonneg (abs_nonneg _) pos.1.le)
    (((continuous_const.mul (Real.continuous_rpow_const κ0.le)).tendsto' 0 0 (by simp [κ0.ne'])).mono_left nhdsWithin_le_nhds) ε0)).exists
  refine ⟨t, t0, (loss.and size).mono fun n ⟨loss, size⟩ u v a legs lo hi θ i j k few b c x y => ?_⟩
  have μ0 := pos.1
  have add {x y : Deg H} {t : ℝ} (c : Cv x.1) (p : 0 ≤ t) (e : y = x + t • 𝔉.deg 1 n) : Cv y.1 := Near.Second.convex_of c (𝔉.convex_deg 1 n) p e
  have low : Cv (a - (u + v) - (3 * μ) • 𝔉.deg 1 n + (u + v)).1 := lo.add (legs.pencil.1.1.add legs.pencil.2.1)
  have high : Cv ((3 * K) • 𝔉.deg 1 n - (a - δ • μ • 𝔉.deg 1 n)).1 := add hi (mul_pos δ0 μ0).le (by module)
  have fin a := ((W.isTame.plain n).isOver a).finite
  refine slim (a := a - δ • μ • 𝔉.deg 1 n) (Q := μ • 𝔉.deg 1 n) ⟨W.M n, W.isTame.plain n, W.isTame.regular n, (W.isTame.regular n).thick fin (W.isTame.thick n)⟩ (W.pos n)
    legs.pencil.1 legs.pencil.2 legs.flat (legs.big.smul μ0) legs.nonneg (fun p => (legs.le.1 p).trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (legs.big.nonneg p)).trans_eq (by simp; field_simp)))
    (add lo (t := (3 - δ) * μ) (by nlinarith) (by module)) (size _ (add low (t := (3 - δ) * μ) (by nlinarith) (by module)) high) (fun x i => ?_) θ i j k few b c (by rw [x]; abel) y
  have cv : Cv (x • μ • 𝔉.deg 1 n).1 := ((legs.big.smul μ0).smul i.1).1
  specialize loss x i _ (a - δ • μ • 𝔉.deg 1 n + x • μ • 𝔉.deg 1 n) (add low (t := (1 - δ) * μ) (by nlinarith) (by module)) high
  rw [add_sub_cancel_left, sub_self] at loss
  obtain ⟨z, mem, unit, -⟩ := Free.exists_scalar (Y := W.Y n) cv
  exact ⟨(Ends.abs_dim_le fin).trans (loss cv .zero z mem unit), fun s mem unit => le_of_loss ((W.isTame.plain n)) (loss cv .zero s mem unit)⟩

set_option maxHeartbeats 1600000 in
theorem exists_uniform (k : ℕ) {Λ : ℝ} (Λ0 : 0 < Λ) : ∃ V : ℝ, ∀ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ n in 𝔉.𝒰, ∀ {F : Type} [OpField F] [Consts (W.Y n).C F] [Serves (W.Y n).C F] {S : Exchange (W.Y n).C F}
    {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A} {Z : Products.GradedSubmodules (W.M n)} {E o} {deg : ρ → Deg H} {p q : ℕ} (σ : Scaled (Y := W.Y n) (Products.GradedSubmodules.quot Z) N o deg),
    letI G := 𝔉.deg 1 n; 0 < p → 0 < q → σ.w / (p * q) * W.unit n ≤ Λ → AreLegs (W.Y n) K G (T.deg (p, 0)) (T.deg (0, q)) → T.HasPencils → IsDeep S.toTwin N.Φ → IsTaut (W.M n) → Ends.IsTied Z k E → 0 ∈ E → Cv o.1 →
    (∀ e ∈ E, Cv (o + T.deg (p, q) + e - (3 * μ) • G).1 ∧ Cv (K • G - (o + T.deg (p, q) + e)).1) → ∃ τ > (0 : ℝ), ∀ (a : Deg H) (c : Cv a.1), Cv (K • G - a).1 → Mx.rk (σ.R a c).P ≤ V ∧
      (∀ (δ : Deg H) (x : Cv δ.1), Cv (θ • μ • G - δ).1 → |Mx.rk (σ.R a c).P - Mx.rk (σ.R (a + δ) (c.add x)).P| ≤ ω) ∧
      ∀ (m k : ℕ) (box : B.Cell tripleUltrafilter), (∀ x, ‖box.ρ m x‖ = B.rank tripleUltrafilter m x) → k + 1 ≤ τ * m → ∀ b s, b = a + θ • μ • G + k • T.deg (p, q) → Joins a b s → (∀ q, IsUnit (s q)) →
        Mx.rk (σ.R a c).P ≤ Mx.rk ((Sites.inner σ.R).on box m a b s) + 2 * ω := by
  obtain ⟨⟨m, κ, κ0, loss⟩, V, V0, size⟩ := And.intro (Ends.exists_modulus W pos (3 * K)) (exists_dim W (2 * K))
  refine ⟨V * Λ, fun ω ω0 => ?_⟩
  obtain ⟨t, t0, slim⟩ := exists_corank_mul_unit_le W pos K (ε := ω / 6 / Λ) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT t0, Ioc_mem_nhdsGT one_pos, nhdsWithin_le_nhds ((((continuous_const (y := m)).mul (Real.continuous_rpow_const κ0.le)).tendsto' 0 0
    (by simp [κ0.ne'])).eventually_le_const (show 0 < ω / Λ / (4 * (k + 1)) by positivity))] with θ short one (small : m * θ ^ κ ≤ _)
  filter_upwards [loss, size, slim] with n loss size slim F _ _ _ S T B A N Z E o deg p q σ p0 q0 weight legs pencils deep taut tied zero co room
  have sum : T.deg (p, 0) + T.deg (0, q) = T.deg (p, q) := by rw [← map_add]; simp
  have add {x y z : Deg H} (c : Cv x.1) (k : Cv y.1) (e : z = x + y := by module) : Cv z.1 := e ▸ c.add k
  have spans {a : Deg H} (c : Cv a.1) := pencils.spans (a := fun _ : Unit => a + o) (((isFed (W.isTame.regular n)).quot Z).multiple σ.multiple σ.taut.1) σ.L fun _ => c.add co
  have lim {a : Deg H} (c : Cv a.1) := σ.tendsto_length (spans c) c p0 q0
  have ends {x u : Deg H} (c : Cv u.1) (m : x ∈ [0, u]) : Cv x.1 ∧ Cv (u - x).1 := by
    obtain e | e := List.mem_pair.1 m <;> rw [e]
    exacts [⟨.zero, by rwa [sub_zero]⟩, ⟨c, by rw [sub_self]; exact .zero⟩]
  have w0 := σ.pos; have u0 := W.pos n; have := (W.isTame.plain n).space
  have cv : Cv (θ • μ • 𝔉.deg 1 n).1 := ((legs.big.smul pos.1).smul one.1).1
  have long : Cv (T.deg (p, q)).1 := sum ▸ legs.pencil.1.1.add legs.pencil.2.1
  have bound {a : Deg H} (c : Cv a.1) (high : Cv (K • 𝔉.deg 1 n - a).1) : Mx.rk (σ.R a c).P ≤ V * Λ := le_of_tendsto' (lim c) fun i => by
    have r := (legs.pencil.1.reach_sq legs.pencil.2 (W.isTame.regular n) (a := a + o + T.deg (p, q)) (by rw [sum]; exact add c co) (2 ^ i)).dim_le ((W.isTame.plain n).isOver _).finite
    rw [sum] at r; push_cast at r
    grw [dim_quot_le, r, size _ (add (add c co rfl) long rfl) (add high (room 0 zero).2), ← weight]; exact le_of_eq (by field_simp)
  have near {a δ : Deg H} (c : Cv a.1) (high : Cv (K • 𝔉.deg 1 n - a).1) (x : Cv δ.1) (y : Cv (θ • μ • 𝔉.deg 1 n - δ).1) : |Mx.rk (σ.R a c).P - Mx.rk (σ.R (a + δ) (c.add x)).P| ≤ ω := by
    obtain ⟨z, mem, unit, -⟩ := Free.exists_scalar (Y := W.Y n) x
    refine le_of_tendsto' ((lim c).sub (lim (a := a + δ) (c.add x))).abs fun i => ?_
    have gap (e) : a + δ + o + T.deg (p, q) + e - (a + o + T.deg (p, q) + e) = δ := by abel
    have r := tied.generic (a := a + o + T.deg (p, q)) (b := a + δ + o + T.deg (p, q)) (s := z) (η := m * θ ^ κ * W.unit n) taut (W.isTame.regular n) zero (legs.twice · |>.1) (legs.twice · |>.2)
      (fun e m => Near.Second.convex_of (add c (room e m).1 rfl) (𝔉.convex_deg 1 n) (mul_pos three_pos pos.1).le (by module)) (add x (y := 0) .zero) (fun e m u i v j => by
        replace i := ends legs.pencil.1.1 i; replace j := ends legs.pencil.2.1 j
        exact loss θ one _ _ (Near.Second.convex_of (add (add c (room e m).1 rfl) (add i.1 j.1 rfl) rfl) (𝔉.convex_deg 1 n) pos.1.le (by module))
          (add (add high (room e m).2 rfl) (add legs.le.2 (add i.2 j.2 rfl) rfl))
          (by rwa [gap]) (by rwa [gap]) z (by rwa [gap]) unit) i
    rw [sum] at r
    rw [← mul_sub, ← sub_div, abs_mul, abs_div _ (_ ^ 2), abs_of_pos (by positivity), abs_sq]
    grw [Ends.abs_dim_le (s := z) (length_quot_ne_top Z), r, small, ← le_add_of_nonneg_right (a := (2 : ℝ) ^ i) zero_le_one]
    exact le_trans (le_of_eq (by field_simp)) ((mul_le_mul_of_nonneg_left weight (div_pos ω0 Λ0).le).trans_eq (div_mul_cancel₀ _ Λ0.ne'))
  obtain ⟨r, r0, onto⟩ := deep.uniform_onto T σ.L (t := ω / 3) (ε := ω) (by positivity) (by linarith only [ω0]) ⌈V * Λ + ω⌉₊
  obtain ⟨J, large⟩ := exists_nat_ge t⁻¹
  refine ⟨r / ((J + 2) * p * q), by positivity, fun a c high => ⟨bound c high, fun δ => near c high, fun m k box same few b s eq j us => ?_⟩⟩
  have close := abs_le.1 (near c high cv (by rw [sub_self]; exact .zero))
  rw [← σ.length_twist (spans (c.add cv)) (spans j.2) (c.add cv) j.2 p0 q0 k eq] at close
  have f := j.isFree T o
  have gap (x : Deg H) : b + x - (a + x) = θ • μ • 𝔉.deg 1 n + k • T.deg (p, q) := by rw [eq]; abel
  replace cv := add cv ((convex P).Convex.nsmul_mem long k) (y := k • T.deg (p, q)) rfl
  obtain ⟨g, moved⟩ := exists_move_eq T.free s
  have twist : T.deg (whole ((J * k + 2) * p, (J * k + 2) * q)) = (J * k + 2) • T.deg (p, q) := by rw [← map_nsmul]; simp [whole_apply]
  specialize onto (σ.R a c).1.1 (σ.R b j.2).1.1 m ((J * k + 2) * p * q) box (f.maps σ.Q)
    (Nat.ceil_mono (((σ.R b j.2).generates.limit_eq (σ.R b j.2).1.1).trans_le (by linarith only [close.1, bound c high]))) (by positivity)
    (by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at few; push_cast; linarith only [few, show (0 : ℝ) ≤ (J + 2 * k) * p * q by positivity]) same <|
    ((spans j.2).coker_le (f.maps σ.Q) (n := J * k + 2) (ε := σ.w * (ω / 6 / Λ * W.unit n * ((J * k : ℕ) + 1) ^ 2)) p0 q0 (by omega) (by positivity) (by
      have sec i := (W.Y n).hasSwaps.copy g (Model.Over.mem_shift (Model.Over.mem_shift (j.3 i) o) (T.deg (whole ((J * k + 2) * p, (J * k + 2) * q))))
      rw [LinearMap.ext (Maps.lim_ofSeq σ.L f.mem f.lies (Free.seq_mem f.mem (gap _ ▸ cv))), moved]
      exact Generic.flat_seq_le σ.taut.1 σ.L (s := g • s) (by positivity) sec (by rwa [add_sub_add_right_eq_sub, gap]) fun i => coker_multiple σ.multiple σ.taut.1 w0.le (by positivity) <|
        slim (a := a + o + 2 • T.deg (p, q)) legs (by rw [sum]; exact add c (room 0 zero).1) (add (add high (room 0 zero).2 rfl) (sum ▸ legs.le.2 : Cv (K • 𝔉.deg 1 n - T.deg (p, q)).1))
          θ short (J * k) k (by push_cast; grw [← large, mul_inv_cancel_left₀ t0.ne']) _ _ (by rw [twist, sum]; module) (by rw [eq, sum]; abel) _ (sec i)
          ((us i).map (MulSemiringAction.toRingHom _ _ g))) (by ext <;> simp [whole_apply] <;> ring)).trans <| ENNReal.ofReal_le_ofReal <| by
      rw [area_diag (by positivity)]; push_cast; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at weight
      grw [show (J * k + 1 : ℝ) ≤ J * k + 2 by linarith only]; field_simp; linarith only [weight]
  rw [← sec_eq _ _ f, ← Sites.rk_on σ.R box m j] at onto
  linarith only [onto, close.2]

end FormsAsCovers.Summit.Prime.Yoneda
