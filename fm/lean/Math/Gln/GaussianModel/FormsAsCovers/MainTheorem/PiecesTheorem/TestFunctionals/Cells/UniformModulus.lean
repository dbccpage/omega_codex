import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Depth

set_option backward.isDefEq.respectTransparency false

local notation "Cvx" => Grand.Limit.IsConvex

namespace FormsAsCovers.Summit.Generic
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Free Finset
open Grand.Limit (Divisors)
open Products.Lat (Divides conv)
open scoped ENNReal

variable {ε C : ℝ} {ω : ℝ → ℝ}

def HasModulus {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} (M : Y.Mod H) (Q a : Deg H) (ω : ℝ → ℝ) : Prop :=
  ∀ x ∈ Set.Ioc (0 : ℝ) 1, |dim M a - dim M (a + x • Q)| ≤ ω x ∧ Kernels M a (x • Q) (ω x)

set_option maxHeartbeats 600000 in
theorem rank_range_unit_le_uniform (d : ℕ) [NeZero d] (V : ℝ) (C0 : 0 ≤ C) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (pos : 0 < ε) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∃ t > (0 : ℝ),
    ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {u v a Q : Deg H} {U : ℝ} (E : Y.Sheaf H), 0 < U → IsPencil Y u → IsPencil Y v →
      IsPencil Y.flat u ∧ IsPencil Y.flat v → X.IsBig Q → 0 ≤ (u + v).1 →
      (u + v).1 ≤ C • Q.1 → Cvx (a - (u + v)).1 → dim E.M a ≤ V * U → HasModulus E.M Q a (ω · * U) → ∀ θ ∈ Set.Ioo 0 t, ∀ n k : ℕ, k ≤ t * n → ∀ b c, b = a + δ • Q + n • (u + v) →
        c = b + θ • Q + k • (u + v) → ∀ s ∈ Y.all.sec ↑(c - b), IsUnit s → Rk ⊤ (mul E.M b c s).hom.range ≤ .ofReal (ε * U * (n + 1) ^ 2) := by
  obtain ⟨η, η0, tiny⟩ := exists_pos_mul_lt (show 0 < ε / 16 by positivity) (V + ε / 16)
  obtain ⟨D, (p : 0 < D), fine⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ((lim.eventually_le_const (show 0 < ε / 16 by positivity)).and (Ioc_mem_nhdsGT one_pos))
  filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with δ ⟨δ0, lt⟩
  obtain ⟨l, ⟨l0, l1⟩, small⟩ := (Eventually.and (Ioo_mem_nhdsGT one_pos) (nhdsWithin_le_nhds ((show ContinuousAt (fun l : ℝ => ((1 + l) ^ d - 1) * (1 + C / δ) ^ d) 0 by
    fun_prop).eventually_le_const (u := η * η) (by simp only [add_zero, one_pow, sub_self, zero_mul]; positivity)))).exists
  refine ⟨min l (l * δ), by positivity, fun {P} _ X Y H u v a Q U E U0 hu hv flat big eff dom c size near θ ⟨θ0, low⟩ n k few b e eb ec s mem unit => ?_⟩
  have w : Cvx (u + v).1 := hu.1.add hv.1
  have cv {x : ℝ} (p : 0 < x) (n : ℕ) : Cvx (x • Q + n • (u + v)).1 := (big.smul p).1.add ((convex P).Convex.nsmul_mem w n)
  have m0 := dim_nonneg (M := E.M) (a := a)
  have vol : 0 < X.vol (δ • Q).1 := (big.smul δ0).3
  replace tiny : (dim E.M a + ε * U / 16) * η < ε * U / 16 := by grw [size]; linarith only [mul_lt_mul_of_pos_right tiny U0]
  replace fine {x} (m : x ∈ Set.Ioo 0 D) : ω x * U ≤ ε * U / 16 ∧ x ∈ Set.Ioc 0 1 := (fine m).imp_left fun l => by linarith only [mul_le_mul_of_nonneg_right l U0.le]
  replace pos := mul_pos pos U0
  generalize ε * U = ε at pos tiny fine ⊢
  replace small : ((1 + l) ^ d - 1) * X.vol ↑(δ • Q + (u + v)) ≤ η * (X.vol (δ • Q).1 * η) := by
    have : X.vol ↑(δ • Q + (u + v)) ≤ (1 + C / δ) ^ d * X.vol (δ • Q).1 := by
      rw [← Free.vol_smul X (D := (δ • Q).1) (big.smul δ0).1 (by positivity)]
      exact Free.vol_mono X ((big.smul δ0).1.add w) (Divisors.smul_mem (by positivity) (big.smul δ0).1) ((add_le_add le_rfl dom).trans_eq
        (show δ • Q.1 + C • Q.1 = (1 + C / δ) • δ • Q.1 by rw [add_smul, one_smul, smul_smul, div_mul_cancel₀ _ δ0.ne']))
    linarith only [mul_le_mul_of_nonneg_left this (sub_nonneg.2 (one_le_pow₀ (n := d) (le_add_of_nonneg_right l0.le))), mul_le_mul_of_nonneg_right small vol.le]
  replace low : θ ≤ l * δ := low.le.trans (min_le_right ..)
  replace few : k ≤ l * n := by grw [few, min_le_left]
  have y0 := add_pos δ0 θ0
  obtain rfl : e = a + ((δ + θ) • Q + (n + k) • (u + v)) := by rw [ec, eb]; module
  obtain rfl := eb.trans (add_assoc ..)
  have thin := have k : ω (δ + θ) * U ≤ ε / 16 ∧ δ + θ ∈ Set.Ioc 0 1 := @fine (δ + θ) ⟨y0, by nlinarith only [lt, low, l1, δ0]⟩; (near _ k.2).imp (·.trans k.1) (·.mono k.1)
  refine ((add_assoc a _ _ ▸ hu.reach_sq (a := a + (δ + θ) • Q) hv E.regular (add_sub_right_comm a .. ▸ c.add (big.smul y0).1) (n + k)).coker_le (k := η * (n + 1) ^ 2)
    (big.smul y0).1 (cv δ0 n) (cv y0 _) (big.smul y0).3 η0 (by positivity) (by positivity) thin (by rwa [add_sub_add_left_eq_sub] at mem) unit ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have le : X.vol ↑((δ + θ) • Q + (n + k) • (u + v)) ≤ (1 + l) ^ d * X.vol ↑(δ • Q + n • (u + v)) := by
      rw [← Free.vol_smul X (cv δ0 n) (by positivity)]
      refine Free.vol_mono X (cv y0 _) (Divisors.smul_mem (by positivity) (cv δ0 n)) fun p => ?_
      change (δ + θ) * Q.1 p + (n + k) • (u + v).1 p ≤ (1 + l) * (δ * Q.1 p + n • (u + v).1 p)
      simp only [nsmul_eq_mul, Nat.cast_add]; linarith only [mul_le_mul_of_nonneg_right low (big.nonneg p), mul_le_mul_of_nonneg_right few (eff p)]
    have := mul_le_mul_of_nonneg_left (vol_le_sq eff flat (b := δ • Q) (big.smul δ0).1 n) (sub_nonneg.2 (one_le_pow₀ (n := d) (le_add_of_nonneg_right l0.le)))
    grw [le, ← show X.vol (δ • Q).1 ≤ X.vol ((δ + θ) • Q).1 from Free.vol_mono X (big.smul δ0).1 (big.smul y0).1 (smul_le_smul_of_nonneg_right (by linarith) big.nonneg)]
    linarith only [this, mul_le_mul_of_nonneg_right small (sq_nonneg (n + 1 : ℝ))]
  push_cast
  grw [show dim E.M (a + (δ + θ) • Q) ≤ dim E.M a + ε / 16 by linarith [(abs_le.1 thin.1).1], show (n + k + 1 : ℝ) ≤ 2 * (n + 1) by grw [few, l1]; linarith,
    show dim E.M a * η ≤ ε / 16 by nlinarith]
  linarith only [mul_le_mul_of_nonneg_right tiny.le (sq_nonneg (n + 1 : ℝ)), show 0 ≤ ε * (n + 1) ^ 2 by positivity]

theorem flat_seq_le {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b : Deg H} (plain : IsPlain M) (L : Flat fun _ => M) {s : _ → Y.Ring} (p : 0 ≤ ε)
    (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (v : Cvx (b - a).1) (k : ∀ q, Rk ⊤ (mul M a b (s q)).hom.range ≤ .ofReal ε) : Rk ⊤ (act L a b (Y.seq s)).range ≤ .ofReal ε := by
  simp only [coker_eq (have := plain.space b; show RamanujanBound.elen (M.obj b) ≠ ∞ from Rk_ne_top Module.Finite.fg_top ⊥), ENNReal.ofReal_le_ofReal_iff p] at k
  have := plain.space a
  have l := Free.le_Rk_of_lim L (ρ := dim M b - ε) (W := (act L a b (Y.seq s)).range) (fun q => Submodule.fg_range (mul M a b (s q)).hom)
    (fun y h => by choose x e using h; exact ⟨_, (act_lim L m (Free.seq_mem m v) x).trans (congrArg _ (funext e))⟩) fun x l => .of_forall fun q => l.le.trans (sub_le_comm.1 (k q))
  have e := congrArg ENNReal.toReal (Rk.add_of_le (le_top (a := (act L a b (Y.seq s)).range)) bot_le)
  have fin {U V : Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj b)} : Rk U V ≠ ⊤ := ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top V) (Rk.mono_left le_top)
  rw [ENNReal.toReal_add fin fin] at e
  replace e := e.trans (tendsto_nhds_unique (L.tendsto_dim _) tendsto_const_nhds)
  rw [← ENNReal.ofReal_toReal fin]; exact ENNReal.ofReal_le_ofReal (by linarith)

end FormsAsCovers.Summit.Generic

namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)
variable {K F : Type} [OpField K] [OpField F] {B : Ground} {A : B.Tame tripleUltrafilter} {ε δ t : ℝ}

open Link in
theorem IsDeep.eventually_onto {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {a b : Deg H} {S : Exchange Y.C F} {T : NearSectionPair H S}
    {M : Y.Mod H} {L : Flat fun _ => M} {N : Link A S.toTwin} (h : IsDeep S.toTwin N.Φ) {k l : ℕ} (z : 0 < t) (lt : t < ε / 2)
    (U : T.Frame L N.order a k) (V : T.Frame L N.order b l) {n : ℚ} (pos : 0 < n) : ∀ᶠ m in atTop, ∀ (c : B.Cell tripleUltrafilter) (f : T.Maps M a b), (∀ x, ‖c.ρ m x‖ = B.rank tripleUltrafilter m x) →
      Rk ⊤ (f.lim L (n, n)).range ≤ .ofReal (t / 2 * area (n, n)) → Mx.rk V.P ≤ Mx.rk (N.on c m (NearSectionPair.mat U V f)) + ε := by
  obtain ⟨δ, δ0, le⟩ := exists_pos_mul_lt (sub_pos.2 lt) l
  obtain ⟨r, h, (r0 : 0 < r)⟩ := ((h δ δ0).and self_mem_nhdsWithin).exists
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop r0).eventually_ge_atTop (n : ℝ)] with m low c f box onto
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

set_option maxHeartbeats 800000 in
theorem uniform_deep (d : ℕ) [NeZero d] (V : ℝ) {C : ℝ} {ω : ℝ → ℝ} (C0 : 0 ≤ C) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0,
    ∀ {P F : Type} [Divisors P] [OpField F] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {B : Ground} {A : B.Tame tripleUltrafilter}
      {N : Sites T A} (E : Y.Sheaf H) {M : Y.Mod H} {L : Flat fun _ => M} {n : Deg H → ℕ} {o : Deg H} (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (n a)) {a b Q : Deg H} {U : ℝ} {k : ℕ},
      0 < U → IsPlain M → (∀ a b s, Rk ⊤ (mul M a b s).hom.range ≤ Rk ⊤ (mul E.M a b s).hom.range) → X.IsBig Q → T.HasPencils →
      Generic.IsPencil Y.flat (T.deg ((1 : ℚ), 0)) ∧ Generic.IsPencil Y.flat (T.deg (0, (1 : ℚ))) → (T.deg 1).1 ≤ C • Q.1 → IsDeep S.toTwin N.Φ → Cvx (a + o - T.deg 1 - Q).1 →
      (∀ x ∈ Set.Ioc (0 : ℝ) 1, dim E.M (a + o - x • Q) ≤ V * U ∧ Generic.HasModulus E.M Q (a + o - x • Q) (ω · * U)) → Cvx a.1 → b = a + θ • Q + k • T.deg 1 →
      ∀ᶠ m in atTop, ∀ c : B.Cell tripleUltrafilter, (∀ x, ‖c.ρ m x‖ = B.rank tripleUltrafilter m x) → ∀ s, Joins a b s → (∀ q, IsUnit (s q)) →
        Mx.rk ((Sites.inner R).on c m b b 1) ≤ Mx.rk ((Sites.inner R).on c m a b s) + ε * U := by
  obtain ⟨x, le, r, r0, slim⟩ := (Eventually.and (Ioc_mem_nhdsGT one_pos) (Generic.rank_range_unit_le_uniform d V C0 lim (ε := ε / 24) (by positivity))).exists
  filter_upwards [Ioo_mem_nhdsGT r0] with θ narrow P F _ _ X Y H _ _ S T B A N E M L _ o R a b Q U k U0 plain quot big pencils flat dom deep room thin ca eq
  have one := T.isConvex zero_le_one; have θ0 := narrow.1
  have pencil {v} (h : T.HasPencil v) (p : 0 ≤ v) : Generic.IsPencil Y (T.deg v) := let ⟨x, δ, _, k, _⟩ := h; ⟨T.isConvex p, x, δ, k⟩
  have hu := pencil (pencils one_pos).1 (by simp [Prod.le_def]); have hv := pencil (pencils one_pos).2 (by simp [Prod.le_def])
  have sum : T.deg ((1 : ℚ), 0) + T.deg (0, (1 : ℚ)) = T.deg 1 := by rw [← map_add]; congr 1; ext <;> simp
  generalize T.deg ((1 : ℚ), 0) = u, T.deg (0, (1 : ℚ)) = v at hu hv sum flat
  have cv : Cvx (θ • Q + k • T.deg 1).1 := (big.smul θ0).1.add ((convex P).Convex.nsmul_mem one k)
  obtain ⟨n, n1, few⟩ := ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 : ℝ)).and ((tendsto_natCast_atTop_atTop.const_mul_atTop r0).eventually_ge_atTop (k : ℝ))).exists
  filter_upwards [deep.eventually_onto (t := ε * U / 3) (ε := ε * U) (by positivity) (by linarith [mul_pos pos U0]) (R a ca).1.1 (R b (by rw [eq, add_assoc]; exact ca.add cv)).1.1
    (n := n) (mod_cast (one_pos.trans n1 : (0 : ℝ) < n))] with m key c box s j us
  have f := j.isFree T o
  replace key := key c (f.maps M) box <| by
    have gap (x : Deg H) : b + x - (a + x) = θ • Q + k • T.deg 1 := by rw [eq]; abel
    have mem := Free.seq_mem f.mem (gap _ ▸ cv)
    obtain ⟨g, moved⟩ := exists_move_eq T.free s
    have sec q := Y.hasSwaps.copy g (Model.Over.mem_shift (Model.Over.mem_shift (j.3 q) o) (T.deg ((n : ℚ), (n : ℚ))))
    have deg : T.deg ((n : ℚ), (n : ℚ)) = n • (u + v) := by rw [sum, ← map_nsmul]; congr 1; ext <;> simp
    rw [LinearMap.ext (Maps.lim_ofSeq L f.mem f.lies mem), moved]
    refine (Generic.flat_seq_le plain L (s := g • s) (by positivity) sec (by rwa [add_sub_add_right_eq_sub, gap]) fun q => (quot ..).trans <|
      slim E U0 hu hv flat big (sum ▸ T.nonneg zero_le_one) (sum ▸ dom)
      ((by rw [sum]; module : a + o - T.deg 1 - Q + (1 - x) • Q = a + o - x • Q - (u + v)) ▸ room.add (Divisors.smul_mem (sub_nonneg.2 le.2) big.convex)) (thin x le).1 (thin x le).2 θ narrow n k few _ _
        (by rw [deg]; abel) (by rw [eq, sum]; abel) _ (sec q) ((us q).map (MulSemiringAction.toRingHom _ _ g))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [area_diag (by positivity)]; push_cast; grw [show (n + 1 : ℝ) ≤ 2 * n by linarith]; exact le_of_eq (by ring)
  rwa [← sec_eq _ _ f, ← Sites.rk_on R c m j, ← Sites.on_one R c m j.2] at key

end FormsAsCovers.Summit.Prime.Yoneda
