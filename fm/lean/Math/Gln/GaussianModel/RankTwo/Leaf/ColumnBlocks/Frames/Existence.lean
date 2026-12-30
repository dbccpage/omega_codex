import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.Basic
import Gln.GaussianModel.RankTwo.Points.Balance.Frames.NarrowBases
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.Main

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Filter Topology Points Component Descent

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {ω : LegTurn} {p : ℝ × ℝ} {σ σ' y y' e e' ε κ : ℝ} {Z Z' : Sys Ω} {M M' : Samp K Q.P}

theorem near_mul_right {w} (h : Frames.Near w M M' 0) (V : Samp K Q.P) : Frames.Near w (M * V) (M' * V) 0 := by
  obtain ⟨N, A, B, _, _, rfl, rfl, h⟩ := h
  obtain ⟨⟨T, c, n, a⟩, T', c', -, b⟩ := And.intro (exists_common_sites N A) (exists_common_sites N B)
  obtain ⟨D, E, _, t, j, d, e, -, rfl⟩ := V.exists_off (c.union c')
  have := HasLim.of_on t e
  rw [sampled_mul_of_disjoint j (On.inl n) (fun z => On.inl (a z)) d e, sampled_mul_of_disjoint j (On.inl n) (fun z => On.inr (b z)) d e]
  exact ⟨_, _, _, inferInstance, inferInstance, sampled_inf_kernel .., sampled_inf_kernel .., (w.mono fun z =>
    (Frames.dist_factor (On.inl (a z)) (On.inr (b z)) (On.compl d j) (On.compl (e z) j)).trans
      (mul_le_of_le_one_right dist_nonneg (by simpa using (sampledSystem₂ D E).rank_le_one z))).trans h⟩

theorem near_mul {w} {V V' : Samp K Q.P} (h : Frames.Near w M M' 0) (k : Frames.Near w V V' 0) : Frames.Near w (M * V) (M' * V') 0 :=
  (near_mul_right h V).trans (by simpa only [mul_comm] using near_mul_right k M')

theorem near_one {w} : Frames.Near w (1 : Samp K Q.P) 1 0 := ⟨_, _, _, inferInstance, inferInstance, Samp.one_def.symm, Samp.one_def.symm, by simp⟩

theorem near_rank {w} (h : Frames.Near w M M' 0) : w M.rank = w M'.rank := by
  suffices k : ∀ {M M' : Samp K Q.P}, Frames.Near w M M' 0 → w M'.rank ≤ w M.rank from (k h.symm).antisymm (k h)
  rintro _ _ ⟨N, A, B, _, _, rfl, rfl, h⟩
  grw [Samp.mean_rank_sampled, w.share_le_add_kernel B A, w.mono fun z => excess_le_dist₂ (A z) (B z), h]; simp

theorem near_fibre {w} (h : Frames.Near w M M' e) (Λ : ℝ) (l : 0 ≤ Λ := by positivity) : (M.map red).hull w Λ ≤ (M'.map red).hull w Λ + Λ * e := by
  obtain ⟨N, A, B, _, _, rfl, rfl, h⟩ := h
  simp only [Samp.map_sampled, Samp.hull_sampled _ _ _ l]
  grw [w.hull_le_add_kernel _ _ fun z => red (N ⊓ B z), ← h]
  gcongr with z
  exact (excess_le_dist₂ ..).trans ((red.dist_le ..).trans (by simpa [dist_comm] using dist_inf_inf N (A z) N (B z)))

theorem small_mono {m} (h : 𝓢.Small m σ e M) (p : 0 ≤ σ) (l : e ≤ e') : 𝓢.Small m σ e' M :=
  have ⟨s, σ', O, j, k, o, a, b, c, d, i⟩ := h; ⟨s, σ', O, j, k, o, a, fun i => by grw [b, l], c.trans l, d.trans l, i⟩

variable (S) in
structure Tilted (e : ℝ) (Z : Sys Ω) : Prop where
  «over» : Z.Over S.const ⊤
  tilt (i) : ∀ Λ ≥ 0, (S.height i).tilt Z Λ ≤ e

theorem Tilted.mono (h : Tilted S e Z) (l : e ≤ e') : Tilted S e' Z := ⟨h.over, fun i Λ p => (h.tilt i Λ p).trans l⟩

theorem Tilted.mul (h : Tilted S e Z) (k : Tilted S e' Z') : Tilted S (e + e') (Z * Z') := by
  obtain ⟨⟨p, a⟩, q, b⟩ := And.intro (Bases.rat_of_tilt (h := S.height) h.over h.tilt) (Bases.rat_of_tilt (h := S.height) k.over k.tilt)
  exact ⟨h.over.mul k.over, fun i Λ l => by grw [(p.mul q).tilt_le i l, p.deg_mul q, a, b]⟩

variable (𝓢 ω p σ y e Z M) in
structure Tiny : Prop extends Tilted S (3 * e) Z where
  lattice : ∃ M₀, Q.IsLattice 𝓢.w (sysOver S f Z) M₀ ∧ Frames.Near 𝓢.w M₀ M 0
  small : ∃ (s σ' O : _) (n : ℕ), 𝓢.Piece s σ' O ∧ σ ≤ σ' ∧ (∀ i, Member.degree s i ≤ y) ∧ n * p.1 ≤ e ∧ (O * Q.plain (pair (members ω p) n n)).Iso M

namespace Tiny

theorem one (s : σ ≤ 1) (a : 0 ≤ y) (b : 0 ≤ e) : Tiny 𝓢 ω p σ y e 1 1 :=
  ⟨⟨Sys.Over.one, fun i Λ l => by simpa [Height.tilt_one _ l]⟩, ⟨1, by simpa using Q.isLattice_plain 𝓢.w 0, near_one⟩, 0, 1, _, 0, .plain 𝓢 0, s, by simpa,
    by simpa, by simp [pair]⟩

theorem pow (h : Tiny 𝓢 ω p σ y e Z M) (s0 : 0 ≤ σ) (n : ℕ) : Tiny 𝓢 ω p (σ ^ n) (n * y) (n * e) (Z ^ n) (M ^ n) := by
  obtain ⟨s, σ', O, k, o, a, b, c, i⟩ := h.small
  obtain ⟨N, l, near⟩ := h.lattice
  refine ⟨?_, ⟨N ^ n, by simpa using l.pow n, n.rec near_one fun _ k => near_mul k near⟩, n • s, σ' ^ n, O ^ n, n * k, ?_, by gcongr, fun i => by grw [Member.degree_nsmul, b],
    by grw [Nat.cast_mul, mul_assoc, c], by simpa [pair, mul_pow, pow_mul'] using i.pow n⟩
  · induction n with
    | zero => simpa using (one (𝓢 := 𝓢) (ω := ω) (p := p) le_rfl le_rfl le_rfl).1
    | succ n k => convert k.mul h.1 using 1 <;> first | rfl | (push_cast; ring)
  · induction n with
    | zero => simpa using Surface.Piece.plain 𝓢 0
    | succ n k => simpa only [succ_nsmul, pow_succ] using k.mul o

theorem mul (h : Tiny 𝓢 ω p σ y e Z M) (k : Tiny 𝓢 ω p σ' y' e' Z' M') (s0 : 0 ≤ σ') : Tiny 𝓢 ω p (σ * σ') (y + y') (e + e') (Z * Z') (M * M') := by
  obtain ⟨⟨s, _, O, n, o, a, b, c, i⟩, s', _, O', n', o', a', b', c', i'⟩ := And.intro h.small k.small
  obtain ⟨⟨_, l, x⟩, _, l', x'⟩ := And.intro h.lattice k.lattice
  refine ⟨mul_add 3 e e' ▸ h.1.mul k.1, ⟨_, by simpa using l.mul l', near_mul x x'⟩, _, _, _, n + n', o.mul o', mul_le_mul a a' s0 o.pos.le,
    fun i => by grw [Member.degree_add, b, b'], by push_cast; linarith, ?_⟩
  convert i.mul i' using 1; simp [pair, pow_add]; ac_rfl

theorem piece (h : Tiny 𝓢 ω p σ y e Z M) : ∃ s σ, 𝓢.Piece s σ M := have ⟨_, _, _, _, o, _, _, _, i⟩ := h.small; ⟨_, _, (o.mul (.plain _ _)).iso i⟩

end Tiny

variable (𝓢 ω σ ε p κ M) in
structure Good (𝓛 : Finset (Multiset Member × ℝ × ℝ)) : Prop where
  pos : 0 < p.1 ∧ 0 < p.2 ∧ 0 < κ
  small : 𝓢.Small (members ω p) σ ε M
  flat (j k : ℕ) : j * p.1 ≤ ε⁻¹ → k * p.1 ≤ ε⁻¹ → letI X := (M * Q.plain (pair (members ω p) j k)).map red
    X.deficit 𝓢.w (κ * (j * p.1) * (k * p.1)) ≤ ε * κ * 𝓢.w X.rank
  absorbs : ∃ Z, Tilted S ε Z ∧ ∀ q ∈ 𝓛, ∀ Λ ≥ 0, letI t := turned ω p q.2.1 q.2.2; letI X := M * Q.plain t * Q.plain q.1
    X.hull 𝓢.w (Λ * κ) ≤ (S.hull (Z * (S.prod t * S.prod q.1)) (fun _ => ε) Λ + ε * Λ) * κ * 𝓢.w X.rank

@[reducible] def Good.seed {𝓛} (h : Good 𝓢 ω p σ ε κ M 𝓛) : Seed 𝓢 :=
  ⟨p, ω, κ, M, h.pos.1, h.pos.2.1, h.pos.2.2, have ⟨_, _, _, _, _, o, _, _, _, _, i⟩ := h.small; ⟨_, _, (o.mul (.plain _ _)).iso i⟩⟩

theorem parameterFilter_le_skewParameterFilter : late ≤ skewParameterFilter := fun _ h =>
  eventually_iff_nhdsGT_zero_atTop.2 <| (eventually_bind.1 h).mono fun _ h => (Eventually.curry h).self_of_nhds

theorem eventually_good {P : Seed 𝓢 → Prop} (F : 𝓢.Fits Q) (h : ∀ᶠ x in seeds 𝓢, P x) (ω) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ σ > 0, ∀ᶠ 𝓛 in atTop, ∀ᶠ p in late, ∀ x : Seed 𝓢, x.p = p → x.ω = ω → Good 𝓢 ω p σ ε x.κ x.M 𝓛 → P x := by
  obtain ⟨l, iff⟩ : ∃ l : Filter (Seed 𝓢), ∀ P : _ → Prop, (∀ᶠ x in l, P x) ↔
      ∀ᶠ ε in 𝓝[>] 0, ∀ σ > 0, ∀ᶠ 𝓛 in atTop, ∀ᶠ p in late, ∀ x : Seed 𝓢, x.p = p → x.ω = ω → Good 𝓢 ω p σ ε x.κ x.M 𝓛 → P x :=
    ⟨(𝓝[>] 0).bind fun ε => (𝓟 (.Ioi 0)).bind fun σ => atTop.bind fun 𝓛 => late.bind fun p => 𝓟 {x | x.p = p ∧ x.ω = ω ∧ Good 𝓢 ω p σ ε x.κ x.M 𝓛},
      fun _ => by simp only [eventually_bind, eventually_principal, Set.mem_ofPred_eq, and_imp]; rfl⟩
  refine (iff P).1 (h.filter_mono (le_sSup (show IsAsymptoticFrameFilter 𝓢 l from ⟨fun U m => (iff _).2 ?_, fun η e => (iff _).2 ?_, fun η e => (iff _).2 ?_,
    fun A a0 b b0 η e => (iff _).2 ?_, fun s A a0 b b0 Λ l η e => (iff _).2 ?_⟩)))
  · exact .of_forall fun _ _ _ => .of_forall fun _ => mem_of_superset m fun _ h _ e _ _ => e ▸ h
  · filter_upwards [Ioc_mem_nhdsGT e] with ε m σ s
    exact .of_forall fun _ => .of_forall fun _ x e o g => ⟨σ, s, e ▸ o ▸ small_mono g.small s.le m.2⟩
  · obtain ⟨a, p, h⟩ := F.slight_turn e
    filter_upwards [Ioc_mem_nhdsGT p] with ε m σ s
    exact .of_forall fun _ => ((Eventually.diag_of_prod (eventually_map.1 (h σ s))).filter_mono parameterFilter_le_skewParameterFilter).mono fun _ h x e o g =>
      e ▸ o ▸ h ω _ (small_mono g.small s.le m.2)
  · have q : 0 < η * (A * b) / 2 := by positivity
    filter_upwards [Ioc_mem_nhdsGT q, tendsto_inv_nhdsGT_zero.eventually_ge_atTop A, tendsto_inv_nhdsGT_zero.eventually_ge_atTop b] with ε m a1 b1 σ _
    refine .of_forall fun _ => ?_
    filter_upwards [tendsto_fst_nhdsGT_zero.eventually (((tendsto_floor_mul a0.le).mul (tendsto_floor_mul b0.le)).eventually_const_le (sub_lt_self _ q))]
    rintro _ l x rfl rfl g
    have a := (floor_mul_mem x.fst_pos a0.le).2; have c := (floor_mul_mem x.fst_pos b0.le).2
    have h : ((x.frame A b).map red).deficit _ _ ≤ _ * 𝓢.w ((x.frame A b).map red).rank := g.flat _ _ (a.trans a1) (c.trans b1)
    have := x.pos; have := x.fst_pos
    rw [Samp.deficit, Samp.rank_map, sub_le_comm] at h
    refine le_trans ?_ (h.trans (Samp.hull_mono _ _ (by grw [a, c]; linarith)))
    nlinarith [mul_pos x.pos (x.rank_pos A b), m.2]
  · filter_upwards [exists_hull_le S ω s a0 b0 l (ε := η / (1 + 2 * Λ)) (by positivity), Ioc_mem_nhdsGT (show 0 < η / (1 + 2 * Λ) by positivity)] with ε h m σ _
    filter_upwards [eventually_ge_atTop {(s, A, b)}] with 𝓛 i
    filter_upwards [h]
    rintro _ h x rfl rfl ⟨-, -, -, Z, z, k⟩
    have := x.pos
    refine (k _ (Finset.singleton_subset_iff.1 i) Λ l).trans (mul_le_mul_of_nonneg_right ?_ (Samp.mean_rank_nonneg ..))
    grw [h Z z.over z.tilt, m.2]; apply le_of_eq; field_simp; ring

theorem exists_good (F : 𝓢.Fits Q) (B : Q.Poised 𝓢.w) (p : 0 < ε) (n : ℕ) (ω) : ∃ σ > 0, ∀ᶠ p in late, ∀ 𝓛, ∃ κ κ' M M',
    Good 𝓢 ω p σ ε κ M 𝓛 ∧ Good 𝓢 ω p σ ε κ' M' 𝓛 ∧ Good 𝓢 ω p σ ε κ (M * M' ^ n) 𝓛 := by
  classical
  obtain ⟨e, e0, eq⟩ : ∃ e > 0, 3 * (e + n * e) = ε := ⟨ε / 3 / (1 + n), by positivity, by field_simp⟩
  have ne : 0 ≤ n * e := by positivity
  obtain ⟨η, η0, B⟩ := B (.exp (0, ω)) 1 ε⁻¹ e0
  simp only [Leg.coe_exp, Real.exp_zero, Leg.coe_one, one_mul] at B
  obtain ⟨ε', H, m⟩ := ((S.eventually_completes η0).and (Ioc_mem_nhdsGT p)).exists
  obtain ⟨c, c0, bases⟩ := S.hasBases ε' m.1
  obtain ⟨σ, s0, sc, s1⟩ : ∃ σ > 0, σ ≤ c ∧ σ ≤ 1 := ⟨min c 1, by positivity, by simp⟩
  obtain ⟨z, H, ⟨z0, z1⟩, -, z2⟩ := ((H c c0).and (inter_mem (Ioc_mem_nhdsGT (show 0 < σ * σ ^ n * e by positivity)) (Ioc_mem_nhdsGT e0))).exists
  obtain ⟨θ, H, (t0 : 0 < θ)⟩ := ((H _ (mul_pos c0 z0)).and self_mem_nhdsWithin).exists
  refine ⟨σ * σ ^ n, by positivity, eventually_iff_nhdsGT_zero_atTop.2 ?_⟩
  filter_upwards [B c c0, Ioc_mem_nhdsGT t0] with δ B ⟨d0, d1⟩
  filter_upwards [B, eventually_gt_atTop 0, eventually_ge_atTop 1, eventually_ge_atTop θ⁻¹] with r ⟨k, k1, B⟩ r0 r1 r2 𝓛
  have : δ / r ≤ θ * δ := by grw [← r2]; simp [mul_comm]
  obtain ⟨t, H⟩ := (H ((skew δ r).turn ω) ((skew δ r).mirror.turn ω) (by simp [GenericSurface.AreSmallAndSkew, d0, r0, d1, this])).exists_forall_of_atTop
  have tilt : Tilted S (2 * e) (S.prod (pair (members ω (δ, r)) k k)) := ⟨S.over_prod _, fun i Λ l => (S.tilt_prod _ i l).trans <| by
    have := div_le_self (mul_nonneg k.cast_nonneg d0.le) r1
    fin_cases i <;> simp [degree_members, Descent.degree_blocks d0 r0] <;> linarith⟩
  have one : Tiny 𝓢 ω (δ, r) (σ ^ n) (n * z) (n * e) 1 1 := .one (pow_le_one₀ s0.le s1) (by positivity) ne
  suffices h : ∀ Z' M', Tiny 𝓢 ω (δ, r) (σ ^ n) (n * z) (n * e) Z' M' → ∃ Z M κ, Tiny 𝓢 ω (δ, r) σ z e Z M ∧
      Good 𝓢 ω (δ, r) (σ * σ ^ n) ε κ (M * 1) 𝓛 ∧ Good 𝓢 ω (δ, r) (σ * σ ^ n) ε κ (M * M') 𝓛 by
    simp only [mul_one] at h
    obtain ⟨_, M', κ', k, b, -⟩ := h _ _ one
    obtain ⟨_, M, κ, -, a, c⟩ := h _ _ (k.pow s0.le n)
    exact ⟨κ, κ', M, M', a, b, c⟩
  intro Z' M' tiny'
  obtain ⟨s, s', ν, ν', κ, w, n0, n1, -, rank, base⟩ := bases z z0
    (t ∪ .image₂ (fun Z q => S.prod (pair (members ω (δ, r)) k k) * Z * (S.prod (turned ω (δ, r) q.2.1 q.2.2) * S.prod q.1)) {1, Z'} 𝓛)
  have piece := S.isPieceOf_layer s s' n0 n1.le
  replace w := (Member.total_le_weight _).trans w
  replace rank : c * (S.prod (s + s')).rank ≤ (layerOf S.const (S.prod s) ν ν' * S.prod s').rank := by
    rw [S.prod_add, Sys.rank_mul, Sys.rank_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right rank (Sys.rank_nonneg _)
  obtain ⟨M₀, l, flat⟩ := B _ κ (H _ Finset.subset_union_left _ κ _ base piece rank w)
  rw [show blocksAt (.exp (0, ω)) 1 δ r = pair (members ω (δ, r)) from rfl] at l flat
  obtain ⟨Y, M, y, iso, near⟩ := F.exists_lattice piece base.over.pos l
  have tiny : Tiny 𝓢 ω (δ, r) σ z e _ M := ⟨(Tilted.mul ⟨base.over, base.tilt⟩ tilt).mono (by linarith), ⟨_, l, near⟩, _, _, _, k, y,
    sc.trans (by rwa [le_div_iff₀ (by positivity), ← S.rank_prod]), fun i => (Member.degree_le_total ..).trans w, k1, iso⟩
  suffices h : ∀ Z ∈ ({1, Z'} : Finset _), ∀ N, Tiny 𝓢 ω (δ, r) (σ ^ n) (n * z) (n * e) Z N → Good 𝓢 ω (δ, r) (σ * σ ^ n) ε κ (M * N) 𝓛 from
    ⟨_, M, κ, tiny, h 1 (by simp) 1 one, h Z' (by simp) M' tiny'⟩
  have := base.pos
  refine fun Z mem N h => have all := tiny.mul h (by positivity); ⟨⟨d0, r0, base.pos⟩, ?_, fun i j a b => ?_, _, (tilt.mul h.1).mono (by linarith), fun q i Λ p => ?_⟩
  · obtain ⟨s, _, O, j, o, a, b, c, i⟩ := all.small
    have c : j * δ ≤ ε := by linarith
    exact ⟨s, _, O, j, j, o, a, fun i => by grw [b, z1, ← eq]; nlinarith [show 0 < σ * σ ^ n by positivity], by simpa [d0], by simpa [d0], i⟩
  · obtain ⟨_, _, x⟩ := h.piece
    have x := (Samp.HasRank.of_forall (w := 𝓢.w) x.rank_eq).map red
    have near := near_mul_right near (Q.plain (pair (members ω (δ, r)) i j))
    have r₀ := near_rank near
    have near := near_fibre near (κ * (i * δ) * (j * δ))
    have flat := flat i j a b
    dsimp only at flat ⊢
    grw [mul_right_comm M, Samp.map_mul, x.mean_mul, mul_comm _ (N.map red), x.le.deficit_mul_le, ← mul_assoc (ε * κ), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (N.mean_rank_nonneg _)
    simp only [Samp.deficit, Samp.rank_map, r₀, zero_mul, mul_zero] at flat near ⊢
    nlinarith [mul_nonneg this.le ((M * Q.plain (pair (members ω (δ, r)) i j)).mean_rank_nonneg 𝓢.w)]
  · obtain ⟨_, l, near⟩ := all.lattice
    have near := near_mul_right (near_mul_right near (Q.plain (turned ω (δ, r) q.2.1 q.2.2))) (Q.plain q.1)
    grw [near.symm.hull_le, ← near_rank near, mul_zero, add_zero]
    have l := (l.mul (Q.isLattice_plain _ (turned ω (δ, r) q.2.1 q.2.2))).mul (Q.isLattice_plain _ q.1)
    simp only [← sysOver_mul] at l
    have u := base.upper (a := fun _ => ε) (Finset.mem_union_right _ (Finset.mem_image₂_of_mem mem i))
      ((tilt.over.mul h.over).mul ((S.over_prod _).mul (S.over_prod _))) (fun _ => by linarith) p
    rw [l.hull_sysOver F.generic ((all.over.mul (S.over_prod _)).mul (S.over_prod _)), (l.hasRank F.generic).mean_eq, mul_comm]
    grw [m.2, div_le_iff₀ this] at u
    simp only [Weight.IsMean.mass_eq, one_mul, rank_sysOver]
    exact mul_le_mul_of_nonneg_right (by simpa only [mul_assoc] using! u) (Sys.rank_nonneg _)

theorem exists_seeds {P : Seed 𝓢 → Prop} (F : 𝓢.Fits Q) (B : Q.Poised 𝓢.w) (h : ∀ᶠ x in seeds 𝓢, P x) (n : ℕ) (ω) : ∀ᶠ p in late,
    ∃ x y z : Seed 𝓢, (x.p = p ∧ x.ω = ω) ∧ P x ∧ P y ∧ P z ∧ (y.p = x.p ∧ y.ω = x.ω) ∧ (z.p = x.p ∧ z.ω = x.ω) ∧ z.κ = x.κ ∧ z.M = x.M * y.M ^ n := by
  obtain ⟨ε, h, e⟩ := ((eventually_good F h ω).and self_mem_nhdsWithin).exists
  obtain ⟨σ, s, k⟩ := exists_good F B e n ω
  obtain ⟨𝓛, h⟩ := (h σ s).exists
  filter_upwards [h, k] with p h k
  obtain ⟨_, _, _, _, x, y, z⟩ := k 𝓛
  exact ⟨x.seed, y.seed, z.seed, ⟨rfl, rfl⟩, h _ rfl rfl x, h _ rfl rfl y, h _ rfl rfl z, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩

theorem seeds_neBot (F : 𝓢.Fits Q) (B : Q.Poised 𝓢.w) : (seeds 𝓢).NeBot :=
  ⟨fun h => by simpa using (exists_seeds F B (eventually_false_iff_eq_bot.2 h) 0 0).exists⟩

end RankTwoForms.Leaf.Near
