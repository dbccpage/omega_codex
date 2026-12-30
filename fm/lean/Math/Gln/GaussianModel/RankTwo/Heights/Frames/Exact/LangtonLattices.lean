import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.GroundFieldBases
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.YomdinInequality
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Pieces
import Gln.GaussianModel.RankTwo.Points.Values.ValuedExtension

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField Set Exact
open Points.Balance (fibreHull eventually_small)

variable {δ r : ℝ} {u : MainLog} {c ε ζ Λ : ℝ}

@[simp] theorem pairAt_fst (d : 0 < δ) : (pairAt δ r u).1.scale 0 = δ * u.1.exp := by simp [pairAt, ratio, d, u.1.exp_pos]

@[simp] theorem pairAt_snd (d : 0 < δ) : (pairAt δ r u).2.scale 1 = δ := by simp [pairAt, ratio, d]

theorem pairAt_eq (d : 0 < δ) (p : 0 < r) : pairAt δ r u = ((skew (δ * u.1.exp) (r * u.1.exp)).turn (u.2, 0), (skew δ (r * (-u.1).exp)).mirror.turn (u.2, 0)) := by
  ext : 2 <;> simp [pairAt, ratio, skew, Member.turn, mul_div_mul_right, funext_iff, Fin.forall_fin_two, Leg.ext_iff, Prod.ext_iff, Real.log_mul, Real.log_div, d.ne', p.ne']; ring

theorem eventually_skewParameterFilter {P : ℝ × ℝ → Prop} (h : ∀ᶠ p in skewParameterFilter, P p) (c : ℝ) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∀ u : MainLog, ‖u‖ ≤ c → P (δ * u.1.exp, r * u.1.exp) ∧ P (δ, r * (-u.1).exp) := by
  obtain ⟨a, (p : 0 < a), h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (eventually_bind.1 h)
  filter_upwards [small (c := a / c.exp)] with δ ⟨d, l⟩
  obtain ⟨U, m, V, v, h⟩ := mem_prod_iff.1 <| (isCompact_Icc (a := δ * (-c).exp) (b := δ * c.exp)).mem_nhdsSet_prod_of_forall (s := {p | P p})
    fun x m => h ⟨m.1.trans_lt' (by positivity), m.2.trans ((le_div_iff₀ c.exp_pos).1 l)⟩
  obtain ⟨b, v⟩ := mem_atTop_sets.1 v
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (b / (-c).exp)] with r r0 r1 u le
  have k {u t : ℝ} (x : |u| ≤ c) (y : |t| ≤ c) : P (δ * u.exp, r * t.exp) := @h (_, _) ⟨subset_of_mem_nhdsSet m
    ⟨by grw [(abs_le.1 x).1], by dsimp; grw [(abs_le.1 x).2]⟩, v _ (by dsimp; grw [← (abs_le.1 y).1, ← r1]; simp)⟩
  replace le := (MainLog.norm_le_iff.1 le).1
  exact ⟨k le le, by simpa using @k 0 (-u.1) (by simpa using (abs_nonneg u.1).trans le) (by simpa)⟩

theorem Exact.carves {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} [w.IsMean] {G : Grids K w} {X V : Samp K P} {a b e s x v ξ : ℝ}
    (bound : G.RowBound X b) (fills : G.FillsRow V (a * e) (2 * ξ) ξ) (rank : ∀ z, X.rank z = x) (block : ∀ z, V.rank z = v) (size : V.size = 1)
    (le : b ≤ s * e) (l : 2 * ξ ≤ ζ ^ 2 * (a * e)) (z : ζ ≤ 1 / 2) (a0 : 0 < a) (x0 : 0 < x := by positivity) (v0 : 0 < v := by positivity)
    (e0 : 0 < e := by positivity) (s0 : 0 ≤ s := by positivity) (z0 : 0 < ζ := by positivity) : DegreeLeBlockDegree w X V (s / a) ζ := by
  refine ⟨by simpa [w.congr rank], ⟨v, v0, block⟩, ?_⟩
  rw [← mul_div_mul_right s a e0.ne']
  have := w.nonneg X.rank_nonneg
  have bound : G.RowBound X (s * e) := fun Θ p η q => (bound Θ p η q).mono fun _ h r => by grw [h r, le]
  exact bound.often.wears (x := x) (.of_forall rank) fills size l (by nlinarith [mul_pos z0 (mul_pos a0 e0)]) z

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝓢 : Surface ℋ.K ℋ.Q.P}
  {X O : Sys Ω} {Z : Samp ℋ.K ℋ.Q.P} {M : Space ℋ.K ℋ.Q.P} {x : Stage Ω} {s : Multiset Member}

namespace Huge

theorem plain_eq (s) : ℋ.plain u s = ℋ.Q.plain (s.map (· * ratio u)) := by simp only [Sample.plain, Multiset.map_map]; rfl

theorem plain_blocks (m k) : ℋ.plain u (blocks δ r m k) = ℋ.Q.plain (pair (pairAt δ r u) m k) := by
  simp only [plain_eq, blocks, Multiset.map_add, Multiset.map_replicate]; rfl

theorem Values.act {X : Ω.Sub Unit} {B v} (b : ℋ.Values u (fn S j X) B) (m : v ∈ ℋ.means) :
    ℋ.Q.Values v (fnOver S ((ℋ.emb 0).comp j) (S.act (ratio u) X)) B := by
  have g : ℋ.Q.IsGeneric v := by obtain rfl | rfl := m; exacts [ℋ.Q.generic, ℋ.generic]
  refine (g.values_twist (.act S (ratio u))).1 ?_
  convert (map_fnOver (f := j) (ℋ.emb u) X ▸ b.of_mem m : Tracks ..) using 1 <;> simp only [ℋ.emb_comp u, Symmetry.act_member]

theorem Fits.piece (F : ℋ.Fits 𝓢) (h : ℋ.Reduces u ((fn S j).sysMap O) Z) (p : IsPieceOf S.const O (S.prod s)) (o : 0 < O.rank) (k : ∀ z, Z.rank z = O.rank) :
    𝓢.Piece (Q := ℋ.Q.toSample) (s.map (· * ratio u)) (O.rank / (1 / 2) ^ s.card) Z := by
  refine ⟨?_, by positivity, by simp [k]⟩
  obtain ⟨C', C, N, A, c', c, l, -, e, rfl⟩ := p
  obtain rfl : N = ⊤ := eq_of_le_of_rk_le le_top (by simpa using (congrArg Sys.size e).ge)
  rw [SitedFieldEmbedding.sysMap_sys, show fn S j C = _ from fnOver_const S j c, reduces_iff] at h
  obtain ⟨B, b, rfl⟩ := h
  have := b.hasLim
  have b : ℋ.Values u (fn S j (C ⊓ (A ⊔ C'))) fun z => ℋ.emb u (j (S.const.toLin C)) ⊓ B z := by
    rw [Hom.map_inf, show fn S j C = _ from fnOver_const S j c]; exact .inf (.const _) b
  rw [← sampled_inf_kernel]; rw [ℋ.emb_act u c] at b ⊢
  exact .of_values (X := S.act (ratio u) A) (C' := S.act (ratio u) C') F.fits.generic F.fits.gauss (by simpa using congrArg (S.act (ratio u)).sysMap e)
    (S.const_act _ c) (S.const_act _ c') ((S.act _).mono l) (by simpa only [Hom.map_inf, Hom.map_sup] using b.act (.inl F.w_eq))
    (by simpa only [Hom.map_inf, Hom.map_sup] using b.act (.inr F.g_eq))

theorem Fits.eventually_small (F : ℋ.Fits 𝓢) (c : ℝ) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] 0, ∀ σ > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∀ {O κ u Z},
    S.Completes (skew δ r) (skew δ r).mirror σ η O κ → ‖u‖ ≤ c → ℋ.Reduces u ((fn S j).sysMap O) Z → (∀ z, Z.rank z = O.rank) →
      ∀ (n : ℕ) M, n * δ ≤ η → (Z * ℋ.plain u (blocks δ r n n)).Iso M → 𝓢.Slight (Q := ℋ.Q.toSample) (pairAt δ r u) ε M := by
  obtain ⟨a, p, h⟩ := F.fits.slight_turn e
  filter_upwards [small p, small (c := a / c.exp)] with η ⟨e0, e1⟩ ⟨_, e2⟩ σ s0
  rw [le_div_iff₀ c.exp_pos] at e2
  obtain ⟨U, m, h⟩ := mem_prod_self_iff.1 (eventually_map.1 (h σ s0))
  filter_upwards [eventually_skewParameterFilter (P := (· ∈ U)) m c, small one_pos] with δ k ⟨d, _⟩
  filter_upwards [k, eventually_gt_atTop 0] with r k r0 O κ u Z ⟨o, _, ⟨s, p, l, deg⟩, _⟩ le z rank n M n1 iso
  have u1 := (MainLog.bounds le).2
  have h := @h (_, _) ⟨(k u le).1, (k u le).2⟩ (u.2, 0) M
  simp only [← pairAt_eq d r0] at h
  refine h ⟨_, _, _, n, n, F.piece z p o.pos rank, by rwa [le_div_iff₀ (by positivity), ← S.rank_prod], fun i => ?_, ?_, ?_, plain_blocks (ℋ := ℋ) .. ▸ iso⟩
  · grw [Member.degree_mul, mul_le_mul_of_nonneg_right (show Member.degree s i ≤ _ from deg i) ((ratio u).pos i).le, mul_assoc]
    gcongr; fin_cases i
    · simpa [ratio, u.1.exp_pos] using show η * u.1.exp ≤ a by grw [u1, e2]
    · simpa [ratio]
  · grw [pairAt_fst d, ← mul_assoc, n1, u1, e2]
  · grw [pairAt_snd d, n1, e1]

theorem Fits.eventually_slight (F : ℋ.Fits 𝓢) (c : ℝ) (e : 0 < ε) :
    ∀ᶠ x in stages S, ∀ u M, ‖u‖ ≤ c → ℋ.IsSeed x u M → 𝓢.Slight (Q := ℋ.Q.toSample) (pairAt x.δ x.r u) ε M.toSample₂ := by
  obtain ⟨η, h, p, -⟩ := ((F.eventually_small c e).and (small one_pos)).exists
  refine of_completes <| (small p).mono fun w l => ⟨η, p, fun σ s => ?_⟩
  filter_upwards [h σ s, small one_pos] with δ h d
  filter_upwards [h] with r h ε O κ _ _ k u M le ⟨_, ⟨Z, z, rank, iso⟩, _⟩
  exact h k le z rank _ _ ((Stage.n_le (x := ⟨w, ε, δ, r, κ, O⟩) l.1 d.1).trans l.2) iso

theorem IsSeed.piece (h : ℋ.IsSeed x u M) (F : ℋ.Fits 𝓢) (v : x.Valid S) : ∃ s σ, 𝓢.Piece (Q := ℋ.Q.toSample) s σ M.toSample₂ :=
  have ⟨⟨_, z, rank, iso⟩, _, p⟩ := And.intro h.iso v.piece
  ⟨_, _, ((F.piece z p v.over.pos rank).mul (.plain _ _)).iso (plain_eq (ℋ := ℋ) _ ▸ iso)⟩

theorem IsSeed.isLattice (h : ℋ.IsSeed x u M) (s) : ℋ.IsLattice u ((fn S j).sysMap (x.base S * S.prod s)) (M.toSample₂ * ℋ.plain u s) := by
  rw [map_mul, sysMap_prod]; exact h.lattice.mul (ℋ.isLattice_plain u s)

theorem IsLattice.hull_sysMap {v} (h : ℋ.IsLattice u ((fn S j).sysMap X) Z) (m : v ∈ ℋ.means) (o : X.Over S.const ⊤) (l : 0 ≤ Λ) :
    Z.hull v Λ = X.hull S.const Λ * ℋ.Q.w Z.rank := by
  have e : (Fun.map (ℋ.emb u)).sysMap ((fn S j).sysMap X) = sysOver S ((ℋ.emb u).comp j) X := map_sysOver (f := j) _ X
  have k := h.of_mem m
  rw [e] at k
  rw [k.hull_sysOver (ℋ.generic_of_mem m u) o l, h.mean_rank ℋ.w_mem, SitedFieldEmbedding.rank_sysMap, mul_comm]

theorem Fits.eventually_carves (F : ℋ.Fits 𝓢) (c R : ℝ) {a w : ℝ} (a0 : 0 < a) (w0 : 0 < w) (z0 : 0 < ζ) (z1 : ζ ≤ 1 / 2) : ∀ᶠ η in 𝓝[>] 0, ∀ σ > 0,
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ r in atTop, ∀ {O κ ε u M}, S.Completes (skew δ r) (skew δ r).mirror σ η O κ → ‖u‖ ≤ c → ℋ.IsSeed ⟨w, ε, δ, r, κ, O⟩ u M →
      ∀ m k : ℕ, m * δ ∈ Icc a R → k * δ ∈ Icc a R → DegreeLeBlockDegree ℋ.Q.w M.toSample₂ (ℋ.Q.member (pairAt δ r u).1 ^ m) ((w + ζ) / (m * δ)) ζ ∧
        DegreeLeBlockDegree ℋ.Q.w (M.toSample₂ * ℋ.Q.member (pairAt δ r u).1 ^ m) (ℋ.Q.member (pairAt δ r u).2 ^ k) ((w + ζ) / (k * δ)) ζ := by
  obtain ⟨ξ, ⟨x0, x1⟩, ⟨-, x2⟩, x3⟩ := ((small (c := ζ * (-c).exp)).and <| (small (c := ζ ^ 2 * (a * (-c).exp) / 2)).and <|
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop ((w + R) * c.exp)).exists
  filter_upwards [F.eventually_small c x0, small one_pos] with η h e σ s0
  filter_upwards [h σ s0, small one_pos, eventually_skewParameterFilter (F.fits.fillsRow_turn (R * c.exp) ξ x0) c] with δ h ⟨d, _⟩ fill
  filter_upwards [h, fill, eventually_gt_atTop 0] with r h fill r0 O κ ε u M comp le ⟨⟨valid, _⟩, ⟨Z, z, rank, iso⟩, _⟩ m k ⟨m0, m1⟩ ⟨k0, k1⟩
  have n1 := Stage.n_le (x := ⟨w, ε, δ, r, κ, O⟩) w0 d
  generalize Stage.n (Ω := Ω) _ = n at n1 iso
  dsimp only at n1 iso
  have ⟨u0, u1⟩ := MainLog.bounds le
  have R0 : 0 < R := by linarith
  have c0 : 1 ≤ c.exp := Real.one_le_exp (by linarith)
  have c1 : (-c).exp ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ob (m : ℕ) (l : m * δ ≤ R) := (h comp le z rank 0 Z (by simpa using e.1.le) (by simpa [blocks] using Samp.Iso.refl Z)).obeys (j := n + m) (k := n)
    (by grw [pairAt_fst d, ← x3, ← l, ← n1, u1]; push_cast; linarith) (by grw [pairAt_snd d, ← x3, ← c0]; linarith) Z (by simp)
  rw [plain_blocks] at iso
  have rk (z) : M.toSample₂.rank z = M.rank := congrFun valid.rank_toSample z
  have := valid.rank_pos
  rw [← F.w_eq]
  constructor
  · refine carves (e := u.1.exp) (v := (1 / 2) ^ m) (ξ := ξ) ((ob 0 (by simpa using R0.le)).rows iso) ?_ rk (by simp) (by simp) ?_ ?_ z1 (a0.trans_le m0)
    · rw [pairAt_eq d r0, mul_assoc]; exact ((fill u le).1 (u.2, 0) m (by grw [← m1, ← u1, mul_assoc])).1
    · grw [pairAt_fst d, x1, u0, ← n1]; push_cast; linarith
    · grw [← m0, ← u0]; linarith
  · refine carves (e := 1) (v := (1 / 2) ^ k) (ξ := ξ) (x := M.rank * (1 / 2) ^ m) ((ob m m1).columns ?_) ?_ (by simp [rk]) (by simp) (by simp) ?_ ?_ z1
      (a0.trans_le k0)
    · convert iso.mul_right _ using 1; simp only [pair, Sample.plain_add, Sample.plain_replicate, pow_add]; ac_rfl
    · rw [pairAt_eq d r0, mul_one]; exact ((fill u le).2 (u.2, 0) k (by grw [← c0]; simpa)).2
    · grw [pairAt_snd d, x1, c1]; linarith
    · grw [← k0, ← c1]; linarith

theorem Fits.eventually_flat (F : ℋ.Fits 𝓢) (c R : ℝ) {a : ℝ} (a0 : 0 < a) (e : 0 < ε) : ∀ᶠ x in stages S, ∀ u M, ‖u‖ ≤ c → ℋ.IsSeed x u M →
    ∀ m k : ℕ, m * x.δ ∈ Icc a R → k * x.δ ∈ Icc a R →
      (1 - ε) * (k * x.δ * (m * x.δ)) ≤ fibreHull ℋ.Q.w (M.toSample₂ * ℋ.plain u (blocks x.δ x.r m k)) x.κ (k * x.δ * (m * x.δ)) := by
  apply of_completes
  filter_upwards [eventually_rectangle (K := ℋ.K) ℋ.Q.w a0 (show 0 < ε / 8 by positivity) R, small a0] with w H ⟨w0, w1⟩
  obtain ⟨ζ, H, z0, z1⟩ := (H.and (small one_half_pos)).exists
  obtain ⟨η, h, ⟨e0, e1⟩, e2⟩ := ((F.eventually_carves c R a0 w0 z0 z1).and <| (small (c := ζ / 3)).and <|
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop (2 * R + 2 * (R * R))).exists
  refine ⟨η, e0, fun σ s0 => ?_⟩
  filter_upwards [h σ s0, small (c := ζ / (6 * w))] with δ h ⟨d, d1⟩
  filter_upwards [h] with r h ε' O κ _ l comp u M le seed m k hm hk
  have k0 := comp.pos
  have ⟨⟨m0, m1⟩, b0, b1⟩ := And.intro hm hk
  have n1 := Stage.n_le (x := ⟨w, ε', δ, r, κ, O⟩) w0 d
  have n2 := Stage.le_n (x := ⟨w, ε', δ, r, κ, O⟩) d
  have lat := seed.isLattice; have flat := seed.flat
  simp only [Stage.base] at lat flat
  generalize Stage.n (Ω := Ω) _ = n at n1 n2 lat flat
  dsimp only at *
  have R0 : w ≤ R := by linarith
  have RR := mul_self_nonneg R
  have hull (m k : ℕ) {Λ} (a : m * δ ≤ R) (b : k * δ ≤ R) (p : 0 ≤ Λ) (q : Λ ≤ 2 * (R * R)) := abs_le.1 <| comp.hull (n + m) (n + k) (by simp [d]; linarith)
    (by simp [d]; linarith) Λ ⟨p, by linarith⟩
  have eq (m k) : M.toSample₂ * ℋ.plain u (blocks δ r m k) = M.toSample₂ * ℋ.Q.member (pairAt δ r u).1 ^ m * ℋ.Q.member (pairAt δ r u).2 ^ k := by
    simp only [plain_blocks, pair, Sample.plain_add, Sample.plain_replicate, mul_assoc]
  have high (k : ℕ) {Λ} (b : k * δ ≤ R) (p : 0 ≤ Λ) (q : Λ ≤ 2 * (R * R)) :
      fibreHull ℋ.Q.w (M.toSample₂ * ℋ.plain u (blocks δ r m k)) κ Λ ≤ (w + m * δ) * (w + k * δ) + ζ := by
    have o := (comp.over.mul (S.over_prod (blocks δ r n n))).mul (S.over_prod (blocks δ r m k))
    have pos := ((lat (blocks δ r m k)).mean_rank ℋ.w_mem).trans (SitedFieldEmbedding.rank_sysMap _) ▸ o.pos
    have := sub_le_iff_le_add'.1 (hull m k m1 b p q).2
    simp only [S.prod_add, S.prod_replicate, pow_add, Member.mirror_of, Member.of_zero d, Member.of_one d, Nat.cast_add, add_mul (n : ℝ)] at this
    grw [min_le_left, n1, n1, e1] at this
    grw [fibreHull, Samp.hull_map_le, (lat _).hull_sysMap ℋ.w_mem o (by positivity), mul_div_mul_right _ _ pos.ne']
    refine le_trans (le_of_eq ?_) (this.trans (by linarith))
    simp only [blocks, S.prod_add, S.prod_replicate, Member.mirror_of]; congr 2; ac_rfl
  rw [eq, ← mul_div_cancel₀ ε (show (8 : ℝ) ≠ 0 by simp)]
  refine H (h comp le seed m k hm hk).1 (h comp le seed m k hm hk).2 hm hk k0 ?_ ?_ (eq m k ▸ high k (Λ := 2 * (k * δ * (m * δ))) b1 (by positivity) (by gcongr; linarith))
  · have := (hull 0 0 (Λ := w * w) (by simp; linarith) (by simp; linarith) (by positivity) (by nlinarith only [R0, w0])).1
    have pos := seed.valid.rank_pos
    have _ := ℋ.Q.w.nonneg M.toSample₂.rank_nonneg
    simp only [add_zero, Member.mirror_of, Member.of_zero d, Member.of_one d] at this
    rw [min_eq_left (by gcongr)] at this
    grw [fibreHull, ← flat, seed.lattice.mean_rank ℋ.w_mem, ← seed.rank_eq, mul_div_mul_right _ _ pos.ne', sub_div, mul_div_cancel_right₀ _ k0.ne']
    rw [le_div_iff₀ (by positivity)] at d1
    simp only [blocks, Member.mirror_of]
    nlinarith only [this, d1, n1, n2, l, e1, w0, sq_nonneg (w - n * δ)]
  · simpa [eq] using high 0 (Λ := 2 * (m * δ * w)) (by simp; linarith) (by positivity) (by gcongr; linarith)

variable [Complete E] [IsRich E]

theorem _root_.RankTwoForms.Heights.over_sysMap (o : X.Over S.const ⊤) : ((fn S j).sysMap X).Over (surface S j).const (surface S j).field :=
  (exists_change S j).elim fun e k => (show e.sys X = (fn S j).sysMap X from congrArg₂ sys (k _) (k _)) ▸ e.over_sys o

theorem Fits.exists_isSeed (F : ℋ.Fits 𝓢) (v : x.Valid S) (u) {T : Set Site} (t : T.Countable) : ∃ M, ℋ.IsSeed x u M ∧ Disjoint T M.sites := by
  obtain ⟨Z, n, -, z⟩ := ℋ.exists_holds u (over_sysMap v.over) t
  have rank (z) : Z.toSample₂.rank z = x.O.rank := by rw [n.valid.rank_toSample, n.rank_eq, SitedFieldEmbedding.rank_sysMap]
  have red := z.mul (ℋ.reduces_plain u (blocks x.δ x.r x.n x.n))
  rw [← sysMap_prod, ← map_mul, ← Stage.base] at red
  have ⟨N, A, B, b, _, eq⟩ := red
  have := b.hasLim
  obtain ⟨Y, i, h⟩ := ((ℋ.generic_points u).smallLosses b.points).exists_flat (ℋ.emb u N) (mul_pos (mul_pos v.ε v.κ) v.over_base.pos)
  obtain ⟨M, m, d, e, rfl⟩ := Space.exists_off (X := Y) (r := (x.base S).rank) (fun z => by
    rw [← i.rank_eq, eq]; simp [rank, Stage.base, S.rank_prod]) v.over_base.pos t
  have l := mul_nonneg (mul_self_nonneg x.w) v.κ.le
  refine ⟨M, ⟨⟨m, _, red, eq ▸ i⟩, ⟨_, z, rank, eq ▸ i⟩, ((h _ l).2 ?_).trans_eq' ?_⟩, d⟩
  · exact Sample.Steady.allSteady (Q := ℋ.sample u) (fun _ _ p m => F.steady p (m · * ratio u)) b.points
  · rw [← Samp.hull_sampled _ _ _ l, eq, red.isLattice.hull_sysMap ℋ.w_mem v.over_base l, red.isLattice.mean_rank ℋ.w_mem, SitedFieldEmbedding.rank_sysMap, e]; ring

end Huge
end RankTwoForms.Heights
