import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.GenericThickness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.DisjointDivisorInvertible
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BandOfCovers

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix NearSectionPair
open Grand.Limit (Divisors)
local notation "I" => ℕ × ℕ × ℕ
local notation "Cvx" => Grand.Limit.IsConvex
variable {K F : Type} [OpField K] [OpField F] {B : Ground} {A : B.Tame tripleUltrafilter} {ε : ℝ}

def IsDeep [Consts K F] (S : Twin K F) (Φ : Up F →+* UltraPower B.E tripleUltrafilter) : Prop := ∀ ε > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (m : ℕ) (n : ℚ), 0 < n → n ≤ t * (m + 1) →
  ∀ z, S.IsSample (n, n) z → ∃ a : B.seqs I, Φ z = UltraPower.mk tripleUltrafilter a.1 ∧ ‖z‖ ≤ B.rank tripleUltrafilter m a + ε

open GaussianFoundations.Galois Powers FormsAsCovers.Near Closed Maass FormsAsCovers.Near.Diagonal in
theorem ClosureSquareData.CompositumEmbedding.isDeep {L : Lin} [World L] [Arith L] {i : Op (Far.Const L) →ₒ K} {M : ClosureSquareData i} {C : CoverField L} [Closed.IsCover C] [Consts K F] [Serves K F]
    {c : Change (Op C.sqConsts.lin) (Op C.Sq) K F} (E : M.CompositumEmbedding c) {𝓣 : C.Two} {Y} {B : Diagonal.Base 𝓣 Y} (Λ : (thin c B).Layout) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G) {rows shared} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (J) :
    IsDeep (B := M.ground z count apart) Λ.twin (limHom (placed E.ψ J)) := fun ε p => by
  obtain ⟨γ, pos, g⟩ := exists_between (lt_min one_pos (show 0 < ε / 170 by positivity))
  rw [lt_min_iff] at g
  filter_upwards [Ioo_mem_nhdsGT (div_pos (mul_pos (show 0 < γ ^ 2 * γ / 6 by positivity) (scale_pos (L := L))) (max E.s E.t).exp_pos)] with t le m n n0 low x s
  obtain ⟨a, e, mem, small⟩ := E.exists_terms z count apart Λ J s
  have T0 : 0 < γ * (m + 1) := by positivity
  refine ⟨⟨a, (Ground.mem_seqs _).2 mem⟩, e, ((norm_hom _ x).symm.trans (congrArg norm e)).trans_le <| le_of_tendsto_of_tendsto (UltraPower.tendsto_rank tripleUltrafilter a)
    ((tendsto_depth (B := M.ground z count apart) m a).add_const ε) ((small n0 le_rfl T0 ⟨pos, g.1⟩ ((div_lt_iff₀ scale_pos).2 (by
      grw [low]; linarith [mul_pos le.1 (max E.s E.t).exp_pos, mul_lt_mul_of_pos_right ((lt_div_iff₀ (Real.exp_pos _)).1 le.2) (Nat.cast_add_one_pos m)]))).mono fun q k => ?_)⟩
  refine le_trans (M.hosts.norm_le z T0 (by positivity) ⟨_, mem q⟩ k m) (le_trans ?_ (add_le_add ((M.hosts.banded z).ground_depth count apart m ⟨_, mem q⟩).ge le_rfl))
  rw [add_assoc]; exact add_le_add le_rfl (by linarith [show 2 * (γ * (m + 1)) / (m + 1) = 2 * γ by field])

theorem Link.exists_folded [Consts K F] [Serves K F] {S : Twin K F} (N : Link A S) {k : ℕ} [NeZero k] (Z : Matrix (Fin k) (Fin k) N.ring) :
    ∃ (V : Matrix _ _ N.ring) (y : N.ring), V * V = 1 ∧ V * Z * V = diagonal (fun _ => y) ∧ ∀ v, (∀ i j, S.IsSample v (Z i j)) → S.IsSample v y := by
  have const (c) : emb (Up K) (Up F) c ∈ N.ring := N.mem_ring.2 (N.isLocal (N.order.const _))
  obtain ⟨W, w, sq, e⟩ := exists_fold (Up K) (Z.map N.ring.subtype)
  refine ⟨.of fun i j => ⟨_, const (W i j)⟩, ⟨∑ p : Fin k × Fin k, Z p.1 p.2 * emb _ (Up F) (w p), sum_mem fun _ _ => mul_mem (Subtype.prop _) (const _)⟩,
    Matrix.map_injective N.ring.subtype_injective ?_, Matrix.map_injective N.ring.subtype_injective ?_, fun v all => Pads.IsSample.comb (fun p : Fin k × Fin k => all p.1 p.2) w⟩
  · beta_reduce; rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (_root_.map_one _)]; exact sq
  · beta_reduce; rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _)]; exact e

theorem IsDeep.matrix [Consts K F] [Serves K F] {S : Twin K F} {N : Link A S} (h : IsDeep S N.Φ) (c : B.Cell tripleUltrafilter) (k : ℕ) (p : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0,
    ∀ (m : ℕ) (n : ℚ), 0 < n → n ≤ t * (m + 1) → ∀ z : Matrix (Fin k) (Fin k) (Up F), (∀ a b, S.IsSample (n, n) (z a b)) → k - t ≤ Mx.rk z → k - ε ≤ Mx.rk (N.on c m z) := by
  obtain ⟨r, below⟩ := c.below
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt p ((k + 1) * |r|)
  filter_upwards [h δ pos, Ioc_mem_nhdsGT pos] with t narrow le m n n0 low z all large
  obtain rfl | _ := eq_zero_or_neZero k
  · exact le_trans (by simpa using p.le) (Mx.rk_nonneg _)
  obtain ⟨V, y, sq, x, s⟩ := N.exists_folded (.of fun i j => ⟨_, N.mem_ring.2 (N.sample (all i j)).1⟩)
  obtain ⟨a, eq, deep⟩ := narrow m n n0 low y (s _ all)
  replace large : k - t ≤ k * ‖y.1‖ := large.trans ((rk_folded N.ring.subtype sq x).trans (by simp)).le
  refine le_trans ?_ ((rk_folded (N.hom c m) sq x).trans (congrArg (_ * ‖·‖) ((congrArg (c.loc m) eq).trans (N.splits.loc_mk a)))).ge
  rw [Fintype.card_fin]
  have b := (below m a).2.trans (mul_le_mul (le_abs_self r) (sub_le_sub_left (sub_le_iff_le_add.2 deep) 1) (sub_nonneg.2 (rank_le_one' m a.1)) (abs_nonneg r))
  linarith only [small, mul_le_mul_of_nonneg_left b k.cast_nonneg, mul_le_mul_of_nonneg_left large (abs_nonneg r), mul_le_mul_of_nonneg_left le.2 (abs_nonneg r)]

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] [Serves Y.C F] {a b : Deg H} {S : Exchange Y.C F} {T : NearSectionPair H S}
local notation "𝐡" => Tests.Space.polar H

open Link in
theorem IsDeep.exists_onto {M : Y.Mod H} (L : Flat fun _ => M) {N : Link A S.toTwin} (h : IsDeep S.toTwin N.Φ) (c : B.Cell tripleUltrafilter) (r) (p : 0 < ε) : ∃ t > (0 : ℝ),
    ∀ {a b k l} (U : T.Frame L N.order a k) (V : T.Frame L N.order b l) (f : T.Maps M a b) (m : ℕ) (n : ℚ), l ≤ r → 0 < n → n ≤ t * m →
      Rk ⊤ (f.lim L (n, n)).range ≤ .ofReal (t / 2 * area (n, n)) → Mx.rk V.P ≤ Mx.rk (N.on c m (NearSectionPair.mat U V f)) + ε := by
  obtain ⟨t, (z : 0 < t), narrow⟩ := (eventually_mem_nhdsWithin.and ((Set.finite_Iic r).eventually_all.2 fun l _ => h.matrix c l (half_pos p))).exists
  refine ⟨t, z, fun {a b k l} U V f m n le pos low onto => ?_⟩
  have ar : 0 < area (n, n) := by rw [area_diag (mod_cast pos.le)]; positivity
  have step {α : Type} [Fintype α] {y : Matrix (Fin l) (Fin l) (Up F)} {z : Matrix (Fin l) α (Up F)} (a : N.Local y) (b : N.Local z) (f : S.Frac (n, n) t y z) :
      Mx.rk (N.on c m y) ≤ Mx.rk (N.on c m z) + ε / 2 := by
    obtain ⟨q, p, i, j, e, large⟩ := f
    have := Mx.rk_sylvester (N.on c m y) (N.on c m q)
    rw [← on_mul c m a fun _ _ => N.mem_ring.2 (N.sample (i ..)).1, e, on_mul c m b fun _ _ => N.mem_ring.2 (N.sample (j ..)).1, Fintype.card_fin] at this
    linarith [Mx.rk_mul_le_left (N.on c m z) (N.on c m p), narrow l le m n pos (by linarith) q i (by simpa using large)]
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

namespace Sites

section
variable {M : Y.Mod H} {L : Flat fun _ => M} {N : Sites T A} {n : Deg H → ℕ} {o : Deg H} (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (n a)) (c : B.Cell tripleUltrafilter)

theorem on_one (m) (k : Cvx a.1) : Mx.rk ((inner R).on c m a a 1) = Mx.rk (R a k).P := size_eq c m R k

theorem rk_eq {m} (j : Joins a b (1 : I → Y.Ring)) {w : Matrix (Fin ((inner R).n a)) (Fin ((inner R).n b)) (Op (c.Λ m).L)}
    (x : w * (inner R).on c m a b 1 = (inner R).on c m a a 1) (y : (inner R).on c m a b 1 * w = (inner R).on c m b b 1) :
    Mx.rk (R a j.1).P = Mx.rk (R b j.2).P := by
  have p := (rk_trans c m R (.one j.1) j).1; have q := (rk_trans c m R j (.one j.2)).2.1
  simp only [mul_one] at p q
  rw [← on_one R c m, ← on_one R c m]; exact le_antisymm ((x ▸ Mx.rk_mul_le_right w _).trans q) ((y ▸ Mx.rk_mul_le_left _ w).trans p)

include c in
theorem rk_base (p : Cvx a.1) (q : Cvx b.1) (k : ℕ) (e : b = a + k • T.deg 1) : Mx.rk (R a p).P = Mx.rk (R b q).P := by
  rw [show k • T.deg 1 = T.deg (k, k) by rw [← map_nsmul]; congr 1; ext <;> simp] at e
  have j : Joins a b (1 : I → Y.Ring) := ⟨p, q, fun _ => Y.all.one (by rw [e, add_sub_cancel_left]; exact T.nonneg (by simp [Prod.le_def]))⟩
  obtain ⟨w, x, y⟩ := exists_inverse R c 0 j (congrArg Subtype.val e).le
  exact rk_eq R c j x y

end

variable [NeZero d] {N : Sites T A} {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ} {o : Deg H} {R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (ν a)}

variable (R) in
structure IsBaseLattice : Prop where
  tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M)
  big : X.IsBig H
  pencils : T.HasPencils
  thick : (inner R).IsThick
  base : Cvx (o - T.deg 1).1
  few {a : Deg H} (k : Cvx a.1) : ν a ≤ ⌈Mx.rk (R a k).P⌉₊
  deep : IsDeep S.toTwin N.Φ
  flat : Generic.IsPencil Y.flat (T.deg ((1 : ℚ), 0)) ∧ Generic.IsPencil Y.flat (T.deg (0, (1 : ℚ)))

omit [NeZero d] in
theorem IsBaseLattice.cvx (h : IsBaseLattice R) : Cvx o.1 := by simpa using h.base.add (T.isConvex zero_le_one)

set_option maxHeartbeats 800000 in
theorem IsBaseLattice.eventually (bed : IsBaseLattice R) (c : B.Cell tripleUltrafilter) (ca : Cvx a.1) (p : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, k ≤ θ * m →
    ∀ b s, b = a + θ • 𝐡 + k • T.deg 1 → Joins a b s → IsUnit (Y.seq s) → Mx.rk ((inner R).on c m a a 1) ≤ Mx.rk ((inner R).on c m a b s) + ε := by
  obtain ⟨tidy, big, pencils, thick, base, count, deep, flat⟩ := bed
  have one := T.isConvex zero_le_one
  have pencil {v} (h : T.HasPencil v) (p : 0 ≤ v) : Generic.IsPencil Y (T.deg v) := let ⟨x, δ, _, k, _⟩ := h; ⟨T.isConvex p, x, δ, k⟩
  have hu := pencil (pencils one_pos).1 (by simp [Prod.le_def]); have hv := pencil (pencils one_pos).2 (by simp [Prod.le_def])
  have sum : T.deg ((1 : ℚ), 0) + T.deg (0, (1 : ℚ)) = T.deg 1 := by rw [← map_add]; congr 1; ext <;> simp
  generalize T.deg ((1 : ℚ), 0) = u, T.deg (0, (1 : ℚ)) = v at hu hv sum flat
  obtain ⟨ℓ, rank⟩ : ∃ ℓ : Deg H → ℝ, ∀ a k, Mx.rk (R a k).P = ℓ a := ⟨_, fun _ k => (size_eq c 0 R k).symm⟩
  replace p : 0 < ε / 4 := by positivity
  have scalar {a : Deg H} {x : ℝ} (k : Cvx a.1) (p : 0 < x) : ∃ z : I → Y.Ring, IsUnit (Y.seq z) ∧ (∀ s, z * s = s * z) ∧ ∀ b : Deg H, Cvx b.1 → Joins b (b + x • 𝐡) z :=
    let ⟨z, m, u, c⟩ := Free.exists_scalar Y (big.smul p).1
    ⟨fun _ => z, steady_apply (Y := Y) z ▸ u.map _, fun _ => funext fun _ => c _, fun b k => ⟨k, k.add (big.smul p).1, fun _ => by rwa [add_sub_cancel_left]⟩⟩
  have near {a : Deg H} (k : Cvx a.1) : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ |ℓ a - ℓ (a + x • 𝐡)| ≤ ε / 4 := by
    filter_upwards [self_mem_nhdsWithin, thick c a _ p] with x pos l
    obtain ⟨z, unit, -, j⟩ := scalar k pos
    replace j := j a k
    have x := (rk_trans c 0 R (.one k) j).1; have y := (rk_trans c 0 R j (.one j.2)).2.1
    specialize l 0 a _ z (.inl rfl) rfl j unit
    simp only [mul_one, one_mul, on_one R c 0 k, on_one R c 0 j.2, rk_one R k, rk_one R j.2, rank] at x y l
    exact ⟨pos, abs_le.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨t, t0, onto⟩ := deep.exists_onto (T := T) L c ⌈ℓ a + ε / 2⌉₊ p
  obtain ⟨δ, ⟨δ0, first⟩, inj, r, r0, slim⟩ := ((near ca).and ((thick c a _ p).and
    (Generic.eventually_corank_mul_unit_le (a := a + o) (ε := t / 8) hu hv tidy big (sum ▸ T.nonneg zero_le_one) flat (by rw [sum, add_sub_assoc]; exact ca.add base) (by positivity)))).exists
  obtain ⟨z, unit, comm, up⟩ := scalar ca δ0
  filter_upwards [near (up a ca).2, Ioo_mem_nhdsGT r0, Ioo_mem_nhdsGT (show 0 < r * t / 2 by positivity)] with θ ⟨θ0, second⟩ narrow small
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop t0).eventually_ge_atTop 2] with m late k few b s eq j us
  have cv : Cvx (θ • 𝐡 + k • T.deg 1).1 := (big.smul θ0).1.add ((convex P).Convex.nsmul_mem one k)
  obtain ⟨n, low, high⟩ : ∃ n : ℕ, n ≤ t * m ∧ t * m < n + 1 := ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have n1 : (1 : ℝ) < n := by linarith
  have i : Joins (a + δ • 𝐡) (b + δ • 𝐡) s := ⟨(up a ca).2, (up b j.2).2, by rw [add_sub_add_right_eq_sub]; exact j.3⟩
  have f := i.isFree T o
  have same : ℓ (a + δ • 𝐡 + θ • 𝐡) = ℓ (b + δ • 𝐡) := by
    rw [← rank _ (i.1.add (big.smul θ0).1), ← rank _ i.2]; exact rk_base R c _ _ k (by rw [eq]; abel)
  specialize onto (R _ i.1).1.1 (R _ i.2).1.1 (f.maps E.M) m n ((count i.2).trans (Nat.ceil_mono (by rw [rank]; linarith [(abs_le.1 first).1, (abs_le.1 second).1])))
    (mod_cast (one_pos.trans n1 : (0 : ℝ) < n)) (mod_cast low) <| by
    have gap (x : Deg H) : b + δ • 𝐡 + x - (a + δ • 𝐡 + x) = θ • 𝐡 + k • T.deg 1 := by rw [eq]; abel
    have mem := Free.seq_mem f.mem (gap _ ▸ cv)
    have deg : T.deg ((n : ℚ), (n : ℚ)) = n • (u + v) := by rw [sum, ← map_nsmul]; congr 1; ext <;> simp
    rw [LinearMap.ext (Maps.lim_ofSeq L f.mem f.lies mem)]
    refine (Generic.flat_le L (fun q => Model.Over.mem_shift (f.mem q) _) (by rwa [add_sub_add_right_eq_sub, gap])
      (let ⟨g, e⟩ := exists_move_eq T.free s; by rw [e, seq_smul]; exact us.map (MulSemiringAction.toRingHom _ _ g)) (by positivity)
      (slim θ narrow n k (by grw [few, small.2]; nlinarith) _ _ (by rw [deg]; abel) (by rw [eq, sum]; abel))).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [area_diag (by positivity)]; push_cast; grw [show (n + 1 : ℝ) ≤ 2 * n by linarith]; linarith
  rw [← sec_eq _ _ f, ← rk_on R c m i, rank] at onto
  specialize inj m a _ z (.inl rfl) rfl (up a ca) unit
  have x := (rk_trans c m R (up a ca) i).2.2; have y := (rk_trans c m R j (up b j.2)).1
  simp only [Sites.size, comm, on_one R c m i.1, on_one R c m ca, rk_one R ca, rk_one R i.1, rank] at x y inj ⊢
  linarith [(abs_le.1 first).2, (abs_le.1 second).2]

end Sites
end FormsAsCovers.Summit.Prime.Yoneda
