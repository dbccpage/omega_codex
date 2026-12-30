import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.UnitCokernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.GermSpan

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Products Products.Rough Filter Topology
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat AreUniformlyThick)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {J : Site ↪ Site} {a b g Φ z z' : Deg H} {e ε : ℝ} {E : Y.Sheaf H}
  {L : Flat fun _ => E.M}

section
variable (x : IsLeg X z.1) (y : IsLeg X z'.1) (start : IsConvex a.1)
include x y start

theorem exists_area (E : Y.Sheaf H) : ∃ C ≥ 0, ∀ i j : ℕ, Model.dim E.M (a + (i • z + j • z')) ≤ C * ((i + 1) * (j + 1)) := by
  have := E.plain.space
  obtain ⟨A, B, C, D, eq⟩ := exists_affine E.regular x y start
  obtain ⟨k, z, a, b, c, d⟩ := ((eventually_ge_atTop 0).and <| (eventually_ge_atTop A).and <| (eventually_ge_atTop B).and <| (eventually_ge_atTop C).and (eventually_ge_atTop D)).exists
  exact ⟨k, z, fun i j => by grw [eq, a, b, c, d]; linarith⟩

theorem exists_grid {p q : ℝ} (p1 : 1 ≤ p) (q1 : 1 ≤ q) : ∃ i j : ℕ, letI b := a + (2 ^ i • z + 2 ^ j • z'); letI c := a + (p • z + q • z')
    IsConvex b.1 ∧ IsConvex (c - b).1 ∧ IsConvex (2 • b - c).1 ∧ 2 ^ i ≤ p ∧ 2 ^ j ≤ q := by
  obtain ⟨⟨i, l⟩, j, k⟩ := And.intro (exists_nat_pow_near p1 one_lt_two) (exists_nat_pow_near q1 one_lt_two)
  have legs {p q p' q' : ℝ} (l : p ≤ p') (k : q ≤ q') := Divisors.add_mem (Divisors.smul_mem (sub_nonneg.2 l) x.isConvex) (Divisors.smul_mem (sub_nonneg.2 k) y.isConvex)
  exact ⟨i, j, Divisors.add_mem start (Divisors.add_mem (x.nsmul _).isConvex (y.nsmul _).isConvex), Products.Lat.conv (legs l.1 k.1) (by ext; simp; ring),
    Products.Lat.conv (Divisors.add_mem start (legs l.2.le k.2.le)) (by ext; simp; ring), l.1, k.1⟩

variable (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => E.M) (big : X.IsBig H) (T : GradedSubmodules (moved J L))
include thick big

theorem eventually_grid (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝 0, ∀ i j : ℕ, letI b := a + (2 ^ i • z + 2 ^ j • z'); IsThin T b (θ • b) (ε * (2 ^ i * 2 ^ j)) := by
  have := E.plain.space
  obtain ⟨δ, δ0, C, bound⟩ := exists_coker_le thick big (a + (z + z')) (half_pos pos)
  have r : IsConvex (δ • Tests.Space.polar H).1 := Divisors.smul_mem δ0.le H.2
  obtain ⟨B, B0, area⟩ := exists_area x y r (Free.sheaf Y one_pos H)
  obtain ⟨κ, small, κ0, κ1⟩ := ((((by fun_prop : Continuous fun κ : ℝ => |C| * (1 - (1 - κ) ^ d) * B).tendsto 0).eventually_le_const (u := ε / 2)
    (by simpa)).filter_mono nhdsWithin_le_nhds |>.and (Ioo_mem_nhdsGT one_pos)).exists
  have inside : IsInside (κ • δ • Tests.Space.polar H) := ⟨_, mul_pos κ0 δ0, by rw [smul_smul, sub_self]; exact Grand.Limit.IsConvex.zero⟩
  generalize δ • Tests.Space.polar H = R at r bound area inside
  filter_upwards [inside.eventually (a + (z + z')), eventually_le_nhds κ0] with θ near le i j
  obtain ⟨⟨m, p⟩, n, q⟩ := And.intro (Nat.exists_eq_add_one.2 (Nat.two_pow_pos i)) (Nat.exists_eq_add_one.2 (Nat.two_pow_pos j))
  have fill := fills_grid E.regular x y start i j
  have c : IsConvex (m • z + n • z').1 := Divisors.add_mem (x.nsmul _).isConvex (y.nsmul _).isConvex
  replace area := ((Free.dim_module (a := R + (m • z + n • z')) (Divisors.add_mem r c)).trans (one_mul _)).ge.trans (area m n)
  rw [show (2 ^ i * 2 ^ j : ℝ) = (m + 1) * (n + 1) from mod_cast congrArg₂ (· * ·) p q]
  rw [p, q, show a + ((m + 1) • z + (n + 1) • z') = a + (z + z') + (m • z + n • z') by module] at fill ⊢
  generalize m • z + n • z' = V, a + (z + z') = b at c area fill near bound
  have k : IsConvex (R + V).1 := Divisors.add_mem r c
  refine IsThin.mono (g := κ • (R + V)) (fun s mem unit => (ex_mono le_rfl le_sup_left).trans ?_)
    (Products.Lat.conv (Divisors.add_mem near (Divisors.smul_mem (sub_nonneg.2 le) c)) (by ext; simp; ring))
  have rest : (R + (V - κ • (R + V))).1 = (1 - κ) • (R + V).1 := by ext; simp; ring
  replace bound := bound (f := V - κ • (R + V)) (g := κ • (R + V)) fill (rest ▸ Divisors.smul_mem (sub_nonneg.2 κ1.le) k) (Divisors.smul_mem κ0.le k) (by abel) (mover_mem J mem) (unit.map _)
  rw [rest, X.vol_smul k (sub_nonneg.2 κ1.le), sub_add_cancel, ← add_sub_assoc, ← one_sub_mul, ← mul_assoc C] at bound
  have ker := dim_ker_act_moved (g := κ • (R + V)) J L (Divisors.smul_mem κ0.le k) mem (b + V - κ • (R + V))
  have := sub_nonneg.2 (pow_le_one₀ (n := d) (sub_nonneg.2 κ1.le) (sub_le_self 1 κ0.le))
  have := Free.vol_nonneg X k
  rw [sub_add_cancel] at ker
  grw [le_abs_self C, area, ← mul_assoc _ B, small] at bound
  rw [ex_of_le le_top, dim_range_eq_sub_dim_ker, ker, dm_top_moved_eq_dim, dm_top_moved_eq_dim]; push_cast at bound; linarith

variable {T} (F : IsFree z z' T)
include F

theorem eventually_legs (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ p ≥ (1 : ℝ), ∀ q ≥ (1 : ℝ), letI b := a + (p • z + q • z'); IsThin T b (θ • b) (ε * (p * q)) := by
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt pos ((d + 1) ^ (2 * d + 1))
  filter_upwards [nhdsWithin_le_nhds (((continuous_mul_const (2 : ℝ)).tendsto' 0 0 (zero_mul _)).eventually (eventually_grid x y start thick big T η0)),
    self_mem_nhdsWithin] with θ h (o : 0 < θ) p p1 q q1
  obtain ⟨i, j, c, lo, hi, l, k⟩ := exists_grid x y start p1 q1
  exact ((F.isThin (h i j) c lo hi).mono (Products.Lat.conv (Divisors.smul_mem o.le hi) (by ext; simp; ring))).le (by rw [← mul_assoc]; gcongr)

end

section
variable (slant : Slant X Φ.1 z.1 z'.1 e) (e0 : 0 < e) (start : IsConvex a.1) (thick : AreUniformlyThick tripleUltrafilter.1 fun _ => E.M) (big : X.IsBig H) {T : GradedSubmodules (moved J L)}
  (F : IsFree z z' T)
include slant

theorem Slant.eventually {w x : ℝ} (l : 0 < x + e * w) : ∀ᶠ C in atTop, ∀ m > 0, ∀ p ≥ C * m, X.Effective (twists Φ z z' (w * m, p, x * m)).1 :=
  let ⟨c, h⟩ := slant.scaled w x l; (eventually_ge_atTop c).mono fun C le m m0 p k => ((h m m0).add (.of_convex (slant.isConvex (u := (0, p - c * m, 0))
    ⟨le_rfl, sub_nonneg.2 (le_trans (by gcongr) k), le_rfl⟩))).mono fun _ => le_of_eq (by simp [twists]; ring)

include e0 start thick big F

theorem eventually_thin (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ m ≥ 1, 1 ≤ e * m → ∀ p ≥ m * m, letI h := a + twists Φ z z' (m, p, 0); IsThin T h (θ • h) (ε * (p * m)) := by
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt pos (2 * 2 * e)
  obtain ⟨κ, legs, κ0, κ1⟩ := ((eventually_legs (slant.legs _ (by simp)) (slant.legs _ (by simp)) start thick big F η0).and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨t, rfl⟩ : ∃ t, 3 * t = κ := ⟨κ / 3, by ring⟩
  obtain ⟨t0, t1⟩ : 0 < t ∧ t ≤ 1 := by constructor <;> linarith
  obtain ⟨n, up, down⟩ := ((tendsto_natCast_atTop_atTop.const_mul_atTop t0).eventually ((slant.eventually (w := -1) (x := (1 + t) * e) (by linarith [mul_pos t0 e0])).and
    (slant.eventually (w := 1 - t) (x := (2 * t - 1) * e) (by linarith [mul_pos t0 e0])))).exists
  have row {c w p q : ℝ} (h : 0 ≤ c) (k : 0 ≤ w ∧ 0 ≤ p ∧ 0 ≤ q) := Divisors.add_mem (Divisors.smul_mem h start) (slant.isConvex (u := (w, p, q)) k)
  obtain ⟨γ, γ0, few⟩ := exists_pos_mul_lt pos ((d + 1) ^ (n * n * d + 1))
  obtain ⟨δ, δ0, near⟩ := thick (a + twists Φ z z' (1, 1, 0)) γ γ0
  have inside : IsInside (δ • Tests.Space.polar H) := ⟨δ, δ0, by rw [sub_self]; exact Grand.Limit.IsConvex.zero⟩
  filter_upwards [Ioc_mem_nhdsGT t0, nhdsWithin_le_nhds (inside.eventually ((n * n) • (a + twists Φ z z' (1, 1, 0))))] with θ o narrow m m1 large p le
  have m0 := one_pos.trans_le m1
  have p1 : 1 ≤ p := by nlinarith
  have c : IsConvex (a + twists Φ z z' (m, p, 0)).1 := Divisors.add_mem start (slant.isConvex ⟨m0.le, zero_le_one.trans p1, le_rfl⟩)
  obtain far | close := le_total (n * m) p
  · replace far : t * n * m ≤ t * p := by rw [mul_assoc]; gcongr
    have k : IsConvex (a + (((1 + t) * p) • z + ((1 + t) * (e * m)) • z')).1 :=
      Products.Lat.conv (row (p := (1 + t) * p) (q := (1 + t) * (e * m)) zero_le_one ⟨le_rfl, by positivity, by positivity⟩) (by simp [twists])
    refine ((F.between (g := t • (a + twists Φ z z' (m, p, 0))) slant (up m m0 _ far) c k (by ext; simp [twists]; ring) (legs _ (by nlinarith) _ (by nlinarith))
      (((down m m0 _ far).add (.of_convex (row (c := 2 * t) (p := 3 * t * t * p) (q := 3 * t * t * e * m) (by positivity) ⟨le_rfl, by positivity, by positivity⟩))).mono
        fun _ => le_of_eq (by simp [twists]; ring)) (Divisors.smul_mem κ0.le k) (Divisors.smul_mem t0.le c)
      (Products.Lat.conv (Divisors.smul_mem (sub_nonneg.2 t1) c) (by rw [sub_smul, one_smul]; rfl))).mono (sub_smul t θ (_ : Deg H) ▸ Divisors.smul_mem (sub_nonneg.2 o.2) c)).le ?_
    grw [show 1 + t ≤ 2 by linarith, ← lt]
    first | linarith | (grw [show 1 + t ≤ 2 by linarith]; linarith)
  have mn : m ≤ n := le_of_mul_le_mul_right (le.le.trans close) m0
  refine ((F.isThin (a := a + twists Φ z z' (1, 1, 0)) (g := δ • Tests.Space.polar H) (r := γ) (n := n * n) (fun s mem unit => ?_)
    (Divisors.add_mem start (slant.isConvex (by simp [Prod.le_def]))) (Products.Lat.conv (row le_rfl ⟨sub_nonneg.2 m1, sub_nonneg.2 p1, le_rfl⟩) (by ext; simp [twists]; ring))
    (Products.Lat.conv (row (c := n * n - 1) (w := n * n - m) (p := n * n - p) (by nlinarith) ⟨by nlinarith, by nlinarith, le_rfl⟩) (by ext; simp [twists]; ring))).mono
      (Products.Lat.conv (Divisors.add_mem narrow (Divisors.smul_mem o.1.le (row (c := n * n - 1) (w := n * n - m) (p := n * n - p) (by nlinarith) ⟨by nlinarith, by nlinarith, le_rfl⟩)))
        (by ext; simp [twists]; ring))).le (few.le.trans (le_mul_of_one_le_right pos.le (one_le_mul_of_one_le_of_one_le p1 m1)))
  generalize a + twists Φ z z' (1, 1, 0) = b at near
  have := E.plain.space
  have ker := dim_ker_act_moved J L inside.isConvex mem (b - δ • Tests.Space.polar H)
  rw [sub_add_cancel] at ker
  refine (ex_mono le_rfl le_sup_left).trans (le_trans ?_ ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (eventually_const.1 near δ ⟨δ0, le_rfl⟩ _ (mover_mem J mem)
    ((sub_le_self 1 δ0.le).trans (isUnit_iff_rank.1 ((unit.map (mover Y J)).map Y.fn)).ge))))
  rw [ex_of_le le_top, dim_range_eq_sub_dim_ker, ker, dm_top_moved_eq_dim, dm_top_moved_eq_dim, sub_sub_cancel]; exact (Model.coker_eq (E.finite b)).ge

theorem exists_modulus (n : ℕ) : ∃ μ > 0, ∃ ν : ℝ → ℝ, Tendsto ν (𝓝[>] 0) (𝓝 0) ∧ (∀ δ, δ ≤ ν δ) ∧ ∀ᶠ m : ℝ in atTop, ∀ p ≥ m * m, letI h := a + twists Φ z z' (m, p, 0)
    ∀ c, IsConvex (c - h).1 → IsConvex (n • h - c).1 → ex ⊤ (T.1 c) ≤ μ * (p * m) ∧ ∀ δ : ℝ, IsThin T c (δ • h) (ν δ * (μ * (p * m))) := by
  have := E.plain.space
  have x : IsLeg X z.1 := slant.legs _ (by simp); have y : IsLeg X z'.1 := slant.legs _ (by simp)
  obtain ⟨B, B0, area⟩ := exists_area x y start E
  obtain ⟨m₀, large⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and (((tendsto_id.const_mul_atTop e0).eventually_ge_atTop 1).and
    (slant.eventually (w := -1) (x := 2 * e) (by linarith))))
  obtain ⟨μ, hμ⟩ := exists_gt ((d + 1 : ℝ) ^ (n * d + 1) * (d + 1) ^ (2 * d + 1) * B * (9 * e))
  have μ0 : 0 < μ := hμ.trans_le' (by positivity)
  let h (m p : ℝ) := a + twists Φ z z' (m, p, 0)
  have facts {m p} (l : m₀ ≤ m) (k : m * m ≤ p) : 0 < m ∧ 1 ≤ p ∧ IsConvex (h m p).1 := have m1 := (large m l).1; have p1 : 1 ≤ p := by nlinarith
    ⟨by linarith, p1, Divisors.add_mem start (slant.isConvex ⟨zero_le_one.trans m1, zero_le_one.trans p1, le_rfl⟩)⟩
  have size {m p c} (l : m₀ ≤ m) (k : m * m ≤ p) (lo : IsConvex (c - h m p).1) (hi : IsConvex (n • h m p - c).1) : ex ⊤ (T.1 c) ≤ μ * (p * m) := by
    obtain ⟨⟨m0, p1, row⟩, -, (q1 : 1 ≤ e * m), eff⟩ := And.intro (facts l k) (large m l)
    obtain ⟨i, j, c, u, v, s, t⟩ := exists_grid (p := 2 * p) (q := 2 * (e * m)) x y start (by linarith) (by linarith)
    grw [F.window (isKept_submodule T) row lo hi, F.size_le (c := a + ((2 * p) • z + (2 * (e * m)) • z')) slant (eff m m0 p k) row (Products.Lat.conv (Divisors.add_mem u c) (sub_add_cancel ..).symm)
      (by ext; simp [h, twists]; ring), F.window (isKept_submodule T) c u v, (ex_mono le_rfl bot_le).trans ((dm_top_moved_eq_dim J L _).trans_le (area _ _)),
      show ((2 ^ i : ℕ) + 1 : ℝ) ≤ 3 * p by push_cast; linarith, show ((2 ^ j : ℕ) + 1 : ℝ) ≤ 3 * (e * m) by push_cast; linarith, ← hμ]
    exact le_of_eq (by ring)
  let S (δ : ℝ) := {ε | 0 ≤ ε ∧ ∀ m ≥ m₀, ∀ p ≥ m * m, ∀ c, IsConvex (c - h m p).1 → IsConvex (n • h m p - c).1 → IsThin T c (δ • h m p) (ε * (μ * (p * m)))}
  have some (δ) : (S δ).Nonempty := ⟨1, zero_le_one, fun _ l _ k _ lo hi _ _ _ => (ex_mono le_rfl le_sup_right).trans ((size l k lo hi).trans (one_mul _).ge)⟩
  refine ⟨μ, μ0, fun δ => max δ (sInf (S δ)), tendsto_order.2 ⟨fun _ l => eventually_mem_nhdsWithin.mono fun _ o => lt_max_of_lt_left (l.trans o), fun ε pos => ?_⟩,
    fun _ => le_max_left .., (eventually_ge_atTop m₀).mono fun m l p k c lo hi => ⟨size l k lo hi, fun δ s mem unit => ?_⟩⟩
  · obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt pos ((d + 1) ^ (n * d + 1))
    filter_upwards [Ioo_mem_nhdsGT pos, eventually_thin slant e0 start thick big F (mul_pos η0 μ0)] with δ o thin
    exact max_lt o.2 (lt.trans_le' (csInf_le ⟨0, fun _ => And.left⟩ ⟨by positivity, fun m l p k c lo hi =>
      (F.isThin (thin m (large m l).1 (large m l).2.1 p k) (facts l k).2.2 lo hi).le (le_of_eq (by ring))⟩))
  obtain ⟨_, _, -⟩ := facts l k
  have pos : 0 < μ * (p * m) := by positivity
  exact (div_le_iff₀ pos).1 (le_max_of_le_right (le_csInf (some δ) fun ε o => (div_le_iff₀ pos).2 (o.2 m l p k c lo hi s mem unit)))

end

namespace Subquotient.IsModule
open CategoryTheory Limits

attribute [local instance] Abelian.hasFiniteBiproducts

variable {near} {Q : Subquotient L J near} {R : Type} [Ring R] [BigLength R] {O : Finer.Over (Y.all.deg H)} {φ : O.B' →+* ℕ → Y.flat.Fn}
  {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces R)} (h : Q.IsModule O φ V)
include h

theorem rank_act {x s} (p : a ∈ Q.good) (q : b ∈ Q.good) (m : x ∈ O.deg (b - a)) (k : s ∈ near ↑(b - a)) (eq : φ x = fun _ => s) :
    RamanujanBound.rank (V.act a b x) = ex (Q.N a) ((Q.K b).comap (act L a b s)) := by
  have := h.rank (α := Unit) (β := Unit) (fun _ => p) (fun _ => q) fun _ _ => ⟨m, k, eq⟩
  rw [mrank, rank_unit, Subquotient.rank, ex_map, show Submodule.comap _ (.pi .univ fun _ : Unit => Q.K b) = .pi .univ fun _ : Unit => (Q.K b).comap (act L a b s) by
    ext; simp [Unique.forall_iff], ex_pi] at this
  rwa [Fintype.sum_unique] at this

theorem len_eq (p : a ∈ Q.good) : RamanujanBound.len (V.obj a) = ex (Q.N a) (Q.K a) := by
  simpa [show act L a a 1 = .id from LinearMap.ext (Free.act_one L)] using h.rank_act p p (sub_self a ▸ SetLike.one_mem_graded O.deg) (Q.one (by simp)) φ.map_one

theorem thick {W : Set (Deg H)} {U : Set O.B'} {μ : ℝ} {ν : ℝ → ℝ} (good : W ⊆ Q.good) (thin : ∀ c ∈ W, ex ⊤ (Q.lower.1 c) ≤ μ ∧ ∀ δ : ℝ, IsThin Q.lower c (δ • a) (ν δ * μ))
    (units : ∀ x ∈ U, ∀ g, x ∈ O.deg g → ∃ y ∈ near g, (φ x = fun _ => y) ∧ ∃ s ∈ Y.all.sec g, IsUnit s ∧
      ∀ c ∈ W, (Q.K (c + g)).comap (act L c _ y) ≤ (Q.K (c + g)).comap (act L c _ (left Y J s))) :
    ∃ f : Deg H → ℝ, ∀ c ∈ W, (0 ≤ f c ∧ RamanujanBound.len (V.obj c) + f c ≤ μ) ∧ ∀ ⦃x g⦄ ⦃δ : ℝ⦄, x ∈ U → x ∈ O.deg g → IsConvex (δ • a - g).1 → c + g ∈ W →
      RamanujanBound.len (V.obj (c + g)) + f (c + g) ≤ RamanujanBound.rank (V.act c (c + g) x) + ν δ * μ + f c := by
  have same {c} (m : c ∈ W) : Q.lower.1 c = Q.K c := Q.tors_eq (Q.round (good m))
  refine ⟨fun c => ex ⊤ (Q.K c) - RamanujanBound.len (V.obj c), fun c m => ⟨⟨sub_nonneg.2 ((h.len_eq (good m)).trans_le (ex_mono le_top le_rfl)),
    by rw [add_sub_cancel, ← same m]; exact (thin c m).1⟩, fun x g δ u deg dom k => ?_⟩⟩
  obtain ⟨y, mem, eq, s, sec, unit, le⟩ := units x u g deg
  have small := ((thin _ k).2 δ).mono dom s sec unit
  rw [reached, add_sub_cancel_right, moved_act J L sec rfl, same k] at small
  replace small : ex ⊤ ((act L c (c + g) (left Y J s)).range ⊔ Q.K _) ≤ _ := small
  have one := ex_map (act L c (c + g) (left Y J s)) ⊤ (Q.K _)
  have two := (ex_triangle (Q.N c) _ (Q.K c)).trans (add_le_add le_rfl (ex_mono (le c m) le_rfl))
  rw [ex_of_le ((Q.fixed (Q.wide (Q.mem sec))).2 (add_sub_cancel_left ..))] at two
  rw [ex_eq', Submodule.map_top] at one
  dsimp only
  rw [h.rank_act (good m) (good k) (by rwa [add_sub_cancel_left]) (by rwa [add_sub_cancel_left]) eq, h.len_eq (good m)]
  rw [ex_of_le le_top] at small one ⊢
  rw [ex_of_le (le_top (a := Q.K c))]; linarith

end Subquotient.IsModule
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
