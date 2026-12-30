import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Twist.WildStableHulls
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Twist.SparseSystems
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Twist.Evenness
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Noether.Lemmas

namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Filter Topology RankTwoForms Twist

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {s ε θ η t L Λ : ℝ}

theorem Lies.hull_mul_le {X} {W P M : Sys (Fun K.k)} (h : Lies e X (W * P) s (ε * X.rank)) (eq : X.rank = s * (W * P).rank) (s0 : 0 < s) (s1 : s ≤ 1)
    (w : W.Over K.S.V.const K.S.V.field) (p : P.Over K.S.V.const K.S.V.field) (m : M.Over K.S.V.const K.S.V.field) (host : Host K.S.V.const W M η t)
    (t0 : 0 ≤ t) (θ0 : 0 < θ) (θ1 : θ < 1) (z : 0 < L) (l : 0 ≤ Λ) :
    (P * M).hull K.S.V.const Λ ≤ (X * e.change.toChange.sys M).hull F.S.V.const (2 * L) / (1 - θ) + Λ / (2 * L) * (W * P * M).hull K.S.V.const (2 * L) +
      η * Λ + t * ((2 * ((W * P).hull K.S.V.const (2 * L) - X.hull F.S.V.const L) + 4 * ε * L) / θ) := by
  obtain ⟨Y, y, h₁, h₂⟩ := h.exists_thick s0 s1 θ0 θ1 m z l
  have p0 := (w.mul p).pos; have m0 := m.pos; have := sub_pos.2 θ1
  refine (host p.top y l).trans ?_
  generalize W * P = Q at *
  gcongr ?_ + _ + _ * ?_
  · rw [← le_div_iff₀' (by positivity), sub_le_iff_le_add] at h₂
    rw [div_mul_eq_mul_div, Sys.rank_mul_hull_mul y.source m l]
    grw [h₂]
    simp only [Sys.hull_eq_div, Sys.rank_mul, eq, Sys.rank_map _ K.S.V.le m]
    apply le_of_eq; field_simp
  · rw [← le_div_iff₀' (by positivity)] at h₁
    grw [h₁]
    simp only [Sys.hull_eq_div, eq]
    apply le_of_eq; field_simp

variable {u : ℕ → ℕ} {X : ℕ → Sys (Fun F.k)} {P M W : ℕ → Sys (Fun K.k)}

local notation "𝓚" => Varieties.scale (Variety.family (Surf.V (Ground.S K))) u
local notation "𝓕" => Varieties.scale (Variety.family (Surf.V (Ground.S F))) u

variable (e u) in
noncomputable abbrev Twist.change : Changes 𝓚 𝓕 := e.change.toChange.family.scale u

section
variable (lies : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, Lies e (X n) (P n) ((X n).rank / (P n).rank) (ε * (X n).rank))
  (x : (F.S.V.family.scale u).Over X)
include lies x

theorem Twist.hull_le_after_twist (p : (𝓚).Over P) (m : (𝓚).Over M) (w : (𝓚).Over W) (host : ∀ᶠ n in hyperfilter ℕ, Host K.S.V.const (W n) (M n) η t)
    (few : (𝓚).hull (W * P) (2 * L) ≤ (𝓕).hull ((change e u).sys W * X) L) (t0 : 0 < t) (θ0 : 0 < θ) (θ1 : θ < 1) (z : 0 < L) (l : 0 ≤ Λ) :
    (𝓚).hull (P * M) Λ ≤ (𝓕).hull ((change e u).sys W * (X * (change e u).sys M)) (2 * L) / (1 - θ) +
      Λ / (2 * L) * (𝓚).hull (W * (P * M)) (2 * L) + (η * Λ + θ) := by
  have z2 : 0 ≤ 2 * L := by positivity
  have := sub_pos.2 θ1
  set c := change e u
  have key := c.sum_hull_le (b := η * Λ + θ) ![c.sys (P * M), c.sys W * (X * c.sys M), c.sys (W * (P * M)), c.sys (W * P), c.sys W * X]
    ![Λ, 2 * L, 2 * L, 2 * L, L] ![1, -(1 - θ)⁻¹, -(Λ / (2 * L)), -(2 * t / θ), 2 * t / θ]
    (fun j => by fin_cases j; exacts [c.over (p.mul m), (c.over w).mul (x.mul (c.over m)), c.over (w.mul (p.mul m)), c.over (w.mul p), (c.over w).mul x])
    (by simp [Fin.forall_fin_succ, l, z.le]) ?_
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, c.hull (p.mul m) l, c.hull (w.mul (p.mul m)) z2,
      c.hull (w.mul p) z2] at key
    linear_combination key + 2 * t / θ * few
  filter_upwards [lies (θ ^ 2 / (4 * t * L)) (by positivity), x, p, m, w, host] with n h x p m w host T o κ κ0
  have x0 := x.pos; have p0 := p.pos
  have s0 := div_pos x0 p0
  have s1 : (X n).rank / (P n).rank ≤ 1 := by
    obtain ⟨N, R, A, -, -, -, le, a, b, -⟩ := h
    rw [div_le_one p0, ← a, ← b]; simpa using excess_mono₃ le (le_refl (Fun.map e.emb A))
  have rank {Q : Sys _} (q : Q.Over K.S.V.const K.S.V.field) : (e.change.toChange.sys Q).rank = Q.rank := Sys.rank_map _ K.S.V.le q
  have old {Q : ℕ → Sys _} {Λ} (q : (Q n).Over K.S.V.const K.S.V.field) (l : 0 ≤ Λ) :
      ((c.term n).sys T * c.sys Q n).hull ((𝓕).const n) (Λ * κ) = (T * Q n).hull K.S.V.const (Λ * κ) :=
    (congrArg (Sys.hull · _ _) (Sys.map_mul _ K.S.V.le o q).symm).trans (e.change.toChange.hull_sys (o.mul q) (by positivity))
  have g := (h.mul_left s0.le o).mul_left s0.le w
  rw [show _ * (X n).rank * T.rank * (W n).rank = θ ^ 2 / (4 * t * L) * (e.change.toChange.sys (W n) * (e.change.toChange.sys T * X n)).rank by
    simp only [Sys.rank_mul, rank o, rank w]; ring] at g
  replace g := g.hull_mul_le (by simp only [Sys.rank_mul, rank o, rank w]; field_simp) s0 s1 w (o.mul p) m host t0.le θ0 θ1 (mul_pos z κ0)
    (mul_nonneg l κ0.le)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [old (p.mul m) l, old (w.mul (p.mul m)) z2, old (w.mul p) z2]
  rw [mul_left_comm (W n), mul_left_comm (e.change.toChange.sys (W n))] at g
  simp only [Pi.mul_apply, mul_assoc, Changes.sys, show ∀ Q, (c.term n).sys Q = e.change.toChange.sys Q from fun _ => rfl,
    show (𝓕).const n = F.S.V.const from rfl] at g ⊢
  grw [g]
  apply le_of_eq; field_simp; ring

theorem Twist.hull_le {H : ℝ} (p : (𝓚).Rational P) (m : (𝓚).Rational M)
    (few : ∀ᶠ L in atTop, ∀ᶠ W : (𝓚).Pad in (𝓚).late .univ, (𝓚).hull (W.sys * P) (2 * L) ≤ (𝓕).hull ((change e u).sys W.sys * X) L)
    (bound : ∀ L, 0 ≤ L → (𝓕).hull (X * (change e u).sys M) L ≤ H) (l : 0 ≤ Λ) : (𝓚).hull (P * M) Λ ≤ H := by
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun θ : ℝ => H / (1 - θ) + Λ * θ + (3 * θ * Λ + θ))
    (tendsto_nhdsWithin_of_tendsto_nhds (by convert ContinuousAt.tendsto (f := fun θ : ℝ => H / (1 - θ) + Λ * θ + (3 * θ * Λ + θ)) (x := 0) (by fun_prop (disch := simp)); simp)) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with θ ⟨θ0, θ1⟩
  obtain ⟨L, few, small, z⟩ := (few.and (((tendsto_id.const_mul_atTop two_pos).eventually (eventually_hull_lt (p.mul m) θ0)).and (eventually_gt_atTop 0))).exists
  have z2 : 0 ≤ 2 * L := by positivity
  have thin i := tendsto_width_free («𝓕» := 𝓚) (Finset.mem_univ i)
  have h₁ := tendsto_hull_mul (x.mul ((change e u).over m.over)) (fun W : (𝓚).Pad => (change e u).box W.box) thin z2
  have h₂ := tendsto_hull_mul (p.mul m).over (fun W : (𝓚).Pad => W.box) thin z2
  refine (ge_of_tendsto (((h₁.div_const (1 - θ)).add (h₂.const_mul (Λ / (2 * L)))).add_const (3 * θ * Λ + θ)) ?_).trans ?_
  · filter_upwards [few, eventually_exists_host_of_rational m θ0] with W few ⟨t, t0, host⟩ using hull_le_after_twist lies x p.over m.over W.over host few t0 θ0 θ1 z l
  · grw [bound _ z2, show (𝓚).hull (P * M) (2 * L) ≤ θ * (2 * L) from small.le]
    apply le_of_eq; field_simp

end

variable (e) {N : ℕ → (Fun F.k).Sub Unit} {R A : ℕ → (Fun K.k).Sub Unit}

theorem twist (large : Tendsto u (hyperfilter ℕ) atTop)
    (mem : ∀ᶠ n in hyperfilter ℕ, F.S.V.const (N n) ∧ K.S.V.const (R n) ∧ K.S.V.field (A n) ∧ N n ≤ Fun.map e.emb (R n))
    (sparse : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, Sparse (K.S.V.field.image (Fun.map e.emb)) (N n) (Fun.map e.emb (A n))
      (exc (N n) (Fun.map e.emb (A n)) / exc (R n) (A n)) (ε * exc (N n) (Fun.map e.emb (A n))))
    (full : Full 𝓕 fun n => sys (N n) (Fun.map e.emb (A n))) {Y Z} (inv : Inverse 𝓕 (fun n => sys (N n) (Fun.map e.emb (A n))) Y Z)
    (r : (𝓚).Rational fun n => sys (R n) (A n))
    (deg : ∑ i, (𝓚).deg (fun n => sys (R n) (A n)) i ≤ ∑ i, (𝓕).deg (fun n => sys (N n) (Fun.map e.emb (A n))) i) (m : Full 𝓚 M) :
    ∃ B > 0, ∀ Λ ≥ B, (𝓚).hull (fun n => sys (R n) (A n) * M n) Λ ≤
      (𝓕).hull (fun n => sys (N n) (Fun.map e.emb (A n)) * Fun.sys e.emb.toPoint (M n)) B := by
  let c := change e u
  let X (n) := sys (N n) (Fun.map e.emb (A n))
  let P (n) := sys (R n) (A n)
  have x := full.rational.over
  have same Q : (fun n => Fun.sys e.emb.toPoint (Q n)) = c.sys Q := funext fun n => (e.change.toChange_sys _).symm
  obtain ⟨B, b, bound⟩ := exists_bound ((even full).mul (c.even (even m))).bounded
  refine ⟨B, b, fun Λ l => ?_⟩
  simp only [← e.change.toChange_sys]
  refine Twist.hull_le (P := P) (fun ε z => ?_) x r m.rational ?_ bound (b.le.trans l)
  · filter_upwards [mem, sparse ε z] with n ⟨w, r, a, le⟩ h using ⟨_, _, _, w, r, a, le, rfl, rfl, by simpa only [P, Sys.rank_sys] using h⟩
  filter_upwards [eventually_hull_lt full.rational one_pos, eventually_gt_atTop 0] with L h z
  filter_upwards [(tendsto_hull_mul x (fun W : (𝓚).Pad => c.box W.box) (fun i => tendsto_width_free (Finset.mem_univ i)) z.le).eventually_lt_const h] with W h
  have z2 : 0 ≤ 2 * L := by positivity
  have w := c.box W.box
  have f := full.mul_box w
  have congr {X Y Λ} (h : ∀ᶠ n in (𝓕).𝒰, X n = Y n) : (𝓕).hull X Λ = (𝓕).hull Y Λ := iInf_congr fun _ => (𝓕).lim_congr (h.mono fun n h => by rw [h])
  have key := no_excess e large f (inverse_mul_box inv w) ((c.rational r).mul w.even.rational)
    (by simpa only [deg_mul (c.rational r) w.even.rational, deg_mul full.rational w.even.rational, Finset.sum_add_distrib, c.deg r.over,
      add_le_add_iff_right] using deg) (fun Q q Λ l => ?_) z2
  · rw [← c.hull (W.over.mul r.over) z2, congr (c.sys_mul W.over r.over), mul_comm, key, mul_comm _ X, f.hull z2, f.hull z.le]
    rw [mul_comm, f.hull z.le] at h
    exact le_min (min_le_left ..) (min_le_of_left_le (le_of_lt (by simpa using h)))
  have g := hull_le_of_sparse e u (by filter_upwards [mem, x] with n ⟨w, r, a, le⟩ o using ⟨w, r, a, le, o.pos⟩) (by simpa only [Sys.rank_sys] using sparse)
    (W.over.mul q) l
  have assoc Y : (𝓕).hull (Y * c.sys (W.sys * Q)) Λ = (𝓕).hull (Y * c.sys W.sys * c.sys Q) Λ :=
    congr ((c.sys_mul W.over q).mono fun n h => by rw [mul_assoc]; exact congrArg (Y n * ·) h)
  rw [same (W.sys * Q), same P, assoc, assoc] at g
  rwa [same]

end SteinbergRankThree.Descent
