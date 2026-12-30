import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Pairs.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.SmallDegree

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Inner

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Maass Summit.Prime.Strong Set
open Robustness.Covers (Cvx)

variable {B : Ground} {P : Type} [Limit.Divisors P] {d m : ℕ} {X : Model P d} {Y Y' : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter} {f : Y.C →ₒ B.E}
  {R : Inner Y H A} {R' : Inner Y' H A} {c : B.Cell tripleUltrafilter} {a u v : Deg H} {ω : ℝ}

include h in
theorem Loses.less (k : R.Loses c m a u ω) (cv : Cvx u) (le : v.1 ≤ u.1) : R.Loses c m a v ω := fun s j unit => by
  have one : Joins (Y := Y) (a + v) (a + u) 1 := ⟨j.2, Cvx.add j.1 cv, fun _ => Y.all.one (by simpa using le)⟩
  have := k _ (one.mul j) (by rwa [one_mul])
  grw [← R.on_mul h c m j one, Mx.rk_mul_le_right] at this; exact this

theorem Poles.rk_on {p : R.Poles h} {y s} (k : p.Mem v y) (j : Joins a (a + u) s) (l : Joins (a + v) (a + v + u) s) : Mx.rk (R.on c m (a + v) (a + v + u) s) = Mx.rk (R.on c m a (a + u) s) := by
  have x := Poles.joins k j.1; have z := Poles.joins k j.2
  obtain ⟨⟨V, mv, -, right⟩, W, mw, left, -⟩ := And.intro (p.inv k j.1) (p.inv k j.2)
  rw [add_right_comm a v u] at l ⊢
  have comm : (R.act (a + v) _ s * R.act a _ fun _ => y) = (R.act (a + u) (a + u + v) fun _ => y) * R.act a _ s := by
    rw [R.mul x l, R.mul j z]; exact congrArg _ (funext fun q => Subring.mem_center_iff.1 y.2 _)
  have rank a b : Mx.rk (R.on c m a b s) = Mx.rk (R.see c m (R.act a b s)) := (Weak.Action.rk_map R.hide _).symm
  rw [rank, rank]
  refine le_antisymm ?_ ?_
  · have e : R.act (a + v) (a + u + v) s = (R.act (a + u) (a + u + v) fun _ => y) * R.act a (a + u) s * V := by rw [← comm, Matrix.mul_assoc, right, R.mul (.one l.1) l, mul_one]
    grw [e, see_matrix_mul c m (mul_mem (act_mem (h := h) z) (act_mem j)) mv, Mx.rk_mul_le_left, see_matrix_mul c m (act_mem (h := h) z) (act_mem j), Mx.rk_mul_le_right]
  have e : R.act a (a + u) s = W * (R.act (a + v) (a + u + v) s * R.act a (a + v) fun _ => y) := by rw [comm, ← Matrix.mul_assoc, left, R.mul j (.one j.2), one_mul]
  grw [e, see_matrix_mul c m mw (mul_mem (act_mem l) (act_mem x)), Mx.rk_mul_le_right, see_matrix_mul c m (act_mem (h := h) l) (act_mem x), Mx.rk_mul_le_left]

theorem Poles.length_add {p : R.Poles h} {y} (k : p.Mem v y) (c : B.Cell tripleUltrafilter) (cv : Cvx a) : R.length (a + v) = R.length a := by
  have len {a : Deg H} (p : Cvx a) : Mx.rk (R.on c 0 a a 1) = R.length a := (R.reach_module h c 0 (s := 1) (.one p)).symm.trans (Summit.Model.reach_one.trans (R.dim_module h c 0 p))
  have := Poles.rk_on (c := c) (m := 0) (a := a) (u := 0) (s := 1) k (by rw [add_zero]; exact .one cv) (by rw [add_zero]; exact .one (cv.add (p.isConvex k)))
  rwa [add_zero, add_zero, len cv, len (cv.add (p.isConvex k))] at this

theorem _root_.FormsAsCovers.Summit.Prime.CellChoice.plain_of (O : CellChoice f c) (mem : ∀ x, f x ∈ B.consts) (V : c.Cover) (m) : letI : Consts Y.C (Op (V.cell.Λ m).L) := O.consts m; V.cell.IsEven f m := by
  obtain ⟨i, k⟩ := V.cell.exists_even m mem
  have ext {K : Type} [OpField K] (i j : Consts Y.C K) (e : ∀ x, (letI := i; emb Y.C K x) = emb Y.C K x) : i = j := by cases i; cases j; congr; exact DFunLike.ext _ _ e
  have old x := let _ := O.consts m; O.V.isEven (O.plain m) x ⟨_, B.mem_seqs.2 fun _ => B.le (mem x)⟩ rfl
  have new x := letI : Consts Y.C (Op (c.Λ m).L) := i; V.isEven k x ⟨_, B.mem_seqs.2 fun _ => B.le (mem x)⟩ rfl
  obtain rfl : i = O.consts m := ext _ _ fun x => sub_eq_zero.1 (norm_eq_zero.1 ((norm_hom (ev : Op (c.Λ m).L →+* _) _).symm.trans
    (norm_eq_zero.2 ((map_sub ..).trans (sub_eq_zero.2 ((new x).symm.trans (old x)))))))
  exact k

variable (R h f) in
def HasBase (𝓩 : Set (Deg H)) : Prop := ∃ (Y' : X.Over) (R' : Inner Y' H A) (z W Φ y : _) (π : R'.Poles h) (β : _), Yoneda.Sites.Suits z W Φ y π β ∧ R.Source h f R'.Loses ∧ (∀ a, R.length a = R'.length a) ∧
  (∀ a v, Cvx a → Cvx v → R'.length a ≤ R'.length (a + v)) ∧
  (∀ x ≥ (0 : ℝ), ∃ y, π.Mem (x • Φ) y) ∧ ∃ K : ℕ, ∀ Z ∈ 𝓩, (∀ x ≥ (0 : ℝ), ∃ y, π.Mem (x • Z) y) ∧ 0 ≤ Z.1 ∧ Z.1 ≤ K • Φ.1

set_option maxHeartbeats 1000000 in
theorem eventually_deep {𝓩 : Set (Deg H)} {z W Φ G g : Deg H} {y β ε} {K : ℕ} {π : R'.Poles h} (suit : Yoneda.Sites.Suits z W Φ y π β) (scaled : ∀ x ≥ (0 : ℝ), ∃ y, π.Mem (x • Φ) y) 
    (each : ∀ Z ∈ 𝓩, (∀ x ≥ (0 : ℝ), ∃ y, π.Mem (x • Z) y) ∧ 0 ≤ Z.1 ∧ Z.1 ≤ K • Φ.1) (U : c.Cover) (am : Weak.ample H G) (cg : Cvx g) (N : ℝ) (ε0 : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop, ∀ x ∈ Icc (1 / 2) N, R'.length ((x + θ) • G + g) ≤ R'.length (x • G + g) + ε ∧
      ∀ Z ∈ 𝓩, ∀ t ≥ (0 : ℝ), ∀ {c : B.Cell tripleUltrafilter} (V : c.Cover) {a}, x • G + g + t • Z = a → R'.Loses V.cell m a (θ • (G + m • Z)) ε := by
  have cG : Cvx G := Weak.isConvex_of_ample am
  filter_upwards [suit.uniform U.cell am cg N K ε0, suit.uniform U.cell am cg N 0 ε0, self_mem_nhdsWithin] with θ first second (θ0 : 0 < θ)
  filter_upwards [first, second] with m first second x i
  have x0 := one_half_pos.le.trans i.1; have ca := (cG.smul x0).add cg
  refine ⟨by rw [show (x + θ) • G + g = x • G + g + θ • G by module]; exact (second x i G (by simp)).1, ?_⟩
  rintro Z base t t0 c V _ rfl s j unit
  obtain ⟨poles, Z0, le⟩ := each Z base
  have cZ {t : ℝ} (p : 0 ≤ t) : Cvx (t • Z) := π.isConvex (poles t p).choose_spec
  obtain ⟨⟨_, p⟩, _, q⟩ := And.intro (poles t t0) (scaled (x * (K * (m + 1) : ℕ)) (by positivity))
  have cu : Cvx (θ • (G + m • Z)) := ((cG.add (cZ m.cast_nonneg)).smul θ0.le).congr
  have join {b} (cb : Cvx b) : Joins b (b + θ • (G + m • Z)) s := ⟨cb, cb.add cu, fun n => by simpa only [add_sub_cancel_left] using j.3 n⟩
  have := Loses.less (h := h) (v := θ • (G + m • Z)) (first x i _ rfl).2 ((cG.add (Products.Rough.convex_nsmul (π.isConvex suit.pole.1) _)).smul θ0.le)
    (smul_le_smul_of_nonneg_left (add_le_add le_rfl ((nsmul_le_nsmul_left Z0 m.le_succ).trans ((nsmul_le_nsmul_right le _).trans_eq (mul_nsmul ..).symm))) θ0.le)
  rw [show x • (G + (K * (m + 1)) • Φ) + g = x • G + g + (x * (K * (m + 1) : ℕ)) • Φ by module] at this
  replace this := this s (join (ca.add (π.isConvex q))) unit
  rw [Poles.rk_on q (join ca) (join (ca.add (π.isConvex q))), Poles.length_add q c ca, ← Poles.rk_on p (join ca) j, ← Poles.length_add p c ca] at this
  exact this.trans (add_le_add (h.rk_le U.cell m (x := (R'.act _ _ s).map A.ι) (R'.isLocal j) V.cell fun x => ((U.diffuse m).rank x).trans ((V.diffuse m).rank x).symm) le_rfl)

set_option maxHeartbeats 1000000 in
theorem HasBase.eventually_kernels {𝓩} {G : Deg H} {n : ℕ} {v : Fin n → Deg H} {𝒦 : Set (Fin n → ℝ)} (k : R.HasBase h f 𝓩) (consts : ∀ x, f x ∈ B.consts) (am : Weak.ample H G) (compact : IsCompact 𝒦)
    (below : ∀ i, Cvx (v i) ∧ Cvx (G - v i)) (inner : ∀ x ∈ 𝒦, Weak.ample H (∑ i, x i • v i)) (r : ℝ) (ω0 : 0 < ω) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop, ∀ x ∈ 𝒦, ∀ (c : B.Cell tripleUltrafilter) (O : CellChoice f c), c.Within r → ∀ u, Cvx u → Cvx (θ • G - u) → ∀ t ≥ (0 : ℝ), ∀ Z ∈ 𝓩,
      ((R.rows h c m).map (O.φ m)).Kernels (∑ i, x i • v i + u + t • Z) (θ • (G + m • Z)) ω := by
  by_cases any : ∃ c : B.Cell tripleUltrafilter, Nonempty (CellChoice f c); swap; · exact .of_forall fun _ => .of_forall fun _ _ _ c O => (any ⟨c, ⟨O⟩⟩).elim
  obtain ⟨⟨c₀, ⟨O₀⟩⟩, Y', R', z, W, Φ, y, π, β, suit, S, len, grows, scaled, K, each⟩ := And.intro any k
  obtain ⟨ε, ε0, lt⟩ := exists_pos_mul_lt ω0 ((r + 1) * 7)
  have cG : Cvx G := Weak.isConvex_of_ample am
  have all {q : ℝ → ℕ → _ → Prop} := compact.induction_on (p := fun S => ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ᶠ m : ℕ in atTop, ∀ x ∈ S, q θ m x) (by simp)
    (fun _ _ l k => k.mono fun _ k => k.mono fun _ k x m => k x (l m)) fun _ _ x y => (x.and y).mono fun _ k => (k.1.and k.2).mono fun _ k x m => m.elim (k.1 x) (k.2 x)
  refine all fun x₀ m₀ => ?_
  obtain ⟨C, C1, dom⟩ := ((eventually_ge_atTop 1).and (Transport.IsAmple.eventually (A := Y.all.rich H) (inner x₀ m₀) G)).exists
  have δ0 := inv_pos.2 (one_pos.trans_le C1); have δ1 := inv_le_one_of_one_le₀ C1
  have cg : Cvx (∑ i, x₀ i • v i - C⁻¹ • G) := ((Cvx.of (a := C • ∑ i, x₀ i • v i - G) dom.2).smul δ0.le).congr (by match_scalars <;> field_simp)
  generalize C⁻¹ = δ at δ0 δ1 cg
  obtain ⟨ρ, deep, ρ0, ρ1⟩ := ((eventually_deep suit scaled each O₀.V (Transport.IsAmple.smul (A := Y.all.rich H) am δ0) cg 1 ε0).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨κ, κ0, room⟩ := exists_pos_mul_lt (mul_pos (half_pos ρ0) δ0) (n + 2)
  refine ⟨_, inter_mem_nhdsWithin _ (Metric.closedBall_mem_nhds x₀ κ0), Eventually.mono (Ioc_mem_nhdsGT κ0) fun θ ⟨θ0, θ1⟩ => deep.mono fun m deep x ⟨mem, near⟩ c O within u cu narrow t t0 Z base => ?_⟩
  obtain ⟨poles, Z0, le⟩ := each Z base
  have cZ {t : ℝ} (p : 0 ≤ t) : Cvx (t • Z) := π.isConvex (poles t p).choose_spec
  have close {x y : Fin n → ℝ} (l : dist x y ≤ κ) : Cvx (∑ i, x i • v i - ∑ i, y i • v i + n • κ • G) := by
    rw [← Fin.sum_const, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_induction _ Cvx (fun _ _ => .add) .zero fun i _ =>
      (((below i).2.smul κ0.le).add ((below i).1.smul (neg_le_iff_add_nonneg.1 (abs_le.1 ((dist_le_pi_dist x y i).trans l)).1))).congr
  obtain ⟨grow, lose⟩ := deep (1 - ρ / 2) ⟨by linarith only [ρ1], by linarith only [ρ0]⟩
  have nκ := mul_nonneg n.cast_nonneg κ0.le
  have ce := ((cG.smul δ0.le).smul (x := 1 - ρ / 2) (by linarith only [ρ1])).add cg
  rw [add_smul, add_right_comm] at grow
  have first : Cvx (∑ i, x i • v i + u - ((1 - ρ / 2) • δ • G + (∑ i, x₀ i • v i - δ • G))) := (((close near).add cu).add (cG.smul (x := ρ / 2 * δ - n * κ) (by linarith only [room, κ0]))).congr
  have last : Cvx ((1 - ρ / 2) • δ • G + (∑ i, x₀ i • v i - δ • G) + ρ • δ • G - (∑ i, x i • v i + u + θ • G)) :=
    (((close ((dist_comm ..).trans_le near)).add narrow).add (cG.smul (x := ρ / 2 * δ - n * κ - 2 * θ) (by linarith only [room, θ1]))).congr
  generalize (1 - ρ / 2) • δ • G + (∑ i, x₀ i • v i - δ • G) = e, eq : ∑ i, x i • v i + u = a at grow lose ce first last ⊢
  have ga : Weak.ample H (a + t • Z) := (Weak.ample H).add (eq ▸ (Weak.ample H).add (inner x mem) cu) (cZ t0)
  have ca : Cvx a := (first.add ce).congr; have cv : Cvx (θ • (G + m • Z)) := ((cG.add (cZ m.cast_nonneg)).smul θ0.le).congr
  have flat {a b} {t : ℝ} (cv : Cvx a) (p : 0 ≤ t) (e : a + t • Z = b) : R'.length b = R'.length a := e ▸ Poles.length_add (poles t p).choose_spec c cv
  have l₁ := grows _ _ ce first; have l₂ := grows _ _ ca (cG.smul θ0.le); have l₃ := grows _ _ (ca.add (cG.smul θ0.le)) last
  rw [add_sub_cancel] at l₁ l₃
  obtain ⟨k, few, covered⟩ := within.1
  obtain ⟨U, count⟩ := Ground.Cell.exists_cover covered
  have thin : R'.Loses U.cell m (a + t • Z) (θ • (G + m • Z)) (2 * ε) := fun s j unit => by
    have scalar {a b : Deg H} (k : Cvx a) (l : Cvx (b - a)) : ∃ z, IsUnit (Y'.seq z) ∧ Joins a b z :=
      let ⟨z, m, u⟩ := Y'.exists_central l; ⟨fun _ => z, u.map (Y'.seq.comp (Pi.constRingHom ..)), k, show Cvx b from (k.add l).congr, fun _ => m⟩
    obtain ⟨p, up, jp⟩ := scalar (b := a + t • Z) (ce.add (cZ t0)) first.congr
    obtain ⟨q, uq, jq⟩ := scalar (b := e + t • Z + ρ • (δ • G + m • Z)) j.2 (last.add (cZ (mul_nonneg (a := ρ - θ) (by nlinarith only [room, θ1, nκ, δ1, ρ0]) m.cast_nonneg))).congr
    have := lose Z base t t0 U rfl _ (jq.mul (j.mul jp)) (by rw [map_mul, map_mul]; exact uq.mul (unit.mul up))
    grw [← R'.on_mul h _ m (j.mul jp) jq, Mx.rk_mul_le_right, ← R'.on_mul h _ m jp j, Mx.rk_mul_le_left, flat ce t0 rfl] at this
    rw [flat ca t0 rfl]; linarith only [this, l₂, l₃, grow]
  let _ := O.consts m
  intro s sec unit
  have := (S.cut U (O.plain_of consts U m)).2.snd.2 ga cv thin ε0.le |>.2 (by
    rw [len, len, flat ca t0 rfl, flat (ca.add (cG.smul θ0.le)) (t := t + θ * m) (by positivity) (by module)]; linarith only [l₁, l₃, grow]) s sec unit
  exact (Weak.Action.rk_map ..).trans_le (this.trans (add_le_add (Weak.Action.rk_map ..).ge (by grw [count, Nat.cast_succ, few]; linarith only [lt])))

set_option maxHeartbeats 1000000 in
theorem HasBase.exists_uniform_modulus_cells {𝓩} {Z G g : Deg H} (k : R.HasBase h f 𝓩) (base : Z ∈ 𝓩)
    (consts : ∀ x, f x ∈ B.consts) (am : Weak.ample H G) (eff : ∃ δ > (0 : ℝ), δ • H.1 ≤ G.1) (cg : Cvx g) (N r : ℝ) :
    ∃ V, ∀ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ (c : B.Cell tripleUltrafilter) (O : CellChoice f c), c.Within r → ∀ᶠ m : ℕ in atTop, ∀ x ∈ Icc 1 N, ∀ t ≥ (0 : ℝ), ∀ a, x • (G + m • Z) + g + t • Z = a →
      letI T := (R.rows h c m).map (O.φ m); T.dim a ≤ V ∧ Weak.StrongHallCondition (O.χ m) T a (θ ^ 3 • (G + m • Z)) ω := by
  by_cases any : ∃ c : B.Cell tripleUltrafilter, Nonempty (CellChoice f c); swap; · exact ⟨0, fun _ _ => .of_forall fun _ c O => (any ⟨c, ⟨O⟩⟩).elim⟩
  obtain ⟨⟨c₀, ⟨O₀⟩⟩, Y', R', z, W, Φ, y, π, β, suit, S, len, -, scaled, K, each⟩ := And.intro any k
  have cG : Cvx G := Weak.isConvex_of_ample am
  obtain ⟨poles, Z0, le⟩ := each Z base
  have cZ {t : ℝ} (p : 0 ≤ t) : Cvx (t • Z) := π.isConvex (poles t p).choose_spec
  have good {x t : ℝ} (p : 0 < x) (q : 0 ≤ t) : Weak.ample H (x • G + g + t • Z) :=
    (Weak.ample H).add ((Weak.ample H).add (Transport.IsAmple.smul (A := Y.all.rich H) am p) cg) (cZ q)
  have flat {x t : ℝ} (p : 0 ≤ x) (q : 0 ≤ t) {a} (e : x • G + g + t • Z = a) : R.length a = R'.length (x • G + g) :=
    e ▸ (len _).trans (Poles.length_add (poles t q).choose_spec c₀ ((cG.smul p).add cg))
  obtain ⟨V, size⟩ := suit.bounded cG cg N
  replace size {x} (i : x ∈ Icc 0 N) : R'.length (x • G + g) ≤ V := by have := size 0 x i; rwa [zero_smul, add_zero] at this
  refine ⟨V, fun ω ω0 => ?_⟩
  obtain ⟨⟨ε, ε0, lt⟩, D, D0, bound⟩ := And.intro (exists_pos_mul_lt ω0 ((r + 1) * 13)) (S.exists_bound V)
  have deep := eventually_deep suit scaled each O₀.V am cg N ε0
  filter_upwards [Ioc_mem_nhdsGT one_half_pos, deep, (tendsto_pos (φ := (· ^ 3)) (by fun_prop) (by simp) fun _ _ => by positivity).eventually deep,
    (tendsto_pos (φ := fun x => x + x ^ 3) (by fun_prop) (by simp) fun _ _ => by positivity).eventually deep,
    (tendsto_pos (φ := (3 ^ d * · * D)) (by fun_prop) (by simp) fun _ _ => by positivity).eventually (Ioc_mem_nhdsGT ε0)] with θ i k₁ k₂ k₃ small c O within
  obtain ⟨⟨θ0, half⟩, n, few, covered⟩ := And.intro i within.1
  obtain ⟨U, count⟩ := Ground.Cell.exists_cover covered
  let O' : CellChoice f c := { O with V := U, plain := O.plain_of consts U }
  replace lt : (O'.V.k : ℝ) * 13 * ε < ω := by grw [show O'.V.k = n + 1 from count, Nat.cast_succ, few]; exact lt
  filter_upwards [k₁, k₂, k₃] with m k₁ k₂ k₃ x ⟨lo, hi⟩ t t0 a e
  have i : x ∈ Icc (1 / 2 : ℝ) N := ⟨by linarith, hi⟩; have j : x - θ ∈ Icc (1 / 2 : ℝ) N := ⟨by linarith, by linarith⟩
  have x0 := one_pos.trans_le lo; have y0 := one_half_pos.trans_le j.1
  have p : 0 ≤ x * m + t := by positivity
  have q : 0 ≤ (x - θ) * m + t := by positivity
  obtain rfl : x • G + g + (x * m + t) • Z = a := by rw [← e]; module
  have cv : Cvx (G + m • Z) := (cG.add (cZ m.cast_nonneg)).congr; have cv' := cv.smul (x := θ ^ 3) (by positivity)
  have grow := (flat (x := x + θ ^ 3) (t := (x + θ ^ 3) * m + t) (by positivity) (by positivity) (a := x • G + g + (x * m + t) • Z + θ ^ 3 • (G + m • Z)) (by module)).trans_le
    ((k₂ x i).1.trans_eq (congrArg (· + ε) (flat x0.le p rfl).symm))
  exact ⟨((Weak.Action.rk_map ..).trans ((R.dim_rows h c m (good x0 p)).trans (flat x0.le p rfl))).trans_le (size ⟨x0.le, hi⟩), hall O' h S (good x0 p) cv'
    (let _ := O.consts m; fun s n u => (((S.cut O'.V (O'.plain m)).2.snd.2 (good x0 p) cv' ((k₂ x i).2 Z base _ p _ rfl) ε0.le).2 grow s n u).trans (by gcongr; linarith))
    (kernels_new O' h S (good y0 q) cv (eff.imp fun _ => .imp_right (le_add_of_le_of_nonneg · (nsmul_nonneg Z0 m))) ⟨θ0, by linarith⟩ D0
      (bound _ (good y0 q) ((flat y0.le q rfl).trans_le (size ⟨y0.le, j.2⟩))) ε0 small.2 ((k₃ _ j).2 Z base _ q _ rfl) (by module)
      (by rw [flat x0.le p rfl, flat y0.le q rfl]; simpa only [sub_add_cancel] using (k₁ _ j).1) grow) (by linarith)⟩

end FormsAsCovers.Summit.Prime.Inner
