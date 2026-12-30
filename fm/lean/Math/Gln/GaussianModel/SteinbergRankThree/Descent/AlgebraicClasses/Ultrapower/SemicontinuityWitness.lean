import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

namespace SteinbergRankThree.Descent.Ultra
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Variety Family Fixed

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {V : Variety Ω} {V' : Variety Ω'} {X Y Z K L : Sys Ω} {ε η Λ σ u c : ℝ}
  {I : Type} {l : Filter I} {ζ : V.Cl}

theorem exists_norm_le (a : V.Cl) : ∃ B, ∀ ξ, Nef ξ → ξ ≤ a → ‖ξ‖ ≤ B :=
  have ⟨C, p, h⟩ := exists_norm_le_dot (timelike_axis (E := V.Cl))
  ⟨C * (axis ⬝ a), fun ξ n le => (h ξ n).trans (mul_le_mul_of_nonneg_left (nef_axis.dot_le le) p.le)⟩

theorem eventually_le_dot {b : I → V.Cl} {B : ℝ} (f : V.Cl →L[ℝ] ℝ) (bound : ∀ᶠ i in l, ‖b i‖ ≤ B)
    (h : ∀ Z, V.Finite Z → 0 < V.cls Z ⬝ V.cls Z → ∀ c < f (V.cls Z), ∀ᶠ i in l, c ≤ V.cls Z ⬝ b i) (n : Nef ζ) :
    ∀ c < f ζ, ∀ᶠ i in l, c ≤ ζ ⬝ b i := by
  let s := {ζ | ∀ c < f ζ, ∀ᶠ i in l, c ≤ ζ ⬝ b i}
  have closed : IsClosed s := isClosed_of_closure_subset fun ζ m c lt => by
    obtain ⟨ξ, m, near⟩ := ((mem_closure_iff_frequently.1 m).and_eventually
      (((by fun_prop : Continuous fun ξ => c + ‖ξ - ζ‖ * B).tendsto ζ).eventually_lt (f.continuous.tendsto ζ) (by simpa))).exists
    filter_upwards [m _ near, bound] with i m bound
    have := (le_abs_self _).trans (abs_dot_le (ξ - ζ) (b i))
    grw [bound, sub_dot] at this
    linarith
  have cone {ξ} (m : ξ ∈ s) {t : ℝ} (p : 0 ≤ t) : t • ξ ∈ s := fun c lt => by
    obtain rfl | p := p.eq_or_lt
    · exact .of_forall fun _ => by simpa using lt.le
    simpa [div_le_iff₀' p] using m (c / t) (by simpa [div_lt_iff₀' p] using lt)
  refine n.induction (P := (· ∈ s)) closed fun Z z t p => cone ?_ p
  obtain ⟨H, _, w, big, -⟩ := V.exists_timelike
  refine closed.mem_of_tendsto (by simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (V.cls H)).const_add (V.cls Z))
    ((eventually_gt_atTop 0).mono fun j j0 => ?_)
  have e := (cls_mul (z.pow j) (.of_width w)).trans (congrArg (· + _) (cls_pow z j))
  have := cone (h _ ((z.pow j).mul (.of_width w)) (by
    simp only [cls_mul (z.pow j) (.of_width w), add_dot, dot_add]
    linarith [V.cls_dot_nonneg (Z ^ j) H, V.cls_dot_nonneg H (Z ^ j), V.cls_dot_nonneg (Z ^ j) (Z ^ j)])) (inv_nonneg.2 j.cast_nonneg)
  rwa [e, smul_add, inv_smul_smul₀ (by positivity)] at this

variable (V) in
structure Below (Y X : Sys Ω) : Prop where
  top : V.Finite Y
  finite : V.Finite X
  covers (m : ℕ) : Sys.Covers V.const (2⁻¹ ^ m) (Y ^ m) (X ^ m)

theorem eventually_half_le (e : 0 < ε) : ∀ᶠ m : ℕ in atTop, 2⁻¹ ^ m ≤ ε :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) two_inv_lt_one).eventually_le_const e

theorem Below.le (h : Below V Y X) : V.cls X ≤ V.cls Y :=
  cls_le_of_eventually h.top fun _ e => (eventually_half_le e).mono fun m => (h.covers m).mono

theorem Below.mul (h : Below V Y X) (z : V.Finite Z) : Below V (Z * Y) (Z * X) :=
  ⟨z.mul h.top, z.mul h.finite, fun m => by simpa only [mul_pow] using (h.covers m).mul_left (z.over.pow m)⟩

def Piece (k : SubField Ω) (Z X : Sys Ω) : Prop := ∃ Q K : Sys Ω, Q.Over k k ∧ (Riemann.Splits k (Z * Q) X K ∨ Riemann.Splits k (Z * Q) K X)

theorem splits_map (φ : Hom V V') (y : Y.Over V.const V.field) (h : Riemann.Splits V.const Y X K) :
    Riemann.Splits V'.const (Y.map φ.emb.toPPoint) (X.map φ.emb.toPPoint) (K.map φ.emb.toPPoint) := by
  obtain ⟨N, A, C, c, l, rfl, rfl, rfl⟩ := h
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 y
  exact ⟨_, φ.emb A, _, φ.const c, φ.emb.mono (V.le c) (V.le n) l, (Sys.map_sys φ.emb.toPPoint (V.le n) a).symm,
    (Sys.map_sys φ.emb.toPPoint (V.le c) a).symm,
    ((Sys.map_sys φ.emb.toPPoint (V.le n) (Class.sup _ a (V.le c))).trans (congrArg (sys _) (φ.emb.map_sup a (V.le c)))).symm⟩

theorem Piece.map (h : Piece V.const Z X) (φ : Hom V V') (z : V.Finite Z) : Piece V'.const (Z.map φ.emb.toPPoint) (X.map φ.emb.toPPoint) := by
  obtain ⟨Q, K, q, h⟩ := h
  have o := q.mono le_rfl V.le
  exact ⟨_, _, Sys.over_sys.2 ⟨φ.const q.source, φ.const q.kernel, (Sys.over_sys.1 (φ.over o)).2.2⟩,
    Sys.map_mul φ.emb.toPPoint V.le z.over o ▸ h.imp (splits_map φ (z.over.mul o)) (splits_map φ (z.over.mul o))⟩

theorem exists_below (z : V.Finite Z) (s : 0 < σ) : ∃ T, ∀ X, Piece V.const Z X → σ ≤ X.rank → Below V T X := by
  obtain ⟨j, small⟩ := exists_pow_lt_of_lt_one (x := (4 : ℝ)⁻¹) (by simp) (sub_lt_self 1 (half_pos s))
  refine ⟨Z ^ j, fun X ⟨Q, K, q, h⟩ le => ?_⟩
  have y := z.mul (.const q)
  have cov := mul_one Z ▸ (V.one_covers q).mul_left z.over
  generalize Z * Q = Y at h y cov
  have p := y.over.pos
  obtain ⟨x, k, e, h⟩ : V.Finite X ∧ V.const K.source ∧ X.rank + K.rank = Y.rank ∧
      ∀ M Λ, 0 ≤ Λ → (X * M).raw V.const Λ + (K * M).raw V.const Λ ≤ (Y * M).raw V.const Λ := by
    obtain ⟨N, A, C, c, i, rfl, rfl, rfl⟩ | ⟨N, A, C, c, i, rfl, rfl, rfl⟩ := h
    · exact ⟨y.sub c i (by simpa using s.trans_le le), by simpa using y.over.source, by simp [Hulls.exc_sup_eq_sub_of_le i], fun M _ z => Sys.mul_add_quot c z i A M⟩
    · exact ⟨y.quot c i (by simpa using s.trans_le le), by simpa, by simp [Hulls.exc_sup_eq_sub_of_le i], fun M _ z => (add_comm ..).trans_le (Sys.mul_add_quot c z i A M)⟩
  have s1 : X.rank / Y.rank ≤ 1 := (div_le_one p).2 (by linarith [K.rank_nonneg])
  refine ⟨z.pow j, x, fun m => pow_mul Z j m ▸ ((cov.pow z.over y.over _).trans
    (covers_pow_of_share V.polarised_const_rich y.over.top x.over.top (div_pos x.over.pos p).le s1 (fun M m Λ l => ?_) _ m)).mono ?_⟩
  · have := (add_le_add le_rfl (mul_comm M K ▸ Sys.unnormalizedHull_le_mul V.polarised_const_rich m.source k l)).trans (h M Λ l)
    rw [(y.over.top.mul m).raw_eq_rank_mul_hull, (x.over.top.mul m).raw_eq_rank_mul_hull, m.raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_mul, eq_sub_of_add_eq' e] at this
    exact le_of_mul_le_mul_left (this.trans_eq' (by field_simp)) (mul_pos p m.pos)
  have : 0 ≤ 1 - X.rank / Y.rank / 2 := by linarith
  rw [mul_zero, zero_add, pow_mul, ← mul_pow]
  gcongr
  grw [← le.trans (le_div_self X.rank_nonneg p (Y.rank_le_size.trans Y.size_le_one)), small]; norm_num

variable (V) in
theorem eventually_compares (e : 0 < ε) (e1 : ε ≤ 1) (w : 0 < η) {η' : ℝ} (w' : 0 < η') (R : ℝ) : ∀ᶠ t in atTop, ∀ Z, V.Narrow Z (R * t) (ε / 16) →
    ∀ᶠ p in V.pads (η * t), ∀ᶠ q in V.pads (η' * t), ∀ X : Sys Ω, X.Over V.const V.field → Sys.Covers V.const (ε / 16) Z X →
      V.Compares ε (p.1 * X, p.2) q := by
  obtain ⟨r, r0, r1⟩ : ∃ r > 0, (1 + r * (η + 8 * R / ε)) ^ 2 ≤ 1 + ε / 4 :=
    (((show Continuous fun r : ℝ => (1 + r * (η + 8 * R / ε)) ^ 2 by fun_prop).tendsto 0).eventually_le_const (by simpa)).exists_gt
  obtain ⟨n, n0, a, b⟩ := ((eventually_gt_atTop 0).and ((V.eventually_pad_pow (ε := ε / 4) (by positivity) (mul_pos w r0)).and
    (V.eventually_pad_pow e (mul_pos w' r0)))).exists
  filter_upwards [(tendsto_id.atTop_div_const r0).eventually (a.and b), eventually_gt_atTop 0] with t ⟨a, b⟩ t0 Z ⟨_, G, g, cov⟩
  simp only [id, mul_assoc η, mul_assoc η', mul_div_cancel₀ _ r0.ne'] at a b
  have z : 0 < t / r / n := by positivity
  have := V.pads_neBot z
  obtain ⟨m, ⟨om, -⟩, a, b, c⟩ := ((V.pad_over z).and (a.and (b.and (V.bound (σ := ε / 8) (Λ := 2 * (t / r) ^ 2) n g (mul_pos w t0) z
    (by positivity) (by linarith) (by positivity))))).exists
  filter_upwards [V.pad_over (mul_pos w t0), a, c] with p ⟨op, p0⟩ a c
  refine b.mono fun q b X x cov' => ⟨_, _, (om.pow n).top, by positivity, ?_, b⟩
  dsimp only
  grw [mul_right_comm p.1, mul_left_comm 2, ((cov.trans cov').mul_left (op.mul (om.pow n))).hull_le (Λ := p.2 * (2 * (t / r) ^ 2)) (by positivity), c,
    ← Sys.hull_le_mul V.polarised_const_rich (op.mul (om.pow n)).source x (by positivity), ← a]
  linear_combination (norm := (apply le_of_eq; field)) p.2 * (t / r) ^ 2 * r1

theorem frequently_hull_le (y : V.Finite Y) (w : 0 < η) (l : 0 ≤ Λ) (lt : √(Λ * u) < c) : ∃ᶠ m : ℕ in atTop, ∀ᶠ p in V.pads (η * m), ∀ X, Below V Y X →
    V.cls (p.1 * X ^ m) ⬝ V.cls (p.1 * X ^ m) ≤ u * m ^ 2 → (p.1 * X ^ m).hull V.const (p.2 * m ^ 2 * Λ) / (p.2 * m ^ 2) < c := by
  by_contra! no
  have succ := (tendsto_add_atTop_nat 1).mono_left V.powers.le_atTop
  replace no := succ.eventually no
  simp only [Nat.cast_succ, ← V.powers_unit] at no
  have (j : ℕ) (z : 0 < (j : ℝ)⁻¹) : ∀ᶠ n in V.powers.𝒰, ∀ᶠ p in V.pads (η * V.powers.unit n), ∀ᶠ q in V.pads ((j : ℝ)⁻¹ * V.powers.unit n),
      ∀ X, Below V Y X → V.Compares (j : ℝ)⁻¹ (p.1 * X ^ (n + 1), p.2) q := by
    have z' : 0 < (j : ℝ)⁻¹ / 16 := by positivity
    obtain ⟨R, r⟩ := (rational_up y).exists_narrow z'
    filter_upwards [r, V.powers.large.eventually (eventually_compares V z j.cast_inv_le_one w z R), succ.eventually (eventually_half_le z')] with n r h s
    exact (h _ r).mono fun p h => h.mono fun q h X b => h _ (b.finite.over.pow _) ((b.covers _).mono s)
  obtain ⟨C, width⟩ := V.pad_width
  obtain ⟨p, bad, h, pad, width⟩ := ((pads_of_frequently no).and_eventually
    ((eventually_countable_forall.2 fun j => eventually_imp_distrib_left.2 fun z => pads_of_eventually (this j z)).and
      ((V.powers.eventually_isPad w).and (pads_of_eventually (.of_forall fun n => width _ (mul_pos w (V.powers.unit_pos n))))))).exists
  obtain ⟨X, bad⟩ := bad.choice
  have r : V.powers.Rational fun n => (p n).1 * X n ^ (n + 1) := pad.rational.mul (Y := fun n => X n ^ (n + 1)) <| Covers.rational
    (fun ε e => (bad.and (succ.eventually (eventually_half_le e))).mono fun n h => (h.1.1.covers _).mono h.2) (rational_up y)
    (bad.mono fun _ h => h.1.finite.over.pow _)
  refine lt.not_ge ((ge_of_tendsto (tendsto_hullIn r.over pad.pos l) (bad.mono fun _ h => h.2.2)).trans
    ((Family.hullIn_le_sqrt r pad.pos (fun ε e no => ?_) l).trans ?_))
  · obtain ⟨j, no, z, lt⟩ := (tendsto_inv_nat.eventually ((V.powers.eventually_iff_eventually_pads.1 no).and (Ioo_mem_nhdsGT e))).exists
    obtain ⟨n, no, h, o, p0, b, -⟩ := (no.and ((h j z).and (r.over.and (pad.pos.and bad)))).exists
    have := V.powers.pads_neBot z n
    obtain ⟨q, no, h, -, q0⟩ := (no.and (h.and (V.powers.pad_over z n))).exists
    exact no ((h _ b).sub o o (.refl o.source) p0 q0 e (mul_le_mul_of_nonneg_right lt.le o.pos.le))
  gcongr
  obtain ⟨A, a⟩ := exists_norm_le (V.cls Y)
  obtain ⟨B, b⟩ := V.exists_norm_cls_le
  refine le_of_forall_sub_le fun ε e => ?_
  obtain ⟨n, v, -, le, -⟩ := ((vol_le_cls (B := B * C * η + A) r (by
    filter_upwards [bad, width] with n ⟨x, _⟩ ⟨w, _⟩
    refine ⟨.mul (.of_width w) (x.finite.pow _), ?_⟩
    grw [cls_mul (.of_width w) (x.finite.pow _), cls_pow x.finite, norm_add_le, b _ _ w, norm_smul, a _ (nef_cls _) x.le, Real.norm_natCast]
    exact le_of_eq (by simp; ring)) e).and bad).exists
  exact le_of_mul_le_mul_right (v.trans le) (V.powers.sq_unit_pos n)

variable (φ : Hom V V') (l) in
def Follows (X : I → Sys Ω) (X' : Sys Ω') : Prop := ∀ M : Sys Ω, M.Over V.const V.field → ∀ (m : ℕ), ∀ Λ ≥ 0,
  ∀ c < (M.map φ.emb.toPPoint * X' ^ m).hull V'.const Λ, ∀ᶠ i in l, c ≤ (M * X i ^ m).hull V.const Λ

namespace Follows
variable {φ : Hom V V'} {X : I → Sys Ω} {X' : Sys Ω'} (h : Follows l φ X X')
include h

theorem mul (z : V.Finite Z) : Follows l φ (Z * X ·) (Z.map φ.emb.toPPoint * X') := fun M o m => by
  simpa only [mul_pow, mul_assoc, Sys.map_mul _ V.le o (z.over.pow m), Sys.map_pow _ V.le z.over] using h _ (o.mul (z.over.pow m)) m

variable (pads : ∀ η > 0, Tendsto (fun p => (p.1.map φ.emb.toPPoint, p.2)) (V.pads η) (V'.pads η)) (x : V'.Finite X') (b : ∀ᶠ i in l, Below V Y (X i))
include pads x b

theorem le_sq (lt : c < V'.cls X' ⬝ V'.cls X') : ∀ᶠ i in l, c ≤ V.cls (X i) ⬝ V.cls (X i) := by
  by_contra! no
  replace no := no.and_eventually b
  obtain ⟨_, c0, ⟨y, -⟩⟩ := no.exists
  replace c0 := (cls_dot_nonneg ..).trans_lt c0
  have vol := hasVolume x
  generalize V'.cls X' ⬝ V'.cls X' = v at lt vol
  have v0 := c0.trans lt
  obtain ⟨u, cu, uv⟩ := exists_between lt
  obtain ⟨d, ud, dv⟩ := exists_between ((Real.sqrt_lt' v0).2 (show v * u < v ^ 2 by nlinarith))
  obtain ⟨C, width⟩ := V.pad_width
  obtain ⟨A, a⟩ := exists_norm_le (V.cls Y)
  obtain ⟨B, norm⟩ := V.exists_norm_cls_le
  obtain ⟨η, vol, small, (w : 0 < η)⟩ := ((vol v v0.le _ (half_pos (sub_pos.2 dv))).and (((((by fun_prop :
    Continuous fun η => B * C * η * (B * C * η + 2 * A)).tendsto 0).eventually_le_const (u := u - c) (by simpa)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin)).exists
  obtain ⟨m, few, vol, m0⟩ := ((frequently_hull_le y w v0.le ud).and_eventually (vol.and (eventually_gt_atTop 0))).exists
  have z : 0 < η * m := by positivity
  have := V.pads_neBot z
  obtain ⟨p, few, vol, width, p0⟩ := (few.and (((pads _ z).eventually vol).and (width _ z))).exists
  have k : 0 < p.2 * m ^ 2 := by positivity
  obtain ⟨i, ⟨no, b⟩, many⟩ := (no.and_eventually (h p.1 (V.width_over width) m _ (mul_pos k v0).le (d * (p.2 * m ^ 2))
    ((lt_div_iff₀ k).1 (by linarith [(abs_le.1 vol).1, min_self v])))).exists
  refine (few _ b ?_).not_ge ((le_div_iff₀ k).2 many)
  have := (le_abs_self _).trans (abs_dot_le (V.cls p.1) (V.cls p.1 + (2 * m : ℝ) • V.cls (X i)))
  have n := norm _ _ width
  have n0 := (norm_nonneg _).trans n
  have a := a _ (nef_cls _) b.le
  have a0 := (norm_nonneg _).trans a
  grw [norm_add_le, norm_smul_of_nonneg (by positivity), a, n, n] at this
  simp only [cls_mul (.of_width width) (b.finite.pow m), cls_pow b.finite, dot_add, add_dot, dot_smul, smul_dot, dot_comm (V.cls (X i)) (V.cls p.1)] at this ⊢
  linear_combination this + (m : ℝ) ^ 2 * (small + no.le)

theorem le_dot (one : φ.scale = 1) (n : Nef ζ) : ∀ c < V'.cls X' ⬝ φ.cl ζ, ∀ᶠ i in l, c ≤ ζ ⬝ V.cls (X i) := by
  obtain ⟨A, a⟩ := exists_norm_le (V.cls Y)
  refine eventually_le_dot ((form (V'.cls X')).comp φ.cl) (b.mono fun _ b => a _ (nef_cls _) b.le) (fun Z z _ c (lt : c < V'.cls X' ⬝ φ.cl _) => ?_) n
  obtain ⟨j, large⟩ := exists_nat_gt (V.cls Y ⬝ V.cls Y / (2 * (V'.cls X' ⬝ φ.cl (V.cls Z) - c)))
  have j0 := large.trans_le' (div_nonneg (cls_dot_nonneg ..) (by linarith))
  rw [div_lt_iff₀ (by linarith)] at large
  have f := z.pow j
  filter_upwards [b, (h.mul f).le_sq (c := j ^ 2 * (V.cls Z ⬝ V.cls Z) + 2 * j * c + V.cls Y ⬝ V.cls Y) pads ((φ.finite f).mul x) (b.mono fun _ b => b.mul f) (by
    simp only [cls_mul (φ.finite f) x, ← φ.cl_cls f, cls_pow z, map_smul, dot_add, add_dot, dot_smul, smul_dot, Hom.cl_dot, one, dot_comm _ (V'.cls X')]
    linarith [V'.cls_dot_nonneg X' X'])] with i b le
  simp only [cls_mul f b.finite, cls_pow z, dot_add, add_dot, dot_smul, smul_dot, dot_comm _ (V.cls Z)] at le
  exact le_of_mul_le_mul_left (by linarith [b.le (X i), b.le Y, dot_comm (V.cls Y) (V.cls (X i))]) j0

end Follows
end SteinbergRankThree.Descent.Ultra
