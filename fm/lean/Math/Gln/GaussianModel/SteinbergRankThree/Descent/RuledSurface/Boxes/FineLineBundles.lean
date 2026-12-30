import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Flow
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.Absorption

noncomputable section
namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
open scoped Nat
variable {G : HaarGroup} (B : Base G) {X Y Z M : Sys B.Ω} {ξ : B.SurfaceClass} {ε η t v w Λ : ℝ} {m : ℕ}

def near (ξ : B.SurfaceClass) : Filter (Sys B.Ω) := comap B.V.cls (𝓝 ξ) ⊓ 𝓟 {X | B.V.Finite X}

theorem near_finite (ξ) : ∀ᶠ X in B.near ξ, B.V.Finite X := mem_inf_of_right (mem_principal_self _)

theorem tendsto_near (ξ) : Tendsto B.V.cls (B.near ξ) (𝓝 ξ) := tendsto_comap.mono_left inf_le_left

theorem near_neBot (n : Nef ξ) : (B.near ξ).NeBot := by
  have : ξ ∈ closure (B.V.cls '' {X | B.V.Finite X}) := by
    refine n.induction isClosed_closure fun X x t t0 => subset_closure ?_
    obtain ⟨m, l⟩ := exists_nat_gt t
    have p := t0.trans_lt l
    have y : ∀ a, B.V.Finite (![X ^ m, 1] a) := Fin.forall_fin_two.2 ⟨x.pow m, .one⟩
    obtain ⟨Y, h⟩ := Family.exists_mix (𝓕 := B.V.powers) (Y := fun a _ => ![X ^ m, 1] a) (p := ![t / m, 1 - t / m])
      (fun a => .of_forall fun _ => (y a).over) (Fin.forall_fin_two.2 ⟨div_nonneg t0 p.le, sub_nonneg.2 ((div_le_one p).2 l.le)⟩) (by simp)
    obtain ⟨n, h⟩ := h.exists
    exact ⟨_, .mix h y, by simp [cls_mix h y, cls_pow x, smul_smul, p.ne', cls_one]⟩
  rwa [near, ← map_neBot_iff B.V.cls, Filter.push_pull', map_principal, ← ClusterPt, ← mem_closure_iff_clusterPt]

theorem exists_covers (x : X.Over B.V.const B.V.field) (e : 0 < ε) : ∃ Y w, B.V.Width Y w ∧ Sys.Covers B.V.const ε Y X := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, p⟩ := Sys.over_sys.1 x
  obtain ⟨C, -, d, f⟩ := B.v.tower.exists_finite a (lt_min p (show 0 < ε / 4 * exc N A by positivity))
  rw [lt_min_iff] at d
  have near (A C : B.Ω.Sub Unit) : exc N A ≤ exc N C + dist C A := by grw [← excess_le_dist₂]; exact excess_triangle₄ ..
  have ac := near A C; have ca := near C A
  rw [dist_comm] at ac
  replace f := f N n (by linarith)
  obtain ⟨_, h⟩ := f.covered _ (half_pos e)
  obtain ⟨j, Y, y, c⟩ := ((tendsto_add_atTop_nat 1).eventually h).exists
  rw [pow_succ'] at c
  refine ⟨Y, _, y, fun M m Λ l => ?_⟩
  have h := (c.trans (Sys.covers_mul B.V.polarised_const_rich f.over (f.over.pow j))) M m Λ l
  have m0 := m.pos
  have r := Sys.mul_le_add_inf n m.source l A C
  grw [(x.top.mul m).raw_eq_rank_mul_hull, (f.over.top.mul m).raw_eq_rank_mul_hull, inf_le_right, excess_le_dist₂, dist_comm] at r
  simp only [Sys.rank_mul, Sys.rank_sys] at r
  have u := mul_le_mul (show exc N C - exc N A ≤ dist A C by linarith) ((f.over.top.mul m).hull_le l) (Sys.hull_nonneg l) dist_nonneg
  exact le_of_mul_le_mul_left (by linear_combination r + M.rank * u + exc N A * M.rank * h + 2 * Λ * M.rank * d.2.le) (mul_pos p m0)

namespace Flow
variable {B} (Φ : B.Flow)

def fine (t : ℝ) (m : ℕ) (X : Sys B.Ω) : Sys B.Ω := Φ.sys (Real.log (t / m)) (X ^ m)

def finePads (t : ℝ) (m : ℕ) (η : ℝ) : Filter (Sys B.Ω × ℝ) := Φ.pads (Real.log (t / m)) (η * m)

theorem finePads_le (t0 : 0 < t) (m0 : 0 < m) : Φ.finePads t m η ≤ B.V.pads (η * t) :=
  (Φ.pads_le ..).trans_eq (congrArg _ (by rw [Real.exp_log (by positivity)]; field))

theorem finePads_neBot (t) (m0 : 0 < m) (p : 0 < η) : (Φ.finePads t m η).NeBot := Φ.pads_neBot (by positivity) _

theorem finite_fine (x : B.V.Finite X) (t m) : B.V.Finite (Φ.fine t m X) := Φ.finite_sys (x.pow m) _

theorem fine_mul (x : B.V.Finite X) (y : B.V.Finite Y) : Φ.fine t m (X * Y) = Φ.fine t m X * Φ.fine t m Y := by
  rw [fine, mul_pow]; exact Φ.sys_mul (x.pow m).over (y.pow m).over

theorem width_fine (x : B.V.Width X w) (t0 : 0 < t) (m0 : 0 < m) : B.V.Width (Φ.fine t m X) (w * t) :=
  B.V.width_mono (Φ.width_sys (Surface.Var.Width.pow x m) _) (le_of_eq (by rw [Real.exp_log (by positivity)]; field))

theorem eventually_cls_fine (h : Φ.Scales ξ) (e : 0 < ε) : ∀ᶠ Z in B.near ξ, ∀ m > 0, ‖B.V.cls (Φ.fine 1 m Z) - ξ‖ ≤ ε := by
  obtain ⟨C, -, c⟩ := B.v.tower.timelike_H.exists_norm_le
  filter_upwards [B.near_finite ξ, (((show Continuous fun b => C * (2 * (B.H ⬝ (b - ξ)) ^ 2 - (b - ξ) ⬝ (b - ξ)) by fun_prop).tendsto _).comp
    (B.tendsto_near ξ)).eventually_le_const (u := ε ^ 2) (by simp [e])] with Z z l m m0
  have eq : B.V.cls (Φ.fine 1 m Z) - ξ = (m : ℝ) • Φ.cl (Real.log (1 / m)) (B.V.cls Z - ξ) := by
    rw [fine, Φ.cls_sys (z.pow m), cls_pow z, map_smul, map_sub, h, Real.exp_log (by positivity), smul_sub, one_div, smul_inv_smul₀ (by positivity)]
  refine le_of_sq_le_sq ((c _).trans (l.trans_eq' ?_)) e.le
  rw [eq, dot_smul, dot_smul, smul_dot, Φ.dot_cl, Φ.H_dot_cl, Real.exp_log (by positivity), show B.v.tower.H ⬝ B.v.tower.H = 1 by simp, Function.comp]
  field

theorem eventually_hull_fine (x : B.V.Finite X) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ m in atTop, ∀ t > 0, ∀ᶠ p in Φ.finePads t m η,
    |(p.1 * Φ.fine t m X).hull B.V.const (p.2 * (t ^ 2 * Λ)) / (p.2 * t ^ 2) - min (B.V.cls X ⬝ B.V.cls X) Λ| ≤ ε := by
  filter_upwards [hasVolume x Λ l ε e, self_mem_nhdsWithin] with η h (n : 0 < η)
  filter_upwards [h, eventually_gt_atTop 0] with m h m0 t t0
  refine eventually_map.2 ?_
  filter_upwards [h, B.V.pad_over (show 0 < η * m by positivity)] with p h o
  rwa [fine, ← Φ.sys_mul o.1 (x.pow m).over, Φ.hull_sys (o.1.mul (x.pow m).over), ← mul_assoc, Real.exp_log (by positivity),
    show p.2 / (t / m) ^ 2 * t ^ 2 = p.2 * m ^ 2 by field]

theorem incl_sys (i : Sys.Incl B.V.const ε X Y) (x : X.Over B.V.const B.V.field) (y : Y.Over B.V.const B.V.field) (s) :
    Sys.Incl B.V.const ε (Φ.sys s X) (Φ.sys s Y) := by
  obtain ⟨Q, N, A, N', A', q, q0, e, rfl, le, d, g⟩ := i
  have o := Sys.over_const (F := B.V.field) q q0
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 (e ▸ x.mul o)
  obtain ⟨n', a', -⟩ := Sys.over_sys.1 y
  replace n : B.v.field N := B.V.le n; replace n' : B.v.field N' := B.V.le n'
  change B.v.field _ at a a'
  let σ := (Φ.fn s).emb
  have r : (Φ.sys s (Maass.sys N' A')).rank = _ := Sys.rank_map σ B.V.le y
  refine ⟨σ Q, σ N, σ A, σ N', σ A', (Φ.fn s).const q, ?_, ?_, (Sys.map_sys σ.toPPoint n' a').symm, σ.mono n n' le, ?_, ?_⟩
  · exact fun z => q0 (rk_eq_zero.1 (by rw [← σ.rk_eq (B.V.le q), z, rk_bot]))
  · have := congrArg (Φ.sys s) e
    rw [Φ.sys_mul x o] at this
    simpa [sys, Sys.map_sys _ n a, Sys.map_sys (F := B.v.field) _ (B.V.le q) (Class.bot _)] using this
  · rwa [r, ← σ.map_inf n a, ← σ.map_inf n a', σ.dist_eq (by in_class) (by in_class)]
  · rwa [r, ← σ.map_sup n a', σ.exc_apply_apply n' (by in_class)]

theorem hull_pow_le_hull_pow_add_of_roof {R P : Sys B.Ω} {u c s : ℝ} (r : B.V.IsRoof R X Z) (x : B.V.Finite X) (z : B.V.Finite Z) (p : P.Over B.V.const B.V.field)
    (o : M.Over B.V.const B.V.field) (u0 : 0 < u) (l : 0 ≤ Λ) (h : (P * R ^ m).hull B.V.const (2 * u) ≤ (P * Z ^ m).hull B.V.const u + c) :
    (Φ.sys s P * Φ.sys s (X ^ m) * M).hull B.V.const Λ ≤ (Φ.sys s P * Φ.sys s (Z ^ m) * M).hull B.V.const Λ + c * (Λ / u + M.size / M.rank) := by
  have ox := p.mul (x.pow m).over; have oz := p.mul (z.pow m).over; have or := p.mul (r.finite.pow m).over
  have i {Y} (y : Sys.Incl B.V.const 0 Y R) (j : ℕ) : Sys.Incl B.V.const 0 (Y ^ j) (R ^ j) := by
    induction j with
    | zero => rw [pow_zero, pow_zero]; exact .refl ..
    | succ j k => rw [pow_succ, pow_succ]; exact (k.mul y le_rfl).mono (by simp)
  rw [← Φ.sys_mul p (x.pow m).over, ← Φ.sys_mul p (z.pow m).over]
  rw [← Φ.hull_sys (s := s) or, ← Φ.hull_sys (s := s) oz] at h
  linear_combination (Φ.incl_sys ((i r.left m).mul_left P) ox or s).covers B.V.polarised_const_rich (Φ.over_sys ox s) (Φ.over_sys or s) M o.top Λ l +
    hull_mul_le_of_fills B.V.polarised_const_rich (Φ.incl_sys ((i r.right m).mul_left P) oz or s) (Φ.over_sys oz s) (Φ.over_sys or s) o u0 l h

theorem eventually_finePads_one {P : Sys B.Ω × ℝ → Prop} (m0 : 0 < m)
    (h : ∀ᶠ p in B.V.pads (η * m), P (Φ.sys (Real.log (1 / m)) p.1, p.2 * m ^ 2)) : ∀ᶠ p in Φ.finePads 1 m η, P p := by
  rw [finePads, pads, eventually_map, Real.exp_log (by positivity)]
  simpa only [one_div, inv_pow, div_inv_eq_mul] using h

theorem exists_le_fine (x : B.V.Finite X) (z : B.V.Finite Z) (le : B.V.cls X ≤ B.V.cls Z) (big : 0 < B.V.cls Z ⬝ B.V.cls Z)
    (o : M.Over B.V.const B.V.field) (l : 0 ≤ Λ) (e : 0 < ε) : ∃ m > 0, ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ j in atTop, ∀ᶠ p in Φ.finePads 1 (m * j) η,
      (p.1 * Φ.fine 1 (m * j) X * M).hull B.V.const (p.2 * Λ) ≤ (p.1 * Φ.fine 1 (m * j) Z * M).hull B.V.const (p.2 * Λ) + p.2 * ε := by
  have small (v s : ℝ) : ∃ δ > 0, ∀ κ > 0, κ * (3 * δ) * (κ * Λ / (κ * v) + s) ≤ κ * ε :=
    (exists_pos_mul_lt e (3 * (Λ / v + s))).imp fun δ d => ⟨d.1, fun κ k => by rw [mul_div_mul_left _ _ k.ne']; linear_combination κ * d.2.le⟩
  obtain ⟨δ, d0, d⟩ := small (B.V.cls Z ⬝ B.V.cls Z) (M.size / M.rank)
  obtain ⟨m, m0, R, r, vol⟩ := exists_isRoof_self_intersection_le x z le big (lt_add_of_pos_right _ d0)
  have eq : B.V.cls (Z ^ m) ⬝ B.V.cls (Z ^ m) / m ^ 2 = B.V.cls Z ⬝ B.V.cls Z := by
    rw [cls_pow z, dot_smul, smul_dot, ← mul_assoc, ← sq, mul_div_cancel_left₀ _ (by positivity)]
  have sum {a b κ u v : ℝ} (k : 0 < κ) (l : u ≤ v + δ) (x : a ≤ κ * (min u (2 * v) + δ)) (y : κ * (min v v - δ) ≤ b) : a ≤ b + κ * (3 * δ) := by
    rw [min_self] at y; linear_combination x + y + κ * (min_le_left u (2 * v) + l)
  refine ⟨m, m0, ?_⟩
  have a := eventually_hull_mem r.finite m0 (Λ := 2 * (B.V.cls Z ⬝ B.V.cls Z)) (by linarith only [big]) d0
  refine (a.and (eventually_hull_mem (z.pow m) m0 big.le d0)).mono fun η ⟨a, b⟩ => ?_
  refine (a.and (b.and (eventually_gt_atTop 0))).mono fun j ⟨a, b, j0⟩ => ?_
  refine Φ.eventually_finePads_one (mul_pos m0 j0) ?_
  refine (a.and b).mono fun p ⟨⟨⟨op, k0⟩, _, a⟩, _, b, _⟩ => ?_
  rw [eq] at b
  rw [mul_left_comm] at a
  rw [fine, fine, pow_mul, pow_mul]
  exact le_add_of_le_add_left (Φ.hull_pow_le_hull_pow_add_of_roof r (x.pow m) (z.pow m) op o (mul_pos k0 big) (mul_nonneg k0.le l) (sum k0 vol a b)) (d _ k0)

theorem eventually_le_fine (x : B.V.Finite X) (z : B.V.Finite Z) (le : B.V.cls X ≤ B.V.cls Z) (big : 0 < B.V.cls Z ⬝ B.V.cls Z)
    (o : M.Over B.V.const B.V.field) (l : 0 ≤ Λ) (e : 0 < ε) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ᶠ p in Φ.finePads 1 n ! η,
      (p.1 * Φ.fine 1 n ! X * M).hull B.V.const (p.2 * Λ) ≤ (p.1 * Φ.fine 1 n ! Z * M).hull B.V.const (p.2 * Λ) + p.2 * ε := by
  obtain ⟨m, m0, h⟩ := Φ.exists_le_fine x z le big o l e
  refine h.mono fun η h => ?_
  refine ((factorial_tendsto_atTop.eventually ((Nat.tendsto_div_const_atTop m0.ne').eventually h)).and (eventually_ge_atTop m)).mono fun n ⟨h, l⟩ => ?_
  rwa [Nat.mul_div_cancel' (Nat.dvd_factorial m0 l)] at h

theorem exists_absorb (ξ : B.SurfaceClass) (l : 0 ≤ Λ) (e : 0 < ε) : ∃ δ > 0, ∀ᶠ Z in B.near ξ, ∀ᶠ m in atTop, ∀ t > 0, ∀ Y, B.V.Width Y (δ * t) →
    ∀ θ ∈ Set.Ioc 0 (δ * t), ∀ᶠ q in B.V.pads θ, (q.1 * Y * Φ.fine t m Z).hull B.V.const (q.2 * (t ^ 2 * Λ)) ≤ q.2 * (t ^ 2 * (ξ ⬝ ξ + ε)) := by
  obtain ⟨γ, g0, g⟩ := exists_pos_mul_lt e (2 + Λ)
  obtain ⟨δ, d0, control⟩ := B.exists_control g0
  have sq : Continuous fun a : B.SurfaceClass => a ⬝ a := by fun_prop
  obtain ⟨s, s0, small⟩ := (((show Continuous fun s : ℝ => (s • B.H + ξ) ⬝ (s • B.H + ξ) by fun_prop).tendsto 0).eventually_lt_const
    (u := ξ ⬝ ξ + γ) (by simpa)).exists_gt
  have := B.V.pads_neBot s0
  have lim := B.v.tower.tendsto_pads s0
  obtain ⟨⟨r, _⟩, wr, lo, hi⟩ := ((B.eventually_width (show s < (1 + δ) * s by nlinarith)).and
    ((((sq.tendsto _).comp lim).eventually_const_lt (u := (1 - δ / 2) * s ^ 2) (by simp; nlinarith [mul_pos d0 (mul_pos s0 s0)])).and
      (((sq.tendsto _).comp (lim.add_const ξ)).eventually_lt_const small))).exists
  have fr : B.V.Finite r := .of_width wr
  refine ⟨δ * s, by positivity, ?_⟩
  filter_upwards [B.near_finite ξ, ((sq.tendsto _).comp ((B.tendsto_near ξ).const_add _)).eventually_le_const hi] with Z z hi
  obtain ⟨η, a, b, η0, η1⟩ := ((Φ.eventually_hull_fine fr (sq_nonneg s) (ε := δ / 2 * s ^ 2) (by positivity)).and
    ((Φ.eventually_hull_fine (fr.mul z) l g0).and (Ioc_mem_nhdsGT (mul_pos d0 s0)))).exists
  filter_upwards [a, b, eventually_gt_atTop 0] with m a b m0 t t0 Y y θ θ1
  rw [mul_assoc] at y θ1
  have := Φ.finePads_neBot t m0 η0
  obtain ⟨p, a, b, ⟨-, p0⟩, c⟩ := ((a t t0).and ((b t t0).and (((B.V.pad_over (mul_pos η0 t0)).and (control _ (mul_pos s0 t0) (η * t)
    ⟨by positivity, by grw [η1, mul_assoc]⟩ θ θ1 _ Y (mul_assoc _ s t ▸ Φ.width_fine wr t0 m0) y)).filter_mono (Φ.finePads_le t0 m0)))).exists
  have k0 : 0 < p.2 * t ^ 2 := by positivity
  replace a := (abs_le.1 a).1; replace b := (abs_le.1 b).2
  dsimp only [Function.comp] at lo hi c
  grw [← le_min lo.le (show _ ≤ s ^ 2 by nlinarith [mul_pos d0 (pow_pos s0 2)]), le_sub_iff_add_le, le_div_iff₀ k0] at a
  rw [cls_mul fr z, Φ.fine_mul fr z, ← mul_assoc p.1] at b
  grw [min_le_left, hi] at b
  filter_upwards [c (by rw [mul_comm s, mul_pow]; linarith), B.V.pad_over θ1.1] with q c ⟨_, q0⟩
  grw [← div_le_iff₀' q0, c _ (Φ.finite_fine z t m).over _ (by positivity), ← g]
  linear_combination (norm := (apply le_of_eq; field)) t ^ 2 * b

end Flow
end SteinbergRankThree.Descent.Base
