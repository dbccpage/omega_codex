import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.GoodPlaces
import Gln.GaussianModel.TensorProducts.FibreProduct.ToricInequalities.ClosedCondition

noncomputable section
namespace FormsAsCovers.Summit.Square
open Grand FormsAsCovers.Graph Filter Topology NumberField
open Grand.Limit hiding Tame
open FormsAsCovers.Tube (view)
open GaussianTensorProducts.Product.Equation (Tends seen_std covol_std)

variable {n : ℕ} {P : Type} [Divisors P] {l : Filter P} {s u : P → ℝ} {x : P} {c : P → Chain n}

section
open FormsAsCovers.Tests.Flat FormsAsCovers.Tube

theorem exists_label (t : Tends l s x) (U : IsUnits c) (z : ∀ᶠ p in l, (c p).z = 0) (st : Stays (c x)) : ∃ g : P → Tests.Flat.Label n, Tendsto g l (𝓝 std) ∧
    (∀ᶠ p in l, Stays (Tests.Flat.seen (c p) (g p))) ∧ ∀ {v w}, v ≠ 0 → w ≠ 0 → letI f (c : Chain n) := duration c + age c v + age c.mirror w
      Tendsto (fun p => s p * f (Tests.Flat.seen (c p) (g p))) l (𝓝 (f (c x))) := by
  have patch : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ g : P → Tests.Flat.Label n, g x = std ∧ (∀ p h, dist h std ≤ ε → Stays (Tests.Flat.seen (c p) h) → g p = h) ∧
      ∀ᶠ p in l, dist (g p) std ≤ 2 * ε ∧ Stays (Tests.Flat.seen (c p) (g p)) := by
    filter_upwards [U.exists_patch, self_mem_nhdsWithin] with ε ⟨A, g, div, near, _, e⟩ (pos : 0 < ε)
    obtain ⟨a, b⟩ := e x std (by simpa using pos.le) (by rwa [seen_std])
    exact ⟨g, a, fun p h d s => (e p h d s).1,
      (z.and (t.eventually_pos div (by rw [b, seen_std]; exact st.duration_pos))).mono fun _ m => ⟨near.dist_le m, near.stays m⟩⟩
  obtain ⟨δ, ⟨g, centre, same, -⟩, pos : 0 < δ⟩ := (patch.and self_mem_nhdsWithin).exists
  have near {r : ℝ} (h : 0 < r) : ∀ᶠ p in l, dist (g p) std ≤ r ∧ Stays (Tests.Flat.seen (c p) (g p)) := by
    obtain ⟨ε, ⟨k, -, -, e⟩, a, b⟩ := (patch.and ((eventually_small 2 h).and (eventually_small 2 pos))).exists
    exact e.mono fun p ⟨d, s⟩ => same p _ (d.trans b) s ▸ ⟨d.trans a, s⟩
  have lim : Tendsto g l (𝓝 std) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ h => (near h).mono fun _ => And.left
  refine ⟨g, lim, (near pos).mono fun _ => And.right, fun v w => ?_⟩
  have ne (i) : (Pi.single i 1 : Fin n → ℤ) ≠ 0 := by simp
  obtain ⟨ε, ⟨a, b⟩, pos⟩ := (((U.concave_stop v).and (eventually_all.2 fun j => U.flat_mirror w (ne j))).and self_mem_nhdsWithin).exists
  have N : Near c ε {p | dist (g p) std ≤ ε ∧ Stays (Tests.Flat.seen (c p) (g p))} g := ⟨And.left, And.right⟩
  have vol := covol_std (n := n) ▸ contDiffAt_covol.continuousAt.tendsto.comp lim
  have k := (t.convexAt (a _ _ N) (near pos) (by simpa [centre, seen_std, st] using le_of_lt pos)).neg.add <| vol.mul <|
    t.convexAt (convexAt_age (fun _ m => (N.stays m).mirror) (fun _ => inv_nonneg.2 (abs_nonneg _)) fun j => (b j _ _ N).1) (near pos)
      (by simpa [centre, seen_std, st] using le_of_lt pos)
  refine (k.congr' ((vol.eventually_ne one_ne_zero).mono fun p (z : covol (g p) ≠ 0) => ?_)).mono_right (congrArg 𝓝 ?_).le
  · simp only [Function.comp_apply, ← covol.eq_1]; field_simp
  · simp only [← covol.eq_1]; simp [centre, seen_std, covol_std]

theorem not_stays {c : Chain n} (z : ∀ φ, c.G φ = 0) : ¬Stays c := fun st => by
  let _ : Divisors Unit := {
    majorant := 1, units := ⊥, cone := {u | 0 ≤ u ()}, nonempty := ⟨()⟩, majorant_pos _ := one_pos, majorant_mem := zero_le_one (α := ℝ)
    unit_mem := by simp, exists_le {u} _ := ⟨|u ()|, by simp⟩, add_mem := add_nonneg (α := ℝ), smul_mem := mul_nonneg (α := ℝ)
    sup_mem a _ := le_sup_of_le_left (α := ℝ) a
    limit_mem {u} h := le_of_forall_pos_le_add (α := ℝ) fun ε p => let ⟨v, (a : 0 ≤ v ()), b⟩ := h ε p; by have := b (); simp at this; grind }
  have : NeZero n := ⟨c.dim_ne_zero⟩
  have U : IsUnits fun _ : Unit => c := ⟨fun φ => funext fun _ => z φ, 0, 0, by simp [z]⟩
  obtain ⟨ε, a, pos : 0 < ε⟩ := ((U.concave_stop (t := 1) one_ne_zero).and self_mem_nhdsWithin).exists
  obtain ⟨v, k : 0 ≤ v (), e⟩ := a .univ (fun _ => std) ⟨by simp [pos.le], by simp [seen_std, st]⟩
  have := @e () trivial
  simp only [seen_std] at this
  linarith [st.duration_pos, st.age_nonneg 1]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]

theorem tendsto_graph [RankOne n] (t : Tends l s x) (h : IsChains c) {σ : P → ℝ} {a} (lim : Tendsto σ l (𝓝 a)) (ne : ∀ᶠ p in l, graph (c p) (σ p) ≠ 0) :
    Tendsto (fun p => s p * graph (c p) (σ p)) l (𝓝 (graph (c x) a)) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  have apart {p y y'} (i : dist y a < 4⁻¹) (j : dist y' a < 4⁻¹) (z : graph (c p) y' ≠ 0) (e : y ≠ y') : graph (c p) y = 0 :=
    not_not.1 fun k => e (GraphBandOrders.graph_apart (h.fixed p) k z ((dist_triangle_right y y' a).trans_lt (by linarith)))
  obtain ⟨r, pos, le, alone⟩ : ∃ r > 0, r ≤ 4⁻¹ ∧ ∀ y ≠ a, dist y a < r → graph (c x) y = 0 := by
    by_cases! k : ∀ y ≠ a, dist y a < 4⁻¹ → graph (c x) y = 0
    · exact ⟨_, by norm_num, le_rfl, k⟩
    obtain ⟨y, ne, d, z⟩ := k
    exact ⟨_, dist_pos.2 ne, d.le, fun _ _ i => apart (i.trans d) d z fun e => i.ne (by rw [e])⟩
  let ψ : ContDiffBump a := ⟨r / 2, r, half_pos pos, half_lt_self pos⟩
  have sum {c : Chain n} {y} (d : dist y a ≤ r / 2) (k : ∀ y' ≠ y, dist y' a < r → graph c y' = 0) : band c ψ = graph c y := by
    rw [band, tsum_eq_single y fun y' ne => mul_eq_zero.2 ((lt_or_ge _ _).imp (k y' ne) ψ.zero_of_le_dist), ψ.one_of_mem_closedBall d, mul_one]
  obtain ⟨H, _, convex, -, e⟩ := h.flatOn_finite_band ψ.contDiff ψ.hasCompactSupport
  have fin := ne.mono fun p z => isFinite_of_graph (h.fixed p) z
  have k : GaussianTensorProducts.IsChains c := ⟨h.unit, h.bound⟩
  rw [(sum ((dist_self a).trans_le (half_pos pos).le) alone).symm.trans
    (e x ⟨t.sharp k (fin.mono fun _ => And.left), t.sharp (c := fun p => (c p).mirror) k.mirror (fin.mono fun _ => And.right)⟩).1]
  refine (t.tendsto convex.isDivisor).congr' ?_
  filter_upwards [ne, fin, Metric.tendsto_nhds.1 lim _ (half_pos pos)] with p z fin d
  have near : dist (σ p) a < 4⁻¹ := (d.trans (half_lt_self pos)).trans_le le
  exact congrArg _ ((e p fin).1.symm.trans (sum d.le fun _ e i => apart (i.trans_le le) near z e))

theorem mem_tropical [l.NeBot] (t : Tends l s x) {pr : P → Pair n} (h : IsChains (pr · |>.chain)) (k : IsChains (pr · |>.det))
    (o : ∀ᶠ p in l, (pr p).chain.z = 0 ∧ pr p ∈ tropical n) : pr x ∈ tropical n := fun g m st => by
  have U := Infinity.Patch.HasUnits.moved ⟨h.unit, h.bound⟩ (g * 𝔸.ratGL (coords n).mat)⁻¹
  obtain ⟨f, lim, stays, w⟩ := exists_label t (c := fun p => view (pr p).chain g) ⟨U.1, U.2⟩ (o.mono fun _ z => by simpa using z.1) st
  replace w (i) : Tendsto (fun p => s p * term (Tests.Flat.seen (view (pr p).chain g) (f p)) i) l (𝓝 (term (view (pr x).chain g) i)) := w (by simp) (by simp)
  have twice : ∀ᶠ p in l, Twice (graph (pr p).det (position (g * frameOf (f p)))) (term (Tests.Flat.seen (view (pr p).chain g) (f p))) := by
    filter_upwards [o, stays, lim.eventually eventually_linear] with p o s lin
    simpa only [view_frameOf, s, forall_const] using o.2 _ (mul_mem m (lin _ (pr p).fixed g m s))
  have cont : Continuous fun a => position (g * a) := ((𝔸.continuous_absDet.comp (continuous_const.mul continuous_id)).log fun _ => (𝔸.absDet_pos _).ne').neg
  have τ := tendsto_graph t k ((cont.tendsto' 1 (position g) (by simp)).comp (tendsto_frameOf.comp lim)) <| by
    filter_upwards [twice, stays] with p ⟨⟨i, a⟩, _⟩ s
    exact (a.trans_lt' (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg s.duration_pos (s.age_nonneg _)) (s.mirror.age_nonneg _))).ne'
  refine ⟨?_, fun j lt => ?_⟩ <;> by_contra! no
  · obtain ⟨p, ⟨⟨i, a⟩, -⟩, b⟩ := (twice.and (eventually_all.2 fun i => τ.eventually_lt (w i) (no i))).exists
    exact a.not_gt (lt_of_mul_lt_mul_left (b i) (t.pos p).le)
  · obtain ⟨p, a, b, e⟩ := (twice.and (((w j).eventually_lt τ lt).and
      (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun ne => (w j).eventually_lt (w i) (no i ne)))).exists
    obtain ⟨i, ne, a⟩ := a.lt j (lt_of_mul_lt_mul_left b (t.pos p).le)
    exact a.not_gt (lt_of_mul_lt_mul_left (e i ne) (t.pos p).le)

end

open Infinity Infinity.Patch FormsAsCovers.Boundary.Leaf
open Complex (normSq)

theorem isDivisor_z (h : HasUnits c) : IsDivisor fun p => (c p).z :=
  have d : IsDivisor fun p => (c p).anomaly 2 := .of_unit (h.unit _)
  ((d.neg.max .zero).const_mul (Real.log 2)⁻¹).congr fun _ => by rw [Chain.z, inv_mul_eq_div]

theorem isDivisor_z' (h : HasUnits c) : IsDivisor fun p => (c p).mirror.z :=
  have U := Tests.Flat.IsUnits.mirror (c := c) ⟨h.1, h.2⟩; isDivisor_z ⟨U.1, U.2⟩

theorem tendsto_div (t : Tends l s x) {v} (a : IsDivisor u) (b : IsDivisor v) (z : v x ≠ 0) : Tendsto (fun p => u p / v p) l (𝓝 (u x / v x)) :=
  ((t.tendsto a).div (t.tendsto b) z).congr fun p => mul_div_mul_left _ _ (t.pos p).ne'

theorem exists_open [NeZero n] {k : ℕ} [NeZero k] (K : Complexify n k) : ∃ δ > 0, ∀ {P : Type} [Divisors P] {l s x} {c : P → Chain n} {b}, Tends l s x → HasUnits c →
    (∀ p, IsComplex K (c p)) → InPatch (c x) δ b → ∃ f : P → ℝ, Tendsto f l (𝓝 (f x)) ∧ ∀ᶠ p in l ⊔ pure x,
      4⁻¹ < (c p).z / (c p).mirror.z ∧ f p ∈ Set.Ioc 0 ((c p).z / (c p).mirror.z) ∧ ∀ κ, IsWeak (c p) κ ↔ (c p).z / (c p).mirror.z ≤ (1 + κ ^ 2) * f p := by
  obtain ⟨ρ, L, M, pol⟩ := exists_polarises k 2
  obtain ⟨C, pC, comp⟩ := exists_comparable K
  obtain ⟨ε₀, p₀, leaf⟩ := exists_leaf K
  obtain ⟨ε, pε, l₀, good⟩ := ((eventually_le_nhds p₀).and (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually (eventually_leafPatch k pol.pos))).exists_gt
  obtain ⟨δ, q, A, tent⟩ := exists_tent' n pε
  refine ⟨min ε (min δ (Real.exp (-A - 1))), by positivity, fun {P _ l s x c b} t hc complex h => ?_⟩
  have hy := fin_single_mem b
  obtain ⟨_, _, tent⟩ := tent hc
  obtain ⟨D, H, dom, -, -, low, high⟩ := tent (M + 1) _ hy
  obtain ⟨_, -, d⟩ := pol.smooth (fun y => ‖(Matrix.of y.1).det‖ ^ 2) (.norm_sq ℂ (by simp only [Matrix.det_apply', Matrix.of_apply]; fun_prop))
  obtain ⟨u, cu, eu⟩ := hc.leafConvex hy K (d _ M.le_succ).1
  obtain ⟨v, cv, ev⟩ := hc.leafConvex hy K (d _ M.le_succ).2
  have cells : HasCells b (M + 1) fun i => b.fin (Pi.single i 1) := fun _ => by simp
  have key {p b'} (m : InPatch (c p) ε b') (cells : HasCells b' (M + 1) fun i => b.fin (Pi.single i 1)) : letI f := 2⁻¹ * (u p - v p) / (c p).z
      (c p).mirror.z ≤ 5 / 4 * (c p).z ∧ 4⁻¹ < (c p).z / (c p).mirror.z ∧ f ∈ Set.Ioc 0 ((c p).z / (c p).mirror.z) ∧
        ∀ κ, IsWeak (c p) κ ↔ (c p).z / (c p).mirror.z ≤ (1 + κ ^ 2) * f := by
    obtain ⟨y, r⟩ := leaf (complex p) (m.mono l₀)
    obtain ⟨mem, l⟩ := good y ((comp r).2.1 _ m) (r.tame m.1)
    have := m.1.z_pos
    rw [show 2⁻¹ * (u p - v p) / (c p).z = ‖detAt y‖ ^ 2 by
      rw [eu p y mem ⟨_, m.1, r, cells⟩, ev p y mem ⟨_, m.1, r, cells⟩]; simp only [Infinity.coords, detAt]; field]
    rw [← r.length m.1, ← Complex.sq_norm, ← Complex.sq_norm]
    refine ⟨?_, by nlinarith, ⟨by positivity, by simp⟩, fun κ => by rw [isWeak_iff r m.1, one_add_mul, add_le_add_iff_left]⟩
    grw [r.mirror_z m.1 (norm_pos_iff.1 (by linarith)), ← l, ← sq_nonneg ‖yAt _‖, div_le_iff₀ (by positivity)]; linarith
  have z := h.1.z_pos
  have here := key (h.mono (min_le_left ..)) cells
  refine ⟨_, tendsto_div t ((cu.isDivisor.sub cv.isDivisor).const_mul 2⁻¹) (isDivisor_z hc) z.ne', ?_, here.2⟩
  filter_upwards [t.eventually_pos (isDivisor_z hc) z, t.eventually_pos (((isDivisor_z hc).const_mul (3 / 2)).sub (isDivisor_z' hc)) (by linarith [here.1]),
    t.eventually_pos ⟨H, dom⟩ (by nlinarith [low x b (h.mono (by simp)) cells, (Real.log_le_iff_le_exp (y := -A - 1) (rho_pos h.1)).2 (h.small.trans (by simp))])] with p a e d
  obtain ⟨_, m, cells, -⟩ := high p a (sub_pos.1 e).le d.le
  exact (key m cells).2

variable [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
include hi two

omit [NeZero n] in
theorem exists_modulus (t : Tends l s x) {c : P → Chain (base n)} (h : IsChains c) (big : 4⁻¹ < (c x).z / (c x).mirror.z) :
    ∃ f : P → ℝ, Tendsto f l (𝓝 (f x)) ∧ ∀ᶠ p in l ⊔ pure x, f p ≤ (c p).z / (c p).mirror.z ∧
      ∀ κ, IsWeak (c p) κ ↔ (c p).z / (c p).mirror.z ≤ (1 + κ ^ 2) * f p := by
  obtain ⟨K, points⟩ := exists_base_points hi two
  have hc : HasUnits c := ⟨h.unit, h.bound⟩
  set r := fun p => (c p).z / (c p).mirror.z with hr
  have pos {p} (l : 4⁻¹ < r p) : 0 < (c p).z ∧ 0 < (c p).mirror.z := (div_pos_iff.1 (l.trans' (by simp))).resolve_right fun k => k.1.not_ge (c p).z_nonneg
  have lim : Tendsto r l (𝓝 (r x)) := tendsto_div t (isDivisor_z hc) (isDivisor_z' hc) (pos big).2.ne'
  choose! y rep using fun p (l : 4⁻¹ < r p) => exists_comm.1 (points _ (h.fixed p) (pos l).1 (pos l).2)
  have len {p} (l : 4⁻¹ < r p) : ‖(y p).1 0 0‖ ^ 2 + ‖(y p).2.1 0 * (y p).2.2 0‖ ^ 2 = r p := by
    obtain ⟨_, hb, k⟩ := rep p l
    simpa [detAt, detSigma, ← Complex.sq_norm, dotProduct, mul_comm, view_one_mirror_z] using k.length hb
  refine ⟨fun p => ‖(y p).1 0 0‖ ^ 2, ?_, (eventually_sup.2 ⟨lim.eventually_const_lt big, (eventually_pure (a := x)).2 big⟩).mono fun p l =>
    ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans (len l).le, fun κ => ?_⟩⟩
  swap
  · obtain ⟨_, hb, k⟩ := rep p l
    refine (isWeak_smul.symm.trans (isWeak_iff k hb)).trans ?_
    rw [show (c p).z / (c p).mirror.z = _ from (len l).symm, one_add_mul, add_le_add_iff_left]; simp [detAt, detSigma, dotProduct, mul_comm]
  let g p := Patch.zonal false (‖(y p).1 0 0‖ ^ 2) (‖(y p).2.1 0 * (y p).2.2 0‖ ^ 2)
  have e {p} (l : 4⁻¹ < r p) : (g p * r p ^ 3 + r p) / 2 = ‖(y p).1 0 0‖ ^ 2 := by
    simp only [g, Patch.zonal, len l]; rw [div_mul_cancel₀ _ (by positivity), ← len l]; ring
  beta_reduce
  rw [← e big]
  refine (((Tendsto.mul (Metric.tendsto_nhds.2 fun ε o => ?_) (lim.pow 3)).add lim).div_const 2).congr' ((lim.eventually_const_lt big).mono fun _ => e)
  obtain ⟨φ, a, b, bump, zero, near⟩ := exists_zonal false (show 0 < ε / 3 by positivity)
  have close {p} (l : 4⁻¹ < r p) : |g p - (a * ((view (c p) 1).G (Test.cell (K.schwartz bump) 0 1) / (c p).z) + b)| ≤ ε / 3 := by
    obtain ⟨_, hb, k⟩ := rep p l
    rw [show (view (c p) 1).G (Test.cell (K.schwartz bump) 0 1) = (c p).z * cellGreen 1 0 φ (y p) by
      simpa [← Pi.zero_def] using (k.green_eq hb bump zero one_ne_zero 0).2, mul_div_cancel_left₀ _ (pos l).1.ne']
    exact near (y p) (by simpa [funext_iff] using (k.tame hb).p_ne) (len l ▸ l.le)
  filter_upwards [lim.eventually_const_lt big, Metric.tendsto_nhds.1 ((tendsto_div t (u := fun p => (view (c p) 1).G (Test.cell (K.schwartz bump) 0 1))
    (.of_unit ((hc.moved _).unit _)) (isDivisor_z hc) (pos big).1.ne').const_mul a) (ε / 3) (by positivity)] with p l d
  have u := abs_le.1 (close l); have v := abs_le.1 (close big); replace d := abs_lt.1 d
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem exists_weak {η : ℝ} (pos : 0 < η) : ∃ ε > 0, ∀ {P : Type} [Divisors P] {l : Filter P} [l.NeBot] {s x} {pr : P → Pair n}, Tends l s x → IsChains (pr · |>.chain) →
    IsChains (pr · |>.det) → (∀ p, (pr p).chain.IsPlanar) → (∀ᶠ p in l, pr p ∈ Pole.good n η) → IsWeak (pr x).chain ε →
      ∀ κ, IsWeak (pr x).det κ ↔ IsWeak (pr x).chain κ := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨K, -, -, rot, -⟩ := Pole.exists_bases hi two
  obtain ⟨δ, pδ, near⟩ := exists_open K
  obtain ⟨ε, pε, frames⟩ := exists_frames K pδ
  refine ⟨min ε (η / 2), by positivity, fun {P _ l _ s x pr} t h k planar good w => ?_⟩
  have complex (p) {g} := isComplex_view (h := g) hi rot (pr p).fixed (planar p)
  have weak {κ} (le : min ε (η / 2) ≤ κ) : IsWeak (pr x).chain κ := by
    replace w : IsWeak (view (pr x).chain 1) _ := w.smul _
    obtain ⟨b, y, hb, r⟩ := (complex x (one_mem _)).exists_point w.choose_spec.1
    exact isWeak_smul.1 ((isWeak_iff r hb).2 (((isWeak_iff r hb).1 w).trans (by gcongr)))
  obtain ⟨u, comm, patch⟩ := frames _ (complex x (one_mem _)) ((weak (min_le_left ..)).smul _)
  obtain ⟨b, patch⟩ := patch.self_of_nhds
  obtain ⟨v, e⟩ := exists_absDet (n := base n) (𝔸.absDet_pos (Tube.reframe u))
  let q (p) := Pair.move ⟨_, Boundary.Leaf.reframe_mem hi two (rot ▸ comm)⟩ v e (pr p)
  have eq (p) : view (q p).chain 1 = u • view (pr p).chain 1 := by simp [q, view, Tube.reframe, mul_smul]
  have U : HasUnits fun p => (q p).det := .moved ⟨k.unit, k.bound⟩ _
  obtain ⟨f, lim, spec⟩ := near (c := fun p => view (q p).chain 1) t (.moved (.moved ⟨h.unit, h.bound⟩ _) _)
    (fun p => isComplex_view hi rot (q p).fixed (Pole.isPlanar_smul (planar p) _) (one_mem _)) (eq x ▸ patch)
  have a (p κ) : IsWeak (view (q p).chain 1) κ ↔ IsWeak (pr p).chain κ := isWeak_smul.trans isWeak_smul
  have a' (p κ) : IsWeak (q p).det κ ↔ IsWeak (pr p).det κ := isWeak_smul
  simp only [a, Tube.view_z, view_one_mirror_z, ← (Pole.legs_det _).1, ← (Pole.legs_det _).2, eventually_sup, eventually_pure] at spec
  obtain ⟨g, lim', spec'⟩ := exists_modulus hi two t ⟨(q · |>.det_fixed), U.1, U.2⟩ spec.2.1
  simp only [a', eventually_sup, eventually_pure] at spec'
  suffices g x = f x by simp [spec.2.2.2, spec'.2, this]
  have r := tendsto_div t (isDivisor_z U) (isDivisor_z' U) fun z => absurd spec.2.1 (by simp [z])
  refine tendsto_nhds_unique_of_eventuallyEq lim' lim ?_
  filter_upwards [good, spec.1, spec'.1, r.eventually_lt (lim.const_mul (1 + η ^ 2))
    (((spec.2.2.2 _).1 (weak (min_le_right ..))).trans_lt (mul_lt_mul_of_pos_right (by nlinarith) spec.2.2.1.1))] with p good ⟨_, y, a⟩ ⟨y', b⟩ lt
  replace good := good.2 ((a η).2 lt.le)
  simp only [a, b] at good
  generalize (q p).det.z / (q p).det.mirror.z = r at *
  have key {f g} (m : f ∈ Set.Ioc 0 r) (h : ∀ κ : ℝ, r ≤ (1 + κ ^ 2) * f → r ≤ (1 + κ ^ 2) * g) : f ≤ g := by
    have := h √(r / f - 1)
    rw [Real.sq_sqrt (sub_nonneg.2 ((one_le_div m.1).2 m.2)), add_sub_cancel, div_mul_cancel₀ _ m.1.ne', div_mul_eq_mul_div, le_div_iff₀ m.1] at this
    exact le_of_mul_le_mul_left (this le_rfl) (m.1.trans_le m.2)
  have le := key y fun κ => (good κ).2
  exact (key ⟨y.1.trans_le le, y'⟩ fun κ => (good κ).1).antisymm le

end FormsAsCovers.Summit.Square
