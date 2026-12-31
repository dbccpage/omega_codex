import Gln.GaussianModel.TensorProducts.FibreProduct.Rational
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.FlatCoordinates.AdelicFrames

noncomputable section
namespace GaussianTensorProducts.Product.Equation
open Grand Grand.Limit Filter Topology FormsAsCovers.Tests.Flat
open FormsAsCovers.Tube (age)

variable {n d : ℕ} {P : Type} [Divisors P] {l : Filter P} {s u : P → ℝ} {x : P} {c : P → Chain n}

structure Tends (l : Filter P) (s : P → ℝ) (x : P) : Prop where
  pos (p : P) : 0 < s p
  tendsto {u : P → ℝ} : IsDivisor u → Tendsto (fun p => s p * u p) l (𝓝 (u x))

theorem exists_tends {S : Set P} (h : ∀ u, IsDivisor u → 0 < u x → ∃ p ∈ S, 0 < u p) : ∃ l s, NeBot l ∧ S ∈ l ∧ Tends l s x := by
  let U := {u : P → ℝ // IsDivisor u ∧ 0 < u x}
  have one : U := ⟨majorant, .majorant, majorant_pos x⟩
  have : Nonempty U := ⟨one⟩
  refine ⟨⨅ u : U, 𝓟 {p ∈ S | 0 < u.1 p}, fun p => majorant x / majorant p, iInf_neBot_of_directed'
    (fun u v => ⟨⟨_, u.2.1.min v.2.1, lt_min u.2.2 v.2.2⟩, by simp +contextual⟩) fun u => principal_neBot_iff.2 (h _ u.2.1 u.2.2),
    mem_iInf_of_mem one fun _ => And.left, fun p => div_pos (majorant_pos x) (majorant_pos p), ?_⟩
  have key {u : P → ℝ} (d : IsDivisor u) (a) (lt : a < u x) : ∀ᶠ p in ⨅ u : U, 𝓟 {p ∈ S | 0 < u.1 p}, a < majorant x / majorant p * u p :=
    mem_iInf_of_mem ⟨_, (d.const_mul (majorant x)).sub (.const_mul .majorant a), by nlinarith [majorant_pos x]⟩ fun p m =>
      ((lt_div_iff₀ (majorant_pos p)).2 (sub_pos.1 m.2)).trans_eq (mul_div_right_comm ..)
  exact fun {_} d => tendsto_order.2 ⟨key d, fun a lt => by simpa using key d.neg _ (neg_lt_neg lt)⟩

theorem seen_std (c : Chain n) : seen c std = c := by
  simp [seen, tendsto_nhds_unique (tendsto_pure_nhds frame (std (n := n))) (tendsto_frame.mono_left (pure_le_nhds _)), Chain.join]

theorem covol_std : covol (std (n := n)) = 1 := by
  rw [covol, show Matrix.of (std (n := n)) = 1 by ext; simp [std, Matrix.one_eq_pi_single]]; simp

namespace Tends
variable (t : Tends l s x)
include t

theorem eventually_pos (d : IsDivisor u) (h : 0 < u x) : ∀ᶠ p in l, 0 < u p :=
  ((t.tendsto d).eventually_const_lt h).mono fun p k => pos_of_mul_pos_right k (t.pos p).le

theorem convexAt {Z} : ConvexAt Z u → Z ∈ l → x ∈ Z → Tendsto (fun p => s p * u p) l (𝓝 (u x))
  | ⟨_, c, e⟩, m, k => e k ▸ (t.tendsto c.isDivisor).congr' (mem_of_superset m fun _ m => congrArg _ (e m).symm)

theorem sharp [l.NeBot] (k : IsChains c) (z : ∀ᶠ p in l, (c p).z = 0) : (c x).z = 0 := (c x).z_nonneg.antisymm' <| not_lt.1 fun lt => by
  have d : IsDivisor fun p => (c p).anomaly 2 := .of_unit (k.unit _)
  obtain ⟨_, a, b⟩ := (z.and (t.eventually_pos (u := fun p => (c p).z)
    (((d.neg.max .zero).const_mul (Real.log 2)⁻¹).congr fun _ => by rw [Chain.z, inv_mul_eq_div]) lt)).exists
  exact b.ne' a

theorem exists_label (U : IsUnits c) (z : ∀ᶠ p in l, (c p).z = 0) (st : Stays (c x)) : ∃ g : P → Label n, Tendsto g l (𝓝 std) ∧
    (∀ᶠ p in l, Stays (seen (c p) (g p))) ∧ ∀ i, Tendsto (fun p => s p * window (seen (c p) (g p)) i) l (𝓝 (window (c x) i)) := by
  have patch : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ g : P → Label n, g x = std ∧ (∀ p h, dist h std ≤ ε → Stays (seen (c p) h) → g p = h) ∧
      ∀ᶠ p in l, dist (g p) std ≤ 2 * ε ∧ Stays (seen (c p) (g p)) := by
    filter_upwards [U.exists_patch, self_mem_nhdsWithin] with ε ⟨A, g, div, near, _, e⟩ (pos : 0 < ε)
    obtain ⟨a, b⟩ := e x std (by simpa using pos.le) (by rwa [seen_std])
    exact ⟨g, a, fun p h d s => (e p h d s).1,
      (z.and (t.eventually_pos div (by rw [b, seen_std]; exact st.duration_pos))).mono fun _ m => ⟨near.dist_le m, near.stays m⟩⟩
  obtain ⟨δ, ⟨g, centre, same, -⟩, pos : 0 < δ⟩ := (patch.and self_mem_nhdsWithin).exists
  have near {r : ℝ} (h : 0 < r) : ∀ᶠ p in l, dist (g p) std ≤ r ∧ Stays (seen (c p) (g p)) := by
    obtain ⟨ε, ⟨k, -, -, e⟩, a, b⟩ := (patch.and ((eventually_small 2 h).and (eventually_small 2 pos))).exists
    exact e.mono fun p ⟨d, s⟩ => same p _ (d.trans b) s ▸ ⟨d.trans a, s⟩
  have lim : Tendsto g l (𝓝 std) := Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ h => (near h).mono fun _ => And.left
  refine ⟨g, lim, (near pos).mono fun _ => And.right, fun i => ?_⟩
  have ne (i) : (Pi.single i 1 : Fin n → ℤ) ≠ 0 := by simp
  obtain ⟨ε, ⟨a, b⟩, pos⟩ := (((U.concave_stop (ne i)).and (eventually_all.2 fun j => U.flat_mirror (ne i) (ne j))).and self_mem_nhdsWithin).exists
  have N : Near c ε {p | dist (g p) std ≤ ε ∧ Stays (seen (c p) (g p))} g := ⟨And.left, And.right⟩
  have vol := covol_std (n := n) ▸ contDiffAt_covol.continuousAt.tendsto.comp lim
  have k := (t.convexAt (a _ _ N) (near pos) (by simpa [centre, seen_std, st] using le_of_lt pos)).neg.add <| vol.mul <|
    t.convexAt (convexAt_age (fun _ m => (N.stays m).mirror) (fun _ => inv_nonneg.2 (abs_nonneg _)) fun j => (b j _ _ N).1) (near pos)
      (by simpa [centre, seen_std, st] using le_of_lt pos)
  refine (k.congr' ((vol.eventually_ne one_ne_zero).mono fun p (z : covol (g p) ≠ 0) => ?_)).mono_right (congrArg 𝓝 ?_).le
  · simp only [window, Function.comp_apply, ← covol.eq_1]; field_simp
  · simp only [← covol.eq_1]; simp [centre, seen_std, covol_std, window]

theorem tendsto_dwell {b : P → Chain 1} (h : IsChains b) {σ : P → ℝ} {a} (lim : Tendsto σ l (𝓝 a)) (ne : ∀ᶠ p in l, densityTime (b p) (σ p) ≠ 0) :
    Tendsto (fun p => s p * densityTime (b p) (σ p)) l (𝓝 (densityTime (b x) a)) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  have apart {c : Chain 1} {y y'} (i : dist y a < 4⁻¹) (j : dist y' a < 4⁻¹) (z : densityTime c y' ≠ 0) (e : y ≠ y') : densityTime c y = 0 :=
    not_not.1 fun k => e (dwell_apart k z ((dist_triangle_right y y' a).trans_lt (by linarith)))
  obtain ⟨r, pos, le, alone⟩ : ∃ r > 0, r ≤ 4⁻¹ ∧ ∀ y ≠ a, dist y a < r → densityTime (b x) y = 0 := by
    by_cases! k : ∀ y ≠ a, dist y a < 4⁻¹ → densityTime (b x) y = 0
    · exact ⟨_, by norm_num, le_rfl, k⟩
    obtain ⟨y, ne, d, z⟩ := k
    exact ⟨_, dist_pos.2 ne, d.le, fun _ _ i => apart (i.trans d) d z fun e => i.ne (by rw [e])⟩
  let ψ : ContDiffBump a := ⟨r / 2, r, half_pos pos, half_lt_self pos⟩
  have sum {c : Chain 1} {y} (d : dist y a ≤ r / 2) (k : ∀ y' ≠ y, dist y' a < r → densityTime c y' = 0) : ∑' y', densityTime c y' * ψ (y' - 0) = densityTime c y := by
    simp only [sub_zero]
    rw [tsum_eq_single y fun y' ne => mul_eq_zero.2 ((lt_or_ge _ _).imp (k y' ne) ψ.zero_of_le_dist), ψ.one_of_mem_closedBall d, mul_one]
  obtain ⟨H, _, convex, -, -, -, e⟩ := (h.exists_flatBand ψ.contDiff ψ.hasCompactSupport).choose_spec 0
  have fin := ne.mono fun _ z => isFinite_of_dwell z
  rw [(sum ((dist_self a).trans_le (half_pos pos).le) alone).symm.trans (e x ⟨t.sharp h (fin.mono fun _ => And.left), t.sharp (c := fun p => (b p).mirror) h.mirror (fin.mono fun _ => And.right)⟩).1]
  refine (t.tendsto convex.isDivisor).congr' ?_
  filter_upwards [ne, fin, Metric.tendsto_nhds.1 lim _ (half_pos pos)] with p z fin d
  have near : dist (σ p) a < 4⁻¹ := (d.trans (half_lt_self pos)).trans_le le
  exact congrArg _ ((e p fin).1.symm.trans (sum d.le fun _ e i => apart (i.trans_le le) near z e))

theorem obeys [l.NeBot] {b : P → Chain 1} (h : IsChains c) (k : IsChains b) {q} (pos : 0 < (c x).zp q) (o : ∀ᶠ p in l, Obeys (c p) (densityTime (b p))) :
    Obeys (c x) (densityTime (b x)) := fun g st => by
  have z := t.eventually_pos (u := fun p => (c p).zp q) ((FormsAsCovers.Graph.IsDivisor.of_unit (h.unit _)).max .zero) pos
  obtain ⟨f, lim, stays, w⟩ := t.exists_label (h.smul g⁻¹).isUnits (z.mono fun p z => by simpa [z.ne'] using (c p).z_mul_fibreWeight q) st
  have twice : ∀ᶠ p in l, Twice (densityTime (b p) (position (g * Chain.join (frame (f p)) 1))) (window (seen (g⁻¹ • c p) (f p))) := by
    filter_upwards [o, stays] with p o
    simpa only [mul_inv_rev, mul_smul, seen] using o (g * Chain.join (frame (f p)) 1)
  have cont : Continuous fun a => position (g * Chain.join a 1) :=
    ((𝔸.continuous_absDet.comp (continuous_const.mul (𝔸.continuous_joinGL continuous_id continuous_const))).log fun _ => (𝔸.absDet_pos _).ne').neg
  have τ := t.tendsto_dwell k ((cont.tendsto' 1 (position g) (by simp [Chain.join])).comp (tendsto_frame.comp lim)) <| by
    filter_upwards [twice, stays] with p ⟨⟨i, a⟩, _⟩ s
    exact (a.trans_lt' (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg s.duration_pos (s.age_nonneg _)) (s.mirror.age_nonneg _))).ne'
  refine ⟨?_, fun j lt => ?_⟩ <;> by_contra! no
  · obtain ⟨p, ⟨⟨i, a⟩, -⟩, b⟩ := (twice.and (eventually_all.2 fun i => τ.eventually_lt (w i) (no i))).exists
    exact a.not_gt (lt_of_mul_lt_mul_left (b i) (t.pos p).le)
  · obtain ⟨p, a, b, e⟩ := (twice.and (((w j).eventually_lt τ lt).and
      (eventually_all.2 fun i => eventually_imp_distrib_left.2 fun ne => (w j).eventually_lt (w i) (no i ne)))).exists
    obtain ⟨i, ne, a⟩ := a.lt j (lt_of_mul_lt_mul_left b (t.pos p).le)
    exact a.not_gt (lt_of_mul_lt_mul_left (e i ne) (t.pos p).le)

end Tends

theorem exists_divisor (one : d = 1) {b : P → Chain d} (h : IsChains c) (k : IsChains b) {q} (pos : 0 < (c x).zp q) (no : ¬Obeys (c x) (densityTime (b x))) :
    ∃ u, IsDivisor u ∧ 0 < u x ∧ ∀ p, Obeys (c p) (densityTime (b p)) → u p ≤ 0 := by
  subst one
  contrapose! no
  obtain ⟨l, s, _, m, t⟩ := exists_tends (S := {p | Obeys (c p) (densityTime (b p))}) no
  exact t.obeys h k pos m

end GaussianTensorProducts.Product.Equation
