import Gln.GaussianModel.QuaternionForms.Complements.Fields.SpectralParts.LatticeSummands

noncomputable section
namespace QuaternionForms.Text.Parts
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal Pointwise

variable {E : Type} [VField E] {x q γ G G' H X : E} {ε t : ℝ} {L : ℕ → Lat E} {n : ℕ → ℕ} {s : ℕ → ℝ} {e F : ℕ → E}

structure Chain (L : ℕ → Lat E) : Prop where
  mono : Monotone L
  one : 1 ∈ L 0
  basis (n : ℕ) : ∃ m, L n = lat m

def escapingRank (L : ℕ → Lat E) : ℝ := ⨅ s : ℝ, ⨆ n, rkAt (L n) s

theorem bddAbove_rkAt : BddAbove (range fun n => rkAt (L n) t) := ⟨1, forall_mem_range.2 fun _ => rkAt_le_one⟩

theorem Chain.tendsto (h : Chain L) (t) : Tendsto (fun n => rkAt (L n) t) atTop (𝓝 (⨆ n, rkAt (L n) t)) :=
  tendsto_atTop_ciSup (fun _ _ l => rkAt_mono (h.mono l) le_rfl) bddAbove_rkAt

theorem tendsto_escapingRank (L : ℕ → Lat E) : Tendsto (fun t => ⨆ n, rkAt (L n) t) atTop (𝓝 (escapingRank L)) :=
  tendsto_atTop_ciInf (fun _ _ l => ciSup_mono bddAbove_rkAt fun _ => rkAt_mono le_rfl l)
    ⟨0, forall_mem_range.2 fun _ => Real.iSup_nonneg fun _ => rkAt_nonneg⟩

structure Runs (L : ℕ → Lat E) (n : ℕ → ℕ) (s : ℕ → ℝ) (e : ℕ → E) : Prop where
  summand (k) : IsSummand (L (n k)) (s k) (e k)
  level : Tendsto s atTop atTop
  rank : Tendsto (‖e ·‖) atTop (𝓝 (escapingRank L))

theorem Chain.exists_fast (h : Chain L) :
    ∃ N : ℝ → ℕ, ∀ n s e, (∀ k, IsSummand (L (n k)) (s k) (e k)) → Tendsto s atTop atTop → (∀ k, N (s k) ≤ n k) → Runs L n s e := by
  choose N l using fun t => Metric.tendsto_atTop.1 (h.tendsto t) _ (Real.exp_pos (-t))
  exact ⟨N, fun n s e a b c => ⟨a, b, ((tendsto_escapingRank L).comp b).congr_dist <| squeeze_zero (fun _ => dist_nonneg)
    (fun k => by rw [dist_comm, (a k).rank]; exact (l _ _ (c k)).le) (Real.tendsto_exp_neg_atTop_nhds_zero.comp b)⟩⟩

structure IsGraph (q γ x G : E) : Prop where
  int : 0 ≤ v G
  target : x * G = G
  source : G * q = G
  left : ‖q * γ * G - q‖ ≤ |‖x‖ - ‖q‖|
  right : ‖x - G * (q * γ) * x‖ ≤ |‖x‖ - ‖q‖|

theorem eventually_isGraph (i : q * q = q) (o : 0 ≤ v q) (j : x * x = x) (p : 0 ≤ v x) :
    ∀ᶠ γ : Const E in generic (Const.incl E).toNHom, ∃ G, IsGraph q γ x G := by
  filter_upwards [eventually_generic (A := {q, x}) (toFinite _).countable] with γ g
  have r (s) (l : 0 ≤ s) : rks s (q * γ * x) = min ‖q‖ ‖x‖ := rks_idem j l ▸ g.ofConst.rks_idem_mul i o s
  have k : ‖q * γ * x‖ = min ‖q‖ ‖x‖ := g.rank_mul
  obtain ⟨b, t⟩ := exists_splits 0 (q * γ * x)
  have z := t.rank_rest
  rw [k, r 0 le_rfl, sub_self, norm_eq_zero] at z
  have w : 0 ≤ v b := by simpa using t.inv
  refine ⟨x * b * q, v_mul_nonneg (v_mul_nonneg p w) o, by simp [← mul_assoc, j], by simp [mul_assoc, i], ?_, ?_⟩
  · have := rank_frobenius (q * γ * x * b - 1) q (γ * x)
    rw [show (q * γ * x * b - 1) * q * (γ * x) = 0 by linear_combination (norm := noncomm_ring) -z] at this
    simp only [sub_mul, one_mul, ← mul_assoc, k, norm_zero] at this ⊢; grind
  · have := rank_frobenius (q * γ) x (1 - b * (q * γ * x))
    rw [show q * γ * x * (1 - b * (q * γ * x)) = 0 by linear_combination (norm := noncomm_ring) z] at this
    simp only [mul_sub, mul_one, ← mul_assoc, k, norm_zero, Valued.Basic.assoc i] at this ⊢; grind

theorem IsGraph.rks_sub {y y' : E} {r : ℝ} (h : IsGraph q γ x H) (g : IsGraph q γ y G) (g' : IsGraph q γ y' G') (o : 0 ≤ v (q * γ))
    (a : t ≤ v ((1 - x) * y)) (b : t ≤ v ((1 - x) * y')) (l : r < t) : rks r (G - G') ≤ |‖x‖ - ‖q‖| + (|‖y‖ - ‖q‖| + |‖y'‖ - ‖q‖|) := by
  have : t ≤ v ((1 - H * (q * γ)) * ((1 - x) * (G - G'))) := by
    grw [← v_le_mul_left (le_v_sub v_one.ge (v_mul_nonneg h.int o)), ← g.target, ← g'.target, mul_sub, ← mul_assoc, ← mul_assoc]
    exact le_v_sub (a.trans (v_le_mul_right g.int _)) (b.trans (v_le_mul_right g'.int _))
  grw [rks_le ((EReal.coe_lt_coe l).trans_le this), show G - G' - (1 - H * (q * γ)) * ((1 - x) * (G - G')) =
    (x - H * (q * γ) * x) * (G - G') + H * (q * γ * G - q - (q * γ * G' - q)) by noncomm_ring,
    norm_add_le, rank_mul_le_left, h.right, rank_mul_le_right, norm_sub_le, g.left, g'.left]

def Converges (e : ℕ → E) (X : E) : Prop := TendstoM (fun k => (1 - e k) * X) atTop 0 ∧ TendstoM (fun k => (1 - X) * e k) atTop 0

theorem Chain.rank_le (h : Chain L) (m : x ∈ core (⨆ n, L n)) : ‖x‖ ≤ escapingRank L := le_ciInf fun t => rank_le_of_core (s := -t) m fun _ k =>
  let ⟨n, k⟩ := (Submodule.mem_iSup_of_directed _ h.mono.directed_le).1 k; (le_rkAt k).trans (le_ciSup bddAbove_rkAt n)

structure Escapes (L : ℕ → Lat E) (X : E) : Prop where
  idem : X * X = X
  int : 0 ≤ v X
  rank : ‖X‖ = escapingRank L
  core : core (⨆ n, L n) = img X

theorem Escapes.fills_iff (k : Escapes L X) (h : Chain L) : Fills L x ↔ X ∣ x := by rw [Parts.fills_iff h.mono, k.core, mem_img]

namespace Runs
variable (R : Runs L n s e) (h : Chain L)
include R h

theorem nearly_fill (t : ℝ) (p : 0 < ε) : ∃ j : ℕ, ∀ᶠ k : ℕ × ℕ in atTop ×ˢ atTop, ∃ N, ∀ x, IsSummand (L N) j x →
    |‖x‖ - escapingRank L| < ε ∧ t ≤ v ((1 - x) * e k.1) ∧ t ≤ v ((1 - x) * e k.2) := by
  obtain ⟨j, l⟩ := (Metric.tendsto_nhds.1 ((tendsto_escapingRank L).comp tendsto_natCast_atTop_atTop) ε p).exists
  have := R.level.eventually_ge_atTop (t + j)
  refine ⟨j, (this.prod_mk this).mono fun k ⟨a, b⟩ => ?_⟩
  obtain ⟨N, c, d, f⟩ := ((((h.tendsto j).dist tendsto_const_nhds).eventually_lt_const l).and
    ((eventually_ge_atTop (n k.1)).and (eventually_ge_atTop (n k.2)))).exists
  exact ⟨N, fun x m => ⟨m.rank ▸ c, le_v_of_le (m.near (R.summand _) (h.mono d)) (by linarith),
    le_v_of_le (m.near (R.summand _) (h.mono f)) (by linarith)⟩⟩

theorem eventually_graphs [VComplete E] (i : q * q = q) (o : 0 ≤ v q) (r : ‖q‖ = escapingRank L) : ∀ᶠ γ : Const E in generic (Const.incl E).toNHom,
    (∀ k, ∃ G, IsGraph q γ (e k) G) ∧ ∀ F : ℕ → E, (∀ k, IsGraph q γ (e k) (F k)) → ∃ H, TendstoM F atTop H := by
  choose x m using fun N j : ℕ => exists_summand (h.basis N) j
  filter_upwards [eventually_countable_forall.2 fun k => eventually_isGraph i o (R.summand k).idem (R.summand k).int,
    eventually_countable_forall.2 fun k : ℕ × ℕ => eventually_isGraph i o (m k.1 k.2).idem (m ..).int] with γ a b
  refine ⟨a, fun F g => exists_tendstoM fun t => Metric.tendsto_nhds.2 fun ε p => ?_⟩
  replace p : 0 < ε / 3 := by positivity
  obtain ⟨j, l⟩ := R.nearly_fill h (t + 1) p
  have := Metric.tendsto_nhds.1 R.rank _ p
  filter_upwards [l, this.prod_mk this] with k ⟨N, l⟩ ⟨c, d⟩
  obtain ⟨⟨H, G⟩, f, u, w⟩ := b (N, j), l _ (m N j)
  have := G.rks_sub (g k.1) (g k.2) (v_mul_nonneg o (v_const_nonneg γ.mem)) u w (lt_add_one t)
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg (rks_nonneg ..), r] at c d this ⊢
  linarith

theorem escapes (c : Converges e X) (i : X * X = X) (o : 0 ≤ v X) (r : ‖X‖ = escapingRank L) : Escapes L X := by
  have m : X ∈ core (⨆ n, L n) := fun y => mem_closure.2 fun ε p => by
    have := c.1.mul (tendstoM_const (a := y)) 0
    simp only [zero_mul, sub_zero] at this
    obtain ⟨k, a, b⟩ := ((this.eventually_lt_const (half_pos p)).and
      (((tendsto_rks_atBot (X * y)).comp (tendsto_neg_atTop_atBot.comp R.level)).eventually_lt_const (half_pos p))).exists
    obtain ⟨⟨u, U, a⟩, w, W, b⟩ := exists_of_rks_lt a, exists_of_rks_lt b
    refine ⟨u + e k * w, add_mem (Submodule.mem_iSup_of_mem 0 (one_mul u ▸ mul_mem_lat h.one U.le))
      (Submodule.mem_iSup_of_mem _ ((R.summand k).inclusions.1 (mem_smul.2 ⟨w, W.le, rfl⟩))), ?_⟩
    grw [show X * y - (u + e k * w) = (1 - e k) * X * y - u + e k * (X * y - w) by noncomm_ring, norm_add_le, rank_mul_le_right]
    linarith
  refine ⟨i, o, r, le_antisymm (fun y k => ?_) (img_le.2 m)⟩
  obtain ⟨_, ⟨_, -, a⟩, ⟨_, -, b⟩, u, w, -, -, rfl⟩ := exists_isRow X y
  exact mem_img.2 ((dvd_of_rank ⟨_, a⟩ (r ▸ h.rank_le (add_mem (RIdeal.mul_mem m u) (RIdeal.mul_mem k w)))).trans ⟨_, b⟩)

theorem exists_limit [VComplete E] : ∃ X, Escapes L X ∧ Converges e X := by
  obtain ⟨q, m, i, -, -, r⟩ := Valued.Residue.exists_part_const (mul_one (1 : E)) (one_mem _)
    (ge_of_tendsto' R.rank fun _ => norm_nonneg _) (le_of_tendsto' R.rank fun _ => by simpa using GaussianFoundations.Laurent.rank_le_one _)
  obtain ⟨γ, a, b⟩ := (R.eventually_graphs h i (v_const_nonneg m) r).exists
  choose F g using a
  obtain ⟨H, t⟩ := b F g
  have z {u : ℕ → E} (l : ∀ k, ‖u k‖ ≤ |‖e k‖ - ‖q‖|) : TendstoM u atTop 0 :=
    tendstoM_of_rank (squeeze_zero_norm l (by simpa [r] using (R.rank.sub_const ‖q‖).abs))
  have l : q * γ * H = q := (tendstoM_const.mul t).unique (tendstoM_sub_zero.1 (z fun k => (g k).left))
  have k : H * q = H := ((t.mul tendstoM_const).congr (.of_forall fun k => (g k).source)).unique t
  have f : H * (q * γ) * H = H := by rw [mul_assoc, l, k]
  have T {u : ℕ → E} (o : ∀ k, 0 ≤ v (u k)) := tendstoM_mul_zero (f := u) (g := fun k => (F k - H) * (q * γ)) (l := atTop)
    (fun ε p => ⟨-1, .of_forall fun k => (rks_eq_zero_of_le (r := 0) (o k) (by simp)).trans_le p.le⟩)
    (by simpa using (tendstoM_sub_zero.2 t).mul (tendstoM_const (a := q * γ)))
  have c : Converges e (H * (q * γ)) := by
    constructor
    · exact (T fun k => le_v_sub (R.summand k).int v_one.ge).1.congr <| .of_forall fun k => by
        linear_combination (norm := noncomm_ring) (g k).target * (q * γ)
    · have := (tendstoM_const (a := 1 - H * (q * γ))).mul ((z fun k => (g k).right).add (T fun k => (R.summand k).int).2)
      rw [add_zero, mul_zero] at this
      exact this.congr (.of_forall fun k => by linear_combination (norm := noncomm_ring) f * (q * γ) * e k)
  refine ⟨_, R.escapes h c (by rw [← mul_assoc, f])
    (v_mul_nonneg (t.le_v (.of_forall fun k => (g k).int)) (v_const_nonneg (mul_mem m γ.mem))) (r ▸ le_antisymm ?_ ?_), c⟩
  · exact (rank_mul_le_right ..).trans (rank_mul_le_left ..)
  · simpa only [mul_assoc (q * γ), f, l] using rank_mul_le_mid (q * γ) (H * (q * γ)) H

end Runs

theorem Chain.exists_escapes [VComplete E] (h : Chain L) : ∃ X, Escapes L X := by
  obtain ⟨N, r⟩ := h.exists_fast
  choose e m using fun k : ℕ => exists_summand (h.basis (N k)) k
  exact ((r _ _ e m tendsto_natCast_atTop_atTop fun _ => le_rfl).exists_limit h).imp fun _ => And.left

theorem Runs.converges [VComplete E] (R : Runs L n s e) (h : Chain L) (i : X * X = X) (c : core (⨆ n, L n) = img X) : Converges e X := by
  obtain ⟨Y, k, a, b⟩ := R.exists_limit h
  rw [k.core] at c
  have x : Y * X = X := (mem_img_idem k.idem).1 (by simp [c])
  have y : X * Y = Y := (mem_img_idem i).1 (by simp [← c])
  refine ⟨by simpa [mul_assoc, x] using a.mul (tendstoM_const (a := X)), ?_⟩
  simpa [← mul_assoc, mul_sub, sub_mul 1 X Y, y] using (tendstoM_const (a := 1 - X)).mul b

end QuaternionForms.Text.Parts
