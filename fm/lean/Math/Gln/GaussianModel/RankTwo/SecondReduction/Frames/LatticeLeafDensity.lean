import Gln.GaussianModel.RankTwo.SecondReduction.Frames.RandomMarkedPoint
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.CollisionsBasisChange
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.Exponents
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FiniteSample
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.StableKernels
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FlatLattices

noncomputable section
namespace RankTwoForms.Integers.Frames
open GaussianFoundations GaussianFoundations.Galois Maass Planes Orbits ValuedField Filter Topology Finset MeasureTheory
open Lattices hiding move
open GaussianFoundations.Motives (Qbar)
open Congruence.Rows (marked)

abbrev marks (R : ℝ) : Weight G := .ofMeasure (marked (max R 1))

abbrev longPoints (i : ℕ × ℝ) : Weight (G × ℕ) := (marks i.2).prod ((Weight.uniform (Fin (i.1 + 1))).map Fin.val)

theorem longPoints_apply (i f) : longPoints i f = marks i.2 fun g => (∑ k ∈ range (i.1 + 1), f (g, k)) / (i.1 + 1 : ℕ) := by
  simp [Weight.uniform_apply, Finset.sum_range]

theorem eventually_marks : ∀ᶠ R in atTop, ∀ f, Measurable f → Bdd f → marks R f = ∫ g, f g ∂marked R :=
  (eventually_ge_atTop 1).mono fun _ l _ m b => by rw [Weight.ofMeasure_apply (b.integrable m.aestronglyMeasurable), max_eq_left l]

theorem mostly_of_marks {f δ} (m : Measurable f) (b : Bdd f) (z : ∀ g, 0 ≤ f g) (h : ∀ᶠ R in atTop, marks R f ≤ δ) : Mostly δ f :=
  ⟨f, ⟨m, b, z, (h.and eventually_marks).mono fun _ h => h.2 f m b ▸ h.1⟩, fun _ => le_rfl⟩

theorem Mostly.marks {f δ} (b : Bdd f) : Mostly δ f → ∀ᶠ R in atTop, marks R f ≤ δ
  | ⟨e, s, l⟩ => (s.le.and eventually_marks).mono fun _ h => (Weight.mono _ l b s.bdd).trans ((h.2 e s.measurable s.bdd).trans_le h.1)

variable {τ : Scale} {Q : Width τ} {R : (τ → Qbar) → Prop} {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒜 : Ordinary Q R K} (x : Row ℕ 𝒜)
  (g w : Weight P) (π : P → Lattices.Lat) (C : K.Sub Unit) (A : P → K.Sub Unit) (B : G → ℕ → K.Sub Unit)

structure IsDense : Prop where
  source : On 𝒜.sitesᶜ C
  hasLim : HasLim A
  off (z) : On 𝒜.sitesᶜ (A z)
  off' (y k) : On 𝒜.sitesᶜ (B y k)
  continuous (k) : Continuous (B · k)
  shares : ∀ d ≥ 0, ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ k in atTop, ∀ᶠ m in atTop, ∀ᶠ R in atTop,
    Mirrors 𝒜.sitesᶜ n d ε C (marks R) (fun y => x.relations (Fin k) (B y) (evenly n m)) g A
  exponents : Agree 𝒜.sitesᶜ (atTop.curry atTop) longPoints w π (fun z => (z.1 : Lattices.Lat)) C (fun z => B z.1 z.2) A

structure Tame (S : Set Site) : Prop where
  off : On S C
  gauss : Tendsto (loss g A C) atTop (𝓝 0)
  points : Tendsto (loss w A C) atTop (𝓝 0)
  share : w.share A C = g.share A C
  le (k) : ∀ ε > 0, Mostly ε fun y => exc C (B y k) - g.share A C

variable {x g w π C A B} {C' : K.Sub Unit} {ε : ℝ}

theorem Agree.exists_sample {S d} (h : Agree S (atTop.curry atTop) longPoints w π (fun z => (z.1 : Lattices.Lat)) C (fun z => B z.1 z.2) A) (c : ∀ k, Continuous (B · k))
    (p : 0 < d) (e : 0 < ε) : ∃ n > 0, ∃ y : Fin n → G × ℕ, ∀ M Y, Lies S M → Lies S Y → twist d (lat C) ≤ Y → Y ≤ M → M ≤ lat C →
      |(∑ j, len M (Y ⊔ sub (B (y j).1 (y j).2))) / n - w fun z => len M (Y ⊔ sub (A z))| ≤ ε := by
  have q : 0 < 1 + d := by positivity
  have e' := div_pos (half_pos e) q
  obtain ⟨m, h⟩ := (eventually_curry_iff.1 (h .univ .univ d p _ e')).exists
  obtain ⟨R, h⟩ := h.exists
  obtain ⟨n, n0, y, near⟩ := exists_sample_lipschitz (marked (max R 1)) (continuous_pi fun k : Fin (m + 1) => c k).stronglyMeasurable (c := 1)
    (fun X Y => (dist_pi_le_iff zero_le_one).2 fun k => by linarith [dist_eq_rk (X k) (Y k), rk_le_one (X k ⊔ Y k), rk_nonneg (X k ⊓ Y k)]) e'
  refine ⟨n * (m + 1), by positivity, fun j => (finProdFinEquiv.symm j).map y Fin.val, fun M Y lm ly a i b => ?_⟩
  have u := (twist_le_twist (by simp : d ≤ 1 + d) b).trans a
  have h := h (1 + d) (by simpa) M Y lm ly a i b u
  have near := near (fun J => (∑ k, len M (Y ⊔ sub (J k)) / (1 + d)) / (m + 1 : ℕ))
    (.of_le_add fun J J' => by
      grw [sum_le_sum fun k _ => ((lipschitz_len q u i (by within)).le_add_mul (J k) (J' k)).trans (by grw [dist_le_pi_dist J J']), sum_add_distrib, add_div]
      simp [Nat.cast_add_one_ne_zero]) fun J => by
      rw [abs_of_nonneg (div_nonneg (sum_nonneg fun _ _ => div_nonneg (len_nonneg ..) q.le) (by positivity)), div_le_one (by positivity)]
      exact (sum_le_card_nsmul _ _ 1 fun k _ => (div_le_one q).2 (by simpa using len_le_mul_card q.le (le_sup_of_le_left (b := sub (J k)) u))).trans (by simp)
  simp only [Set.preimage_univ, Weight.restrict_univ, reading, pow_unit, longPoints_apply, Finset.sum_range, Weight.div_const, div_mul_cancel₀ _ q.ne'] at h
  simp only [← sum_div, Weight.div_const, div_right_comm _ (1 + d), ← sub_div _ _ (1 + d)] at near
  rw [abs_div, abs_of_pos q, div_le_div_iff_of_pos_right q] at near
  rw [← finProdFinEquiv.sum_comp, Nat.cast_mul, mul_comm (n : ℝ), ← div_div]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Prod.map]
  exact (abs_sub_le ..).trans ((add_le_add near h).trans (add_halves ε).le)

theorem Tame.mean_le {S} (h : Tame g w C A B S) {m : ℕ} (p : 0 < m) (e : 0 < ε) :
    ∀ᶠ R in atTop, (marks R fun y => (∑ k ∈ range m, exc C (B y k)) / m) ≤ g.share A C + ε :=
  ((eventually_all_finset (range m)).2 fun k _ => (h.le k ε e).marks (by fun_prop)).mono fun R h => by
    rw [Weight.div_const, Weight.map_sum, div_le_iff₀' (by positivity)]
    exact (sum_le_card_nsmul _ _ (g.share A C + ε) fun k m => by simpa [Weight.IsMean.mass_eq, add_comm] using h k m).trans (by simp [mul_add])

theorem Agree.of_tame {S} (h : Agree S (atTop.curry atTop) longPoints w π (fun z => (z.1 : Lattices.Lat)) ⊤ (fun z => B z.1 z.2) A) (c : Tame g w C A B S)
    (c' : Tame g w C' A B S) (l : C' ≤ C) : Agree S (atTop.curry atTop) longPoints w π (fun z => (z.1 : Lattices.Lat)) C (fun z => B z.1 z.2 ⊔ C') (A · ⊔ C') :=
  h.piece l fun X m => by
    have c : Tame g w X A B S := by grind
    exact ⟨c.off, c.points, fun ε e => eventually_curry_iff.2 (.of_forall fun m => by rw [c.share]; simpa only [Weight.share, longPoints_apply] using c.mean_le m.succ_pos e)⟩

variable [PolyClosed R] [Q.Linear]

theorem Tame.share_le (h : Tame g w C A B 𝒜.sitesᶜ) (o : ∀ y k, On 𝒜.sitesᶜ (B y k)) {n k m : ℕ} (z : 0 < n) (l : n ≤ k) (p : 0 < m) (e : 0 < ε) : ∀ᶠ R in atTop,
    ((marks R).scale (n : ℝ)⁻¹).share (fun y => x.relations (Fin k) (B y) (evenly n m)) (C.pow _) ≤ g.share A C + ε := (h.mean_le p e).mono fun R => le_trans <| by
  have d := evenly_nonneg n m
  rw [Weight.share, Weight.scale_apply, inv_mul_le_iff₀ (by positivity), ← Weight.const_mul]
  refine Weight.mono _ fun y => ?_
  grw [← sum_evenly, ← x.excess_relations_le (κ := Fin k) (fun _ => h.off) d (o y) (by simpa [mass_evenly _ p])]
  gcongr
  exact fun _ m => x.mem_relations.2 fun k _ => 𝒜.oper_mem (x.isMonic_root k (d k)).rem (𝒜.stable h.off) m

theorem excess_fibre_eq_relations {κ : Type} [Finite κ] {A : ℕ → K.Sub Unit} {D} {Y : K.Res.Sub Unit} (o : ∀ k, On 𝒜.sitesᶜ (A k)) (y : On 𝒜.sitesᶜ Y) (z : 0 ≤ D)
    (l : mass D ≤ Nat.card κ) : exc (Y.pow _) (x.fibre A D) = exc (Y.pow κ) (ValuedField.red (x.relations κ A D)) := by
  have h {κ κ' : Type} [Finite κ] [Finite κ'] (l : mass D ≤ Nat.card κ) :
      exc (Y.pow κ) (ValuedField.red (x.relations κ A D)) ≤ exc (Y.pow κ') (ValuedField.red (x.relations κ' A D)) ∨ Nat.card κ' < mass D := or_iff_not_imp_right.2 fun l' => by
    have e := (x.window_eq z l o le_rfl (mass_nonneg z) l).symm.trans (x.window_eq z (not_lt.1 l') o le_rfl (mass_nonneg z) l)
    have i : Y.pow κ ≤ (𝒜.res.oper κ κ' fun _ p => p).preimage (Y.pow κ') := fun _ m => Lin.Map.mem_preimage.2 (𝒜.res.oper_mem .id (𝒜.stable_res y) m)
    simp [Acts.window, Acts.raise, sup_of_le_left (x.deep_le_red z l), sup_of_le_left (x.deep_le_red z (not_lt.1 l'))] at e
    grw [e, i, Lin.Map.excess_preimage_le₄]
  exact ((h (le_card_ceil _)).resolve_right l.not_gt).antisymm ((h l).resolve_right (le_card_ceil _).not_gt)

namespace IsDense

theorem piece (h : IsDense x g w π ⊤ A B) (t : Scaled x) (c : Tame g w C A B 𝒜.sitesᶜ) (c' : Tame g w C' A B 𝒜.sitesᶜ) (l : C' ≤ C) :
    IsDense x g w π C (A · ⊔ C') (B · · ⊔ C') where
  source := c.off
  hasLim := have := h.hasLim; inferInstance
  off z := Class.sup _ (h.off z) c'.off
  off' y k := Class.sup _ (h.off' y k) c'.off
  continuous k := (h.continuous k).sup continuous_const
  exponents := h.exponents.of_tame c c' l
  shares d hd ε e := by
    have e' : 0 < ε / 9 := by positivity
    obtain ⟨k, ⟨a, a'⟩, q⟩ := (((c.gauss.eventually_le_const e').and (c'.gauss.eventually_le_const e')).and (eventually_gt_atTop 0)).exists
    filter_upwards [h.shares (k + (k + d)) (by positivity) _ e', eventually_gt_atTop 0] with n s z
    filter_upwards [s, eventually_ge_atTop n] with κ s fit
    filter_upwards [s, eventually_gt_atTop 0] with m s p
    filter_upwards [s, c.share_le (x := x) h.off' z fit p e', c'.share_le (x := x) h.off' z fit p e'] with R s u u'
    have u := (s.reads n.cast_nonneg).loss_le c.off q q (by linarith) u
    have u' := (s.reads n.cast_nonneg).loss_le c'.off q q (by linarith) u'
    simp only [fun y => t.relations_sup (κ := Fin κ) (h.off' y) c'.off (evenly_nonneg n m) (by simpa [mass_evenly _ p])]
    exact s.piece (by positivity) q hd l c'.off (by linarith)

variable (h : IsDense x g w π C A B)
include h

theorem continuous_relations {κ : Type} [Finite κ] (D) : Continuous fun y => x.relations κ (B y) D :=
  .finset_inf_apply fun k _ => by have := h.continuous k; unfold Acts.cond; fun_prop

theorem pencils (t : Scaled x) {Fn : Class K} (f : ∀ y k, Fn (B y k)) (z : ∀ n D k, 0 ≤ D → Fn (t.zeros (Fin n) D k)) : t.Pencils Fn C g A := fun d hd ε e => by
  obtain ⟨n, s, n0⟩ := ((h.shares d hd _ (half_pos e)).and (eventually_gt_atTop 0)).exists
  obtain ⟨k, s⟩ := s.exists
  obtain ⟨m, s⟩ := s.exists
  obtain ⟨R, s⟩ := s.exists
  obtain ⟨l, l0, y, near⟩ := exists_sample_lipschitz (marked (max R 1)) (h.continuous_relations (κ := Fin k) (evenly n m)).stronglyMeasurable (c := k)
    (fun X Y => by have := rk_le_card (X ⊔ Y); simp at this; linarith [dist_eq_rk X Y, rk_nonneg (X ⊓ Y)]) (half_pos e)
  refine ⟨k, l, fun j => t.natural _ (B (y j)) (evenly n m), (n * l : ℝ)⁻¹, by positivity,
    fun j => Fn.finsetInf fun i _ => Fn.sup (z _ _ _ (evenly_nonneg n m)) (Fn.pow (f ..)), fun θ p M Y lm ly a i b u => ?_⟩
  have s := s.reads n.cast_nonneg θ p M Y lm ly a i b u
  have u' : twist θ (M.pow (Fin k)) ≤ Y.pow _ := by rw [Lax.map_pow]; gcongr
  have near := near _ (lipschitz_len p u' (by gcongr) (by within)) fun J => by
    rw [abs_of_nonneg (div_nonneg (len_nonneg ..) p.le), div_le_iff₀' p]; simpa using len_le_mul_card p.le (le_sup_of_le_left (b := sub J) u')
  simp only [reading, Weight.ofFinset_apply, ← t.relations_eq (h.off' _) (evenly_nonneg n m), ← mul_sum, Weight.scale_apply] at s ⊢
  rw [← sum_div, Weight.div_const, div_right_comm, ← sub_div, abs_div, abs_of_pos p, div_le_iff₀ p] at near
  replace near := (div_le_self (abs_nonneg _) (b := |(n : ℝ)|) (by rw [n.abs_cast]; exact mod_cast n0)).trans near
  rw [← abs_div] at near
  refine (abs_sub_le ..).trans ((add_le_add (le_of_eq_of_le (by congr 1; ring) near) s).trans_eq (by ring))

variable {φ : K.Map Unit Unit} {Y : K.Mod Unit} (o : (On 𝒜.sitesᶜ).HasMap φ) (le : φ.act (ball 0) ≤ lat C) (ge : lat C ≲ φ.act (ball 0))
include o le ge

theorem eventually_shareAt (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ᶠ m in atTop, ∀ Y ≤ ball 0, Lies 𝒜.sitesᶜ Y → ∀ s,
    Tendsto (g.shareAt · (φ.act (ball 0)) A (φ.act Y)) (𝓝[>] 0) (𝓝 s) →
      Mostly ε fun y => |exc ((fib Y).pow _) (x.fibre (fun k => φ.preimage (B y k)) (evenly n m)) / n - s| := by
  obtain ⟨d, d0, deep⟩ := ge.exists_pos
  filter_upwards [h.shares (1 + d) (by positivity) ε e] with n a
  obtain ⟨k, a, fit⟩ := (a.and (eventually_ge_atTop n)).exists
  filter_upwards [a, eventually_gt_atTop 0] with m a p Y i y s t
  simp only [fun g => excess_fibre_eq_relations (x := x) (κ := Fin k) (fun k => o.preimage (h.off' g k)) (Lies.fib y) (evenly_nonneg n m) (by simpa [mass_evenly _ p]),
    relations_preimage o (evenly_nonneg n m)]
  have c := h.continuous_relations (κ := Fin k) (evenly n m)
  obtain ⟨J, e⟩ : ∃ J : G → _, ∀ y, x.relations (Fin k) (B y) (evenly n m) = J y := ⟨_, fun _ => rfl⟩
  simp only [e] at a c ⊢
  have c := (diagonal (Fin k) φ).continuous_preimage.comp' c
  refine ⟨_, ⟨Continuous.measurable (by have := (Spec.continuous ValuedField.red.toSpec).comp' c; fun_prop), by fun_prop, fun _ => abs_nonneg _, ?_⟩, fun _ => le_rfl⟩
  filter_upwards [a, eventually_marks] with R a int
  let f (θ y) := len (Y.pow (Fin k)) (sub ((diagonal _ φ).preimage (J y)) ⊔ ball θ) / θ
  have i' : Y.pow (Fin k) ≤ ball 0 := by rw [← ball_pow]; gcongr
  have mem {θ} (p : 0 < θ) (y) : f θ y ∈ Set.Icc (0 : ℝ) k := ⟨div_nonneg (len_nonneg ..) p.le,
    (div_le_iff₀' p).2 ((len_le_mul_card p.le (le_sup_of_le_right (by simpa only [twist_ball, add_zero] using (twist θ).mono i'))).trans (by simp))⟩
  have eq (θ y) : f θ y = len (Y.pow (Fin k) ⊔ ball θ) (ball θ ⊔ sub ((diagonal _ φ).preimage (J y))) / θ := by rw [len_sup_of_le le_sup_left, sup_comm]
  have meas {θ} (p : 0 < θ) (s) : Measurable fun y => |f θ y / n - s| := by
    have u := sup_le i' (ball_le_ball p.le)
    have := (lipschitz_len (Y := ball θ) p (by simpa only [twist_ball, add_zero] using (twist θ).mono u) le_sup_right u.within).continuous.comp' c
    simp only [← eq] at this; fun_prop
  refine le_of_tendsto (tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] 0) (F := fun θ y => |f θ y / n - g.shareAt θ (φ.act (ball 0)) A (φ.act Y)|)
    (fun _ => k / n + (|s| + 1)) (eventually_mem_nhdsWithin.mono fun _ p => (meas p _).aestronglyMeasurable) ?_ (integrable_const _)
    (.of_forall fun y => by simpa only [fib_sub, Lax.map_pow] using (((tendsto_len_sup_div i' (sub ((diagonal _ φ).preimage (J y)))).div_const (n : ℝ)).sub t).abs)) ?_
  · filter_upwards [self_mem_nhdsWithin, t.abs.eventually_le_const (lt_add_one _)] with θ p l using .of_forall fun y => by
      grw [Real.norm_eq_abs, abs_abs, abs_sub, l, abs_div, n.abs_cast, abs_of_nonneg (mem p y).1, (mem p y).2]
  filter_upwards [Ioo_mem_nhdsGT one_pos] with θ ⟨p, l⟩
  have u := act_mono φ (sup_le i (ball_le_ball p.le))
  have := Bdd.of_mem (mem p)
  have a := a θ p (φ.act (Y ⊔ ball θ)) (φ.act (ball θ)) (Lies.act (Class.sup _ y (lies_ball ..)) o) (Lies.act (lies_ball ..) o)
    (by rw [act_ball, ← twist_twist]; exact twist_le_twist l.le deep) (act_mono _ le_sup_right) (u.trans le) (by rwa [act_ball φ θ, twist_le_twist_iff])
  rw [← div_le_iff₀ p, ← Weight.div_const] at a
  rw [← int _ (meas p _) (by fun_prop)]
  convert a using 3 with z
  rw [eq, len_preimage _ (by within), ← ball_pow, ← Lin.Sub.pow_sup, act_diagonal, act_diagonal, div_right_comm, Weight.shareAt, ← sub_div, abs_div, abs_of_pos p]
  congr! 3
  simp only [Weight.lenShare, vanish, act_sup, ← act_ball]
  congr! 2 with z; exact (len_sup_of_le le_sup_left).symm

theorem eventually_share (s : g.SteadyUnderRelations A) (e : 0 < ε) : ∀ᶠ n : ℕ in atTop, ∀ᶠ m in atTop, ∀ Y : K.Res.Sub Unit, On 𝒜.sitesᶜ Y → Mostly ε fun y =>
    |exc (Y.pow _) (x.fibre (fun k => φ.preimage (B y k)) (evenly n m)) / n - g.share (fun z => ValuedField.red (φ.preimage (A z))) Y| :=
  (h.eventually_shareAt o le ge e).mono fun n a => a.mono fun m a Y y => by
    obtain ⟨T, u, t, y⟩ := On.exists_countable y
    obtain ⟨X, V, -, -, v, k, i, rfl⟩ := exists_lift_fresh t 𝒜.countable (lies_ball T 0) y (by simp)
    simpa only [fib_lat] using a _ i (lies_lat.2 (On.mono k (Set.union_subset u v.subset_compl_left))) _
      ((g.steady_iff.1 (show g.Steady fun z => φ.preimage (A z) by convert ((s.inf_comap φ.graph .snd).map .fst).steady using 2; ext; rw [Lin.Sub.mem_map_fst]; simp) X).congr'
        (eventually_mem_nhdsWithin.mono fun θ (p : 0 < θ) => by
          simp only [Weight.shareAt, Weight.lenShare, vanish_apply, ← act_ball, ← len_preimage φ (within_ball i θ), sup_comm (ball θ), ← fun J => mul_excMod X J p,
            Weight.const_mul, mul_div_cancel_left₀ _ p.ne']))

variable (y : Lies 𝒜.sitesᶜ Y) (i : Y ≤ ball 0)
include y i

theorem hasShare {s} (t : Tendsto (g.shareAt · (φ.act (ball 0)) A (φ.act Y)) (𝓝[>] 0) (𝓝 s)) : HasShare x (fun y k => φ.preimage (B y k)) (fib Y) s :=
  fun _ e => (h.eventually_shareAt o le ge e).mono fun _ a => a.mono fun _ a => a Y i y s t

theorem hasExponent [w.IsMean] {e : Lattices.Lat → ℝ} {b δ} (m : Measurable e) (r : ∀ Λ, e Λ ∈ Set.Icc 0 b)
    (l : w.lenShare (vanish (φ.act (ball 0)) A (e ∘ π)) (φ.act Y) ≤ δ) : HasExponent (fun y k => φ.preimage (B y k)) Y (e ·) δ := fun ε p => by
  obtain ⟨d, d0, deep⟩ := ge.exists_pos
  rw [← map_add_atTop_eq_nat 1, eventually_map]
  refine (eventually_curry_iff.1 (h.exponents.lenShare m r d0 p)).mono fun n a => ?_
  have bdd (k) : Bdd fun y : G => len Y (ball (e y) ⊔ sub (φ.preimage (B y k))) :=
    bdd_len _ _ ⟨b, fun _ => le_sup_of_le_left (((twist b).mono i).trans (by simpa using ball_le_ball (r _).2))⟩
  have meas (k) : Measurable fun y : G => len Y (ball (e y) ⊔ sub (φ.preimage (B y k))) := by
    have := measurable_uncurry_of_continuous_of_measurable (u := fun (t : ℝ) y => len Y (ball t ⊔ sub (φ.preimage (B y k))))
      (fun y => continuous_len continuous_const (.sup (by simpa using continuous_twist continuous_id (continuous_const (y := (ball 0 : K.Mod Unit)))) continuous_const))
      fun t => by
        obtain z | z := le_or_gt t 0
        · simp only [fun Z => len_of_le (le_sup_of_le_left (b := Z) (i.trans (ball_le_ball z))), measurable_const]
        have u := sup_le i (ball_le_ball z.le)
        have := ((lipschitz_len (Y := ball t) z (by simpa only [twist_ball, add_zero] using (twist t).mono u) le_sup_right u.within).continuous.comp'
          (φ.continuous_preimage.comp' (h.continuous k))).measurable.mul_const t
        convert this using 2; rw [div_mul_cancel₀ _ z.ne', len_sup_of_le le_sup_left]
    exact this.comp (f := fun y : G => (e y, y)) (by fun_prop)
  refine mostly_of_marks ((Finset.measurable_sum _ fun k _ => meas k).div_const _) ((Bdd.sum _ bdd).div_const _)
    (fun _ => div_nonneg (sum_nonneg fun _ _ => len_nonneg ..) (by positivity)) (a.mono fun R a => ?_)
  have a := le_of_abs_le (a _ _ (Lies.act (lies_ball ..) o) (Lies.act y o) deep le (act_mono φ i))
  have k (t J) := len_preimage φ (within_ball i t) J
  rw [(longPoints _).lenShare_def, longPoints_apply] at a
  simp only [vanish_apply, Function.comp_apply, ← act_ball, ← k] at a
  linarith

end IsDense
end RankTwoForms.Integers.Frames
