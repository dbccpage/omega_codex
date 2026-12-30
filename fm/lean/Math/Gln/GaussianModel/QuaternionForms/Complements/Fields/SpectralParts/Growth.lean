import Gln.GaussianModel.QuaternionForms.Complements.Fields.SpectralParts.Graphs

noncomputable section
namespace QuaternionForms.Text.Parts
open GaussianFoundations.Laurent Set Function Filter Topology
open scoped ENNReal Pointwise

section
variable {A : Type} [Ring A]

def prodTo (c : ℕ → A) : ℕ → A
  | 0 => 1
  | n + 1 => prodTo c n * c n

theorem prodTo_succ' (c : ℕ → A) (n) : prodTo c (n + 1) = c 0 * prodTo (c ∘ .succ) n := by
  induction n with
  | zero => simp [prodTo]
  | succ n i => rw [prodTo, i, mul_assoc]; rfl

theorem smul_prodTo [MulSemiringAction 𝔖 A] (g : 𝔖) (c : ℕ → A) (n) : g • prodTo c n = prodTo (g • c) n := by induction n <;> simp [prodTo, *]
theorem commute_prodTo {t : A} {c : ℕ → A} {n} (h : ∀ k < n, Commute t (c k)) : Commute t (prodTo c n) := by
  induction n with
  | zero => exact .one_right t
  | succ n i => exact (i fun k l => h k (by omega)).mul_right (h n (by omega))

end

variable {E : Type} [VField E] {x e u : E} {s ε : ℝ} {g : 𝔖} {c : ℕ → E} {n k : ℕ} {U : Lat E} {L : ℕ → Lat E}

def sums (c : ℕ → E) : ℕ → Lat E
  | 0 => lat 1
  | n + 1 => sums c n ⊔ lat (prodTo c (n + 1))

abbrev filled (c : ℕ → E) : RIdeal E := core (⨆ n, sums c n)

def lam (c : ℕ → E) (n : ℕ) : ℝ := (Len (sums c n) (lat 1)).toReal

def rest (c : ℕ → E) (n : ℕ) : ℝ≥0∞ := Len (lat 1) (c 0 • sums (c ∘ .succ) n)

theorem sums_succ (c : ℕ → E) (n) : sums c (n + 1) = lat 1 ⊔ c 0 • sums (c ∘ .succ) n := by
  induction n with
  | zero => simp [sums, prodTo]
  | succ n i => rw [sums, i, prodTo_succ', sums, Submodule.smul_sup', smul_lat, sup_assoc]

theorem chain_sums (c : ℕ → E) : Chain (sums c) := ⟨monotone_nat_of_le_succ fun _ => le_sup_left, self_mem_lat 1, fun n =>
  n.rec ⟨1, rfl⟩ fun n ⟨m, e⟩ => (exists_isRow m (prodTo c (n + 1))).imp fun _ r => by rw [sums, e, lat_row r]⟩

theorem prodTo_mem (l : k ≤ n) : prodTo c k ∈ sums c n :=
  (chain_sums c).mono l (by cases k; exacts [self_mem_lat 1, Submodule.mem_sup_right (self_mem_lat _)])

theorem map_mem_sums (h : ∀ k ≤ n, u * g • prodTo c k ∈ U) (m : x ∈ sums c n) : u * g • x ∈ U := by
  let V : Lat E := ⟨⟨⟨{x | u * g • x ∈ U}, fun a b => by simpa [mul_add] using U.add_mem a b⟩, by simp⟩,
    fun r x a => by simpa [mul_assoc] using mul_mem_lat (y := g • (r.unop : E)) a (by simp)⟩
  suffices sums c n ≤ V from this m
  clear m
  induction n with
  | zero => exact lat_le.2 (h 0 le_rfl)
  | succ n i => exact sup_le (i fun k l => h k (by omega)) (lat_le.2 (h _ le_rfl))

theorem map_mem_filled {d : ℕ → E} (h : ∀ n, u * g • prodTo c n ∈ sums d n) : x ∈ filled c → u * g • x ∈ filled d := map_mem_core fun _ m =>
  let ⟨n, m⟩ := (Submodule.mem_iSup_of_directed _ (chain_sums c).mono.directed_le).1 m
  Submodule.mem_iSup_of_mem n (map_mem_sums (fun k l => (chain_sums d).mono l (h k)) m)

theorem mul_mem_sums (o : 0 ≤ v u) (h : ∀ k, Commute u (c k)) (m : x ∈ sums c n) : u * x ∈ sums c n := by
  simpa using map_mem_sums (g := 1) (u := u) (U := sums c n)
    (fun k l => by rw [one_smul, commute_prodTo fun k _ => h k]; exact mul_mem_lat (prodTo_mem l) o) m

theorem mem_stab_filled (o : 0 ≤ v u) (h : ∀ k, Commute u (c k)) : u ∈ (filled c).stab := fun x m => by
  simpa using map_mem_filled (g := 1) (u := u) (d := c) (fun n => by simpa using mul_mem_sums o h (prodTo_mem le_rfl)) m

def mulL (u : E) : E →ₗ[(𝒪 E)ᵐᵒᵖ] E := ⟨⟨(u * ·), mul_add u⟩, fun _ _ => (mul_assoc ..).symm⟩
theorem map_mulL : U.map (mulL u) = u • U := rfl

theorem step_quotient (c : ℕ → E) (N : Lat E) (k) : ∃ Y, lat 1 ≤ Y ∧
    Len (sums c (k + 1) ⊔ N) (sums c k ⊔ N) = Len (lat (c k)) Y ∧ share (sums c (k + 1) ⊔ N) (sums c k ⊔ N) = share (lat (c k)) Y := by
  refine ⟨(sums c k ⊔ N).comap (mulL (prodTo c k)), lat_le.2 (Submodule.mem_sup_left (mul_mem_lat (prodTo_mem le_rfl) v_one.ge)), ?_⟩
  rw [← Len.map_left, ← share_map_left, map_mulL, smul_lat, sums, sup_right_comm, sup_comm _ (lat _), Len.sup_self, share_sup_self]
  exact ⟨rfl, rfl⟩

theorem small_share (f : pole x ≠ ∞) (p : 0 < ε) :
    ∃ δ > 0, ∀ (g : 𝔖) N Y, N ≤ lat (g • x) → lat 1 ≤ Y → share N Y ≤ .ofReal δ → Len N Y ≤ .ofReal ε := by
  obtain ⟨T, t, o⟩ := ((((tendsto_poleAt_atBot f).comp tendsto_neg_atTop_atBot).eventually_le_const (ENNReal.ofReal_pos.2 (half_pos p))).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨τ, w⟩ := exists_within E (lt_add_one T)
  refine ⟨ε / 2 / (T + 1), by positivity, fun g N Y a b l => ?_⟩
  have : mulϖ (T + 1) N ≤ lat (g • x * τ) := mulϖ_le_iff.2 (a.trans (lat_le.2 fun _ k => mem_lat.2 ((w.divides k).mul_left _)))
  grw [Len_le_add_share (T + 1), l, this, ← b, lat, lat, Len_span_one, pole_eq_poleAt, poleAt_mul_le_of_right w.le, poleAt_smul, zero_sub,
    show poleAt (-T) x ≤ _ from t, ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

theorem IsSummand.share_le (h : IsSummand U s e) : share U (ball E s) ≤ .ofReal ‖e‖ := by
  obtain ⟨m, b, rfl, t, rfl⟩ := h
  grw [share_le_rank (mem_ball.2 t.rest), sub_sub_cancel, rank_mul_le_left]

theorem Len_ball (s : ℝ) : Len (ball E s) (lat 1) ≤ .ofReal s := by
  obtain ⟨τ, w⟩ := exists_within E (sub_one_lt (-s))
  grw [Len_le_mul_share (s := s) (mulϖ_le_iff.2 fun x m _ k => mem_lat_one.2 (le_v_mul_of_le (r := 0) (mem_ball.1 m) k (by simp))),
    show ball E s ≤ lat τ from fun _ m => mem_lat.2 (w.divides m), lat, share_span_le, mul_one]

structure IsCopies (c : ℕ → E) : Prop where
  mean : HasMean (c 0)
  shift : ∃ g : 𝔖, g • c = c ∘ .succ

namespace IsCopies
variable (H : IsCopies c)
include H

theorem copy (k) : ∃ g : 𝔖, c k = g • c 0 :=
  let ⟨g, e⟩ := H.shift; k.rec ⟨1, by simp⟩ fun k ⟨h, f⟩ => ⟨g * h, by rw [mul_smul, ← f]; exact (congrFun e k).symm⟩

theorem ne_top (n) : Len (sums c n) (lat 1) ≠ ∞ := by
  rw [← sums.eq_1 c, ← Len.sum_chain' (chain_sums c).mono, ENNReal.sum_ne_top]
  intro k _
  obtain ⟨⟨Y, l, a, -⟩, g, e⟩ := step_quotient c ⊥ k, H.copy k
  simp only [sup_bot_eq] at a
  exact ne_top_of_le_ne_top H.mean.pole (by grw [a, ← l, lat, lat, Len_span_one, e, pole_smul])

theorem slow (h : escapingRank (sums c) = 0) : Tendsto (fun n => lam c n / n) atTop (𝓝 0) := by
  refine Valued.Measure.tendsto_of_bounds (fun _ => by unfold lam; positivity) fun ε p => ?_
  obtain ⟨δ, q, S⟩ := small_share H.mean.pole p
  obtain ⟨s, l, o⟩ := (((h ▸ tendsto_escapingRank (sums c)).eventually_le_const q).and (eventually_ge_atTop 0)).exists
  refine ⟨_, tendsto_const_div_atTop_nhds_zero_nat s, (eventually_gt_atTop 0).mono fun n z => ?_⟩
  have step (k) : Len (sums c (k + 1) ⊔ ball E s) (sums c k ⊔ ball E s) ≤ .ofReal ε := by
    obtain ⟨⟨Y, y, a, b⟩, ⟨g, e⟩, x, m⟩ := step_quotient c (ball E s) k, H.copy k, exists_summand ((chain_sums c).basis (k + 1)) s
    refine a ▸ S g _ _ (by rw [e]) y ?_
    grw [← b, share_mono le_rfl le_sup_right, share_sup_self, m.share_le, m.rank, ← l, ← le_ciSup bddAbove_rkAt (k + 1)]
  have chain := Len.sum_chain' ((chain_sums c).mono.sup (monotone_const (c := ball E s))) n
  simp only [Pi.sup_apply] at chain
  rw [sup_of_le_right (show sums c 0 ≤ ball E s from lat_le.2 (mem_ball.2 (by simpa))), Len.sup_self] at chain
  have : lam c n ≤ n * ε + s := ENNReal.toReal_le_of_le_ofReal (by positivity) <| by
    grw [Len.triangle _ (ball E s), Len_ball, ← chain, Finset.sum_le_sum fun k _ => step k, ENNReal.ofReal_add (by positivity) o]
    simp [ENNReal.ofReal_mul]
  field_simp; linarith

theorem lam_succ (n) : lam c (n + 1) - lam c n = -QuaternionForms.mean (c 0) + (rest c n).toReal := by
  obtain ⟨⟨g, G⟩, ⟨m, a⟩, m', b⟩ := H.shift, (chain_sums c).basis n, (chain_sums (c ∘ .succ)).basis n
  have T {c d : ℕ → E} {g : 𝔖} {m m'} (G : g • c = d) (a : sums c n = lat m) (b : sums d n = lat m') : pole m ≤ pole m' := by
    have := map_mem_sums (u := 1) (g := g) (U := sums d n) (fun k l => by simpa [smul_prodTo, G] using prodTo_mem l) (a ▸ self_mem_lat m)
    exact poleAt_le_of_rks fun r _ => by simpa using (mem_lat.1 (b.le this)).rks_le r
  have l : len m' = 0 := nonpos_iff_eq_zero.1 ((mem_lat.1 (b.le (prodTo_mem n.zero_le))).len_le.trans_eq len_one)
  have p := H.ne_top n
  rw [a, lat, lat, Len_span_one] at p
  have e := (T G a b).antisymm (T (inv_smul_eq_iff.2 G.symm) b a)
  have := mean_mul H.mean (b := m') ⟨by simp [l], e ▸ p⟩
  rw [lam, lam, rest, sums_succ, Len.self_sup, a, b, smul_lat]
  simp only [lat, Len_span_one, Len_one_span, QuaternionForms.mean, l, e, ENNReal.toReal_zero] at this ⊢
  linarith

omit H in
theorem _root_.QuaternionForms.Text.Parts.antitone_rest (c : ℕ → E) : Antitone (rest c) := fun _ _ l => Len.anti_right (Submodule.map_mono ((chain_sums _).mono l))

theorem rest_ne_top : rest c 0 ≠ ∞ := by rw [rest, sums, smul_lat, mul_one, lat, lat, Len_one_span]; exact H.mean.len

theorem tendsto_sub : Tendsto (fun n => lam c (n + 1) - lam c n) atTop (𝓝 (-QuaternionForms.mean (c 0) + (⨅ n, rest c n).toReal)) := by
  simp only [H.lam_succ]
  exact ((ENNReal.tendsto_toReal (ne_top_of_le_ne_top H.rest_ne_top (iInf_le _ 0))).comp (tendsto_atTop_iInf (antitone_rest c))).const_add _

theorem tendsto_div : Tendsto (fun n => lam c n / n) atTop (𝓝 (-QuaternionForms.mean (c 0) + (⨅ n, rest c n).toReal)) :=
  H.tendsto_sub.cesaro.congr fun n => by rw [Finset.sum_range_sub]; simp [lam, sums, inv_mul_eq_div]

end IsCopies

theorem iInf_Len_sup_space (h : Monotone L) (f : Fills L e) (m : u ∈ L 0) (p : len u ≠ ∞) :
    ⨅ n, Len (lat 1) (L n ⊔ space e) = ⨅ n, Len (lat 1) (L n) := by
  have g : (lat (1 : E)).FG := Submodule.fg_span_singleton _
  have z : share (space e) (⨆ n, L n) = 0 := by
    rw [show space e = ⨆ y, lat (e * y) from le_antisymm (fun _ k => let ⟨y, d⟩ := mem_space.1 k; Submodule.mem_iSup_of_mem y (by simp [d]))
      (by simp [mem_space]), share_iSup fun a b => (exists_isRow a b).imp fun _ r => by simp [mem_lat, r.left.mul_left, r.right.mul_left]]
    exact ENNReal.iSup_eq_zero.2 fun y => nonpos_iff_eq_zero.1 <| ENNReal.le_of_forall_pos_le_add fun ε q _ =>
      let ⟨n, l⟩ := f _ ⟨y, rfl⟩ ε q; by grw [← le_iSup L n, l]; simp
  rw [← Len_iSup_right g h.directed_le, ← Len_iSup_right (Y := (L · ⊔ space e)) g (h.sup monotone_const).directed_le, ← iSup_sup]
  replace m := Submodule.mem_iSup_of_mem (p := L) 0 m
  generalize ⨆ n, L n = U at z m
  suffices Len (lat 1 ⊓ (U ⊔ space e)) U = 0 by simpa [this] using (Len.inf_right (lat 1) (U ⊔ space e) U).symm
  have i := isUnit_of_len p
  refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun ε q _ => ?_)
  obtain ⟨δ, -, S⟩ := small_share (ε := ε) (len_eq_pole (Ring.mul_inverse_cancel u i) ▸ p) q
  rw [← Len.comap_eq (f := mulL u) fun x => ⟨_, Ring.mul_inverse_cancel_left u x i⟩]
  refine (S 1 (.comap (mulL u) (lat 1 ⊓ (U ⊔ space e))) (U.comap (mulL u))
    (fun x k => mem_lat.2 ⟨u * x, mem_lat_one.1 (Submodule.mem_inf.1 (Submodule.mem_comap.1 k)).1, by simp [Ring.inverse_mul_cancel_left _ _ i]⟩)
    (lat_le.2 (mul_mem_lat m v_one.ge)) ?_).trans (by simp)
  grw [share_comap_le, inf_le_right, sup_comm, share_sup_self, z]; simp

def quot (e : E) (c : ℕ → E) (k : ℕ) : E := (1 - e) * c k + e

section
variable (i : e * e = e) (o : 0 ≤ v e) (S : ∀ k, e ∣ c k * e)

include o in
theorem lat_one_eq : lat 1 = lat e ⊔ (1 - e) • lat 1 := by
  rw [smul_lat, mul_one, lat_row (m := 1) ⟨⟨_, o, by simp⟩, ⟨_, le_v_sub v_one.ge o, by simp⟩, 1, 1, by simp⟩]

include i S in
theorem quot_smul (U : Lat E) : quot e c 0 • (lat e ⊔ (1 - e) • U) = lat e ⊔ (1 - e) • c 0 • U := by
  have h := (mem_img_idem i).1 (mem_img.2 (S 0))
  rw [Submodule.smul_sup', smul_lat, ← mul_smul, ← mul_smul, quot]
  congr 2
  · linear_combination (norm := noncomm_ring) i - h
  · linear_combination (norm := noncomm_ring) h - i

include i o S

theorem sums_quot (n) : sums (quot e c) n = lat e ⊔ (1 - e) • sums c n := by
  induction n generalizing c with
  | zero => exact lat_one_eq o
  | succ n h =>
    rw [sums_succ, sums_succ, show quot e c ∘ .succ = quot e (c ∘ .succ) from rfl, h (c := c ∘ .succ) fun _ => S _, quot_smul i S, Submodule.smul_sup',
      sup_sup_distrib_left (lat e), ← lat_one_eq o]

theorem rest_quot (n) : rest (quot e c) n = Len (lat 1) (c 0 • sums (c ∘ .succ) n ⊔ space e) := by
  rw [rest, show quot e c ∘ .succ = quot e (c ∘ .succ) from rfl, sums_quot (c := c ∘ .succ) i o fun _ => S _, quot_smul i S]
  generalize c 0 • sums (c ∘ .succ) n = U
  nth_rw 1 [lat_one_eq o]
  rw [Len.sup_left, Len.eq_zero le_sup_left, zero_add, sup_left_idem, ← map_mulL, Len.map_left]
  congr 1
  refine le_antisymm (fun x m => ?_) (sup_le (fun x m => Submodule.mem_sup_right ⟨x, m, rfl⟩) fun x m => ?_)
  · obtain ⟨_, a, _, ⟨y, b, rfl⟩, f : _ + (1 - e) * y = (1 - e) * x⟩ := Submodule.mem_sup.1 m
    obtain ⟨t, -, rfl⟩ := mem_lat.1 a
    exact Submodule.mem_sup.2 ⟨y, b, _, mem_space.2 ⟨t + x - y, rfl⟩, by linear_combination (norm := noncomm_ring) f⟩
  · simp [mulL, sub_mul, (mem_img_idem i).1 m]

theorem filled_quot (X : filled c = img e) : filled (quot e c) = ⊥ := eq_bot_iff.2 fun x m => by
  have a : ⨆ n, sums (quot e c) n ≤ (⨆ n, sums c n) ⊔ space e := iSup_le fun n => sums_quot i o S n ▸
    sup_le (lat_le.2 (Submodule.mem_sup_right (self_mem_img e))) fun _ ⟨y, k, f⟩ => Submodule.mem_sup.2
      ⟨y, Submodule.mem_iSup_of_mem n k, _, mem_space.2 ⟨-y, rfl⟩, by simp [← f, add_mul, sub_eq_add_neg]⟩
  have b : e • ⨆ n, sums (quot e c) n ≤ lat 1 := by
    rw [← map_mulL, Submodule.map_iSup]
    simp [map_mulL, sums_quot i o S, Submodule.smul_sup', ← mul_smul, mul_sub, i, mem_lat_one, o]
  have := rank_le_of_core (s := -1) (mul_mem_core b m) fun y k => (rks_eq_zero_of_le (r := 0) (mem_lat_one.1 k) (by simp)).le
  simpa [(mem_img_idem i).1 (X.le (core_sup_space (X.ge (self_mem_img e)) (core_mono a m)))] using this

theorem iInf_rest_quot (p : len (c 0) ≠ ∞) (X : filled (c ∘ .succ) = img e) : ⨅ n, rest (quot e c) n = ⨅ n, rest c n := by
  have h : Monotone fun n => c 0 • sums (c ∘ .succ) n := fun _ _ l => Submodule.map_mono ((chain_sums _).mono l)
  simp only [rest_quot i o S]
  exact iInf_Len_sup_space h ((fills_iff h).2 (RIdeal.mem_of_dvd (mul_mem_core (Submodule.map_iSup ..).le (X.ge (self_mem_img e)))
    (dvd_of_rank (S 0) (rank_unit_mul (isUnit_of_len p) e).ge))) (by simp [sums]) p

theorem IsCopies.tendsto_lam [VComplete E] (H : IsCopies c) (Q : IsCopies (quot e c)) (X : filled c = img e) (Y : filled (c ∘ .succ) = img e) :
    Tendsto (fun n => lam c n / n) atTop (𝓝 (QuaternionForms.mean (quot e c 0) - QuaternionForms.mean (c 0))) := by
  obtain ⟨x, k⟩ := (chain_sums (quot e c)).exists_escapes
  obtain rfl := img_eq_bot.1 (k.core.symm.trans (filled_quot i o S X))
  have := tendsto_nhds_unique Q.tendsto_div (Q.slow (by simp [← k.rank]))
  rw [iInf_rest_quot i o S H.mean.len Y] at this
  convert H.tendsto_div using 2
  linarith

end

end QuaternionForms.Text.Parts
