import Gln.GaussianModel.Foundations.Motives.GaloisMarks.Means
import Gln.GaussianModel.Foundations.Motives.GaloisMarks.StripProfiles
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Motives.Marks
open MeasureTheory Set Real Filter Topology
open Integers (PrimePlace placesOver window primesIn log_prime_pos prime_pos weight_pos)
open scoped BigOperators
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {D : PrimeDivisors L Nat.Primes} {G : Type} [Group G] [Fintype G] {I : Type*}
  {w : ℕ} {δ e ε ξ P H H' : ℝ} {N X : L.Sub Unit}

def shares (N : L.Sub Unit) (x : I → L.Sub Unit) (t : Term I) : ℝ := (rk (t.eval fun i => x i ⊔ N) - rk N) / (1 - rk N)

def Light (H : ℝ) (N X : L.Sub Unit) : Prop := Tracks (H * (1 - rk N)) (X ⊔ N) fun v a => redAt v a X ⊔ redAt v a N

namespace Light

theorem mono (h : Light H N X) (l : H ≤ H') : Light H' N X := Tracks.le h (mul_le_mul_of_nonneg_right l (sub_nonneg.2 (rk_le_one N)))

theorem of_ht (x : Bdl X) (n : Bdl N) (l : ht X + ht N - ht (X ⊓ N) ≤ H * (1 - rk N)) : Light H N X :=
  ⟨Bdl.sup x n, (cost_lengthBound_sup x n).mono (by linarith) fun v _ a _ => by simp [dist_of_le ((redAt v a).sup_le X N)]⟩

theorem of_trimmed (x : Trimmed H X) (p : 0 ≤ H) (n : Bdl N) (l : ht N ≤ H' * (1 - rk N)) : Light (H + H') N X := of_ht x.bdl n <| by
  have := x.ht_sub_ht_inf_le_mul_exc n; grw [exc, rk_le_one (X ⊔ N)] at this; linarith

theorem of_indep (i : Indep X N) (x : Bdl X) (n : Bdl N) (k : ht X ≤ H) (l : ht N ≤ H' * (1 - rk N)) : Light (H + H') N X := of_ht x n <| by
  rw [i.ht_inf x n]; nlinarith [rk_le_one N, rk_nonneg X, ht_nonneg n]

theorem of_le (k : N ≤ X) (x : Bdl X) (l : ht X ≤ H * (1 - rk N)) : Light H N X := by
  simpa only [Light, sup_eq_left.2 k, fun v a => sup_eq_left.2 ((redAt v a).mono k)] using (Tracks.leaf x).le l

theorem tracks {x : I → L.Sub Unit} (h : ∀ i, Light H N (x i)) (t : Term I) :
    Tracks (t.size * (H * (1 - rk N))) (t.eval fun i => x i ⊔ N) fun v a => t.eval fun i => redAt v a (x i) ⊔ redAt v a N := by
  induction t with
  | leaf i => exact Tracks.le (h i) (by simp)
  | sup s t a b => exact (a.sup b).le (add_mul ..).ge
  | inf s t a b => exact (a.inf b).le (add_mul ..).ge

end Light

structure Short (w : ℕ) (δ e : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 10
  ge : (w : ℝ)⁻¹ ≤ δ
  thick : 0 < e
  thin : 2 * e ≤ w
  deep : (w : ℝ)⁻¹ ≤ e

theorem Short.fits (s : Short w δ e) : Fits w (δ * (1 + δ)) (e * (1 + δ)) := by obtain ⟨⟩ := s; constructor <;> nlinarith

abbrev Strips.Kb (A : Strips D G) (w : ℕ) (δ e ξ : ℝ) (g : G) := A.K w ξ (δ * (1 + δ)) (e * (1 + δ)) g

namespace Setup.BoundsData
variable {A : Setup D G} (h : A.BoundsData w) (s : Short w δ e) (f : Beyond (w ^ 5) P)
include h s f

omit [Locals L] [Fintype G] in
theorem window_mem : δ - δ ^ 2 ≤ (window D δ P).real univ ∧ (window D δ P).real univ ≤ δ + δ ^ 2 := by
  have := h.pos
  have : (((w : ℝ) ^ 5) ^ 2)⁻¹ ≤ δ ^ 2 := by grw [← h.le_pow 5, ← inv_pow, s.ge]
  rw [real_window]; constructor <;> linarith [(h.pow 5).weight f s.pos.le le_rfl]

omit s [Locals L] in
theorem ae_fine : ∀ᵐ ω ∂window D δ P, log ω.1 ∈ Ico P (P + δ) ∧ A.Fine ω :=
  ae_window fun _ m => (Strips.ae_fine ((h.pow 5).far_good f m.1)).mono fun _ k => ⟨m, k⟩

omit f [Locals L] [Fintype G] in
theorem redLE_thick_K_Kp {ω : PrimePlace L} (o : A.Fine ω) (m : log ω.1 ∈ Ico P (P + δ)) (ξ g) {d} (p : 0 < d) (l : d ≤ e) :
    ReductionLE ω.2 (D.thick d (ξ - A.t) ω) (A.K w ξ (δ * (1 + δ)) (d + e * δ) g) (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω)) := by
  have := h.pos; have := s.thick; have := s.pos
  have a : (((w : ℝ) ^ 5) ^ 2)⁻¹ ≤ δ ^ 2 := by grw [← h.le_pow 5, ← inv_pow, s.ge]
  have b : (((w : ℝ) ^ 5) ^ 5)⁻¹ ≤ e * δ := by grw [← s.ge, ← s.deep]; field_simp; exact (h.pow 23).one_le
  exact o.crosses g ⟨s.fits.pos, s.fits.le, by positivity, by linarith [s.fits.thin]⟩ (by positivity) p (by linarith) (by linarith [m.2]) (by linarith [m.1])

omit [Locals L] in
theorem negligible (x) : w ^ 12 * exp x / (e * exp x * exp P) / (Fintype.card G * cop G w) ≤ δ ^ 2 := by
  have := h.pos; have := s.thick
  unfold cop co
  grw [← s.ge, ← s.deep, ← show _ ≤ exp P from f]; field_simp; exact (h.pow 9).one_le

variable [Stepanov L]

theorem far_images {Q : G → L.Sub Unit} (b : ∀ g, Bdl (Q g)) (l : ∀ g, A.Kb w δ e ξ g ≤ Q g) (t : ∑ g, ht (Q g) ≤ w ^ 12 * exp (ξ - A.t)) :
    MeanLE (window D δ P) (8 * δ ^ 2) fun ω => 𝔼 g, ((1 - rk (redAt ω.2 (D.thick e (ξ - A.t) ω) (Q g) ⊔
      redAt _ _ (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω)))) / cop G w - (1 - rk (Q g)) / (1 - rk (A.Kb w δ e ξ g))) := by
  have k := h.pow 5; have i := h.fits k; have pw := h.pos; have pe := s.thick; have pδ := s.pos
  have pc : 0 < cop G w := i.co_pos; have pb := s.fits.co_pos (G := G)
  obtain ⟨W, W'⟩ := h.window_mem s f
  obtain ⟨X, x, le, tX, r⟩ : ∃ X, Bdl X ∧ (∀ g, X ≤ Q g) ∧ ht X ≤ w ^ 12 * exp (ξ - A.t) ∧ 1 - rk X ≤ ∑ g, (1 - rk (Q g)) :=
    ⟨Finset.univ.inf Q, Bdl.finsetInf fun g _ => b g, fun g => Finset.inf_le (by simp), (ht_finsetInf_le fun g _ => b g).trans t,
      by simpa [exc] using excess_inf_le_sum₇ ⊤ .univ Q⟩
  set K := A.StripKernel w (w ^ 5) (ξ + P + δ)
  set u := fun (g) (ω : PrimePlace L) => 1 - rk (redAt ω.2 (D.thick e (ξ - A.t) ω) X ⊔ redAt _ _ (K g))
  have int g : Integrable (u g) (window D δ P) := (integrable_const 1).sub (integrable_rk (Families.sup _ (Meas.redAt _) (Meas.redAt _)) pe)
  have E : exp (ξ + P + δ - A.t) = exp (ξ - A.t) * exp P * exp δ := by rw [← exp_add, ← exp_add]; ring_nf
  have c := Stepanov.count (w := w) (Sheaf.sheaf X) (primesIn δ P) (fun _ p => e * log p * exp (ξ - A.t))
    (h.isLocalizedTestProfile_probe k (ξ + P + δ) 1 le_rfl (by linarith [k.inv_le 2])) (by simpa using pw) (fun _ p _ => by have := log_prime_pos p; positivity) fun _ => by
      calc _ ≤ ∑ p ∈ primesIn δ P, log p / p * (e * exp (ξ + P + δ - A.t)) := Finset.sum_le_sum fun p m => by
            have := log_prime_pos p; have := prime_pos p
            rw [E]; field_simp; rw [← exp_add, ← log_le_iff_le_exp this]; exact (Integers.mem_primesIn.1 m).2.le
        _ ≤ _ := by
          rw [← Finset.sum_mul, ← degree_weights, ← real_window (D := D)]
          gcongr ?_ * (?_ * _) <;> nlinarith [k.inv_le 2, s.le, s.thin]
  simp only [mul_one, A.sum_mass _ _ i.pos.le, Sheaf.sat_sheaf x, Sheaf.height_sheaf x] at c
  replace c : e * exp (ξ - A.t) * exp P * ∑ g, ∫ ω, u g ω ∂window D δ P ≤ _ := le_trans (by
    simp only [integral_window (int _), Finset.mul_sum]; gcongr ∑ g, ∑ p ∈ _, ?_ with g _ p m
    rw [← mul_assoc]
    refine mul_le_mul (by grw [mul_assoc, weight_le_log (Integers.mem_primesIn.1 m).1, mul_right_comm])
      (integral_congr_ae ((ae_liesOver D p).mono fun v o => ?_)).le (integral_nonneg fun _ => sub_nonneg.2 (rk_le_one _))
      (by have := log_prime_pos p; positivity)
    have a := thick_pos (ω := (p, v)) o pe (ξ - A.t)
    change _ = 1 - Places.lenTo (_ ⊔ Sheaf.sheaf (K g)) v (D.thick e (ξ - A.t) (p, v)) / D.thick e (ξ - A.t) (p, v)
    rw [← o.regular.rk_imAt a, mul_div_cancel_left₀ _ a.ne', imAt_sup, imAt_sheaf _ _ x, imAt_sheaf _ _ (A.bundle_strip_kernel _ _ i)]) c
  set σ := 𝔼 g, (1 - rk (Q g)) / (1 - rk (A.Kb w δ e ξ g)) with hσ
  have σ₁ : σ ≤ 1 := Finset.expect_le Finset.univ_nonempty fun g _ => div_le_one_of_le₀ (by grw [l g]) (sub_nonneg.2 (rk_le_one _))
  have σ₀ : 0 ≤ σ := Finset.expect_nonneg fun g _ => div_nonneg (sub_nonneg.2 (rk_le_one _)) (sub_nonneg.2 (rk_le_one _))
  have sum : ∑ g, (1 - rk (Q g)) = e * δ * (1 + δ) ^ 2 / w * σ := by
    simp only [hσ, A.rk_K _ _ s.fits, sub_sub_cancel, Fintype.expect_eq_sum_div_card, ← Finset.sum_div, co]; field_simp
  refine (((MeanLE.sum .univ fun g => .of (int g)).div (c := Fintype.card G * cop G w) (by positivity)).add (.const _ (-σ))).mono ?_ (.of_forall fun ω => ?_)
  · clear_value σ
    grw [r, sum, tX, ← le_div_iff₀' (by positivity), add_div, E] at c
    grw [c, add_div, h.negligible s f]
    have a : exp δ ≤ 1 + 2 * δ := by
      have := abs_exp_sub_one_le (x := δ); rw [abs_of_pos pδ] at this; linarith [(abs_le.1 (this (by linarith [s.le]))).2]
    have b : 10000 * (((w : ℝ) ^ 9)⁻¹ / e) ≤ δ ^ 2 := by grw [← s.ge, ← s.deep]; field_simp; exact (h.pow 6).big
    calc _ = exp δ * (δ * (1 + δ) ^ 2 * σ + 6 * (((w : ℝ) ^ 9)⁻¹ / e)) + δ ^ 2 - (window D δ P).real univ * σ := by unfold cop co; field_simp; ring
      _ ≤ (1 + 2 * δ) * (δ * (1 + δ) ^ 2 * σ + 6 * (δ ^ 2 / 12)) + δ ^ 2 - (δ - δ ^ 2) * σ := by gcongr ?_ * (_ + 6 * ?_) + _ - ?_ * _; linarith [sq_nonneg δ]
      _ = δ ^ 2 * ((5 + 5 * δ + 2 * δ ^ 2) * σ + 3 / 2 + δ) := by ring
      _ ≤ _ := by rw [mul_comm]; gcongr; grw [σ₁, s.le]; norm_num
  · rw [Finset.expect_sub_distrib, ← div_div, ← Fintype.expect_eq_sum_div_card, ← expect_mul_right (u · ω) (A.F ω), Finset.expect_div, sub_eq_add_neg]
    simp only [u]; gcongr with g; exact le g

theorem far_terms {x : G → I → L.Sub Unit} {R : G → ∀ ω : PrimePlace L, I → (Loc ω.2 (D.thick e (ξ - A.t) ω)).Sub Unit}
    (m : ∀ g i, Meas Prod.snd (D.thick e (ξ - A.t)) (R g · i)) (o : ∀ g ω i, On A.C.sitesᶜ (R g ω i))
    (l : ∀ g i, Light (w ^ 11 * exp (ξ - A.t)) (A.Kb w δ e ξ g) (x g i)) (p : 0 ≤ ε)
    (near : ∀ ω : PrimePlace L, log ω.1 ∈ Ico P (P + δ) → A.Fine ω → ∀ i,
      𝔼 g, exc (redAt _ _ (x g i)) (R g ω i ⊔ redAt _ _ (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω))) ≤ ε * cop G w)
    (t : Term I) (n : t.size ≤ w) :
    𝔼 g, max (∫ ω, shares (A.Kb w δ e ξ g) (x g) t - rk (t.eval (R g ω)) ∂window D δ P) 0 ≤ δ * (9 * δ + 2 * (t.size * ε)) := by
  classical
  have k := h.pow 5; have i := h.fits k; have pw := h.pos; have pe := s.thick; have pδ := s.pos; have := t.size_pos
  have pc : 0 < cop G w := i.co_pos; have pb := s.fits.co_pos (G := G)
  obtain ⟨U, hU⟩ : ∃ U : G → Prop, ∀ g, U g ↔ 0 < ∫ ω, shares (A.Kb w δ e ξ g) (x g) t - rk (t.eval (R g ω)) ∂window D δ P := ⟨_, fun _ => .rfl⟩
  set d := fun (g ω) => if U g then shares (A.Kb w δ e ξ g) (x g) t - rk (t.eval (R g ω)) else 0
  have int g : Integrable (d g) (window D δ P) := by
    simp only [d]; split_ifs; exacts [(integrable_const _).sub (integrable_rk (meas_eval (m g) t) pe), integrable_const _]
  refine le_trans (b := ∫ ω, 𝔼 g, d g ω ∂window D δ P) ?_ (MeanLE.integral_le ?_ (integrable_expect int))
  · rw [integral_expect int]; gcongr with g; simp only [d]; split_ifs with u <;> rw [hU] at u; exacts [max_le le_rfl u.le, by simpa using not_lt.1 u]
  have T g := Light.tracks (l g) t
  have sum : ∑ g, t.size * (w ^ 11 * exp (ξ - A.t) * (1 - rk (A.Kb w δ e ξ g))) ≤ w ^ 12 * exp (ξ - A.t) := by
    simp only [A.rk_K _ _ s.fits, sub_sub_cancel, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, co]; grw [n, s.fits.lt]; field_simp; rfl
  have a := h.far_images s f (ξ := ξ) (Q := fun g => if U g then t.eval fun i => x g i ⊔ A.Kb w δ e ξ g else ⊤)
    (fun g => by split_ifs; exacts [(T g).bdl, Bdl.top]) (fun g => by split_ifs; exacts [t.le_eval fun _ => le_sup_right, le_top])
    (le_trans (by gcongr with g; split_ifs <;> linarith [(T g).sharp.nonneg, ht_nonneg (T g).bdl, ht_top (L := L) (ι := Unit)]) sum)
  have b := ((mean_thick (D := D) ((HasTotalLengthLeCost.sum fun g _ => (T g).hasTotalLengthLeCost_dist_of_tracks).le sum) pe (ξ - A.t) δ P).div (by positivity)).le (h.negligible s f _)
  refine ((a.add b).add (.const _ (t.size * ε))).mono ?_ ((h.ae_fine f).mono fun ω ⟨mem, fine⟩ => ?_)
  · grw [(h.window_mem s f).2, show δ + δ ^ 2 ≤ 2 * δ by nlinarith [s.le]]; linarith
  have c := t.expect_sum_le (near ω mem fine)
  rw [← mul_assoc, ← div_le_iff₀ pc] at c
  grw [← c, ← div_div, ← Fintype.expect_eq_sum_div_card, Finset.expect_div, Finset.expect_div, ← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
  gcongr with g
  have cross := (h.redLE_thick_K_Kp s fine mem ξ g pe le_rfl).le fine.regular (thick_pos fine.1 pe _)
  rw [← mul_one_add] at cross
  have rK : rk (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω)) = 1 - cop G w := A.rk_K _ _ i
  have oK : On A.C.sitesᶜᶜ (A.StripKernel w (w ^ 5) (ξ + P + δ) (g * A.F ω)) := by simpa using A.on_K ..
  generalize A.StripKernel w _ _ _ = K at *
  have rN : 0 < 1 - rk (A.Kb w δ e ξ g) := by rwa [A.rk_K _ _ s.fits, sub_sub_cancel]
  simp only [d]; change redAt _ _ (A.Kb w δ e ξ g) ≤ _ at cross
  generalize A.Kb w δ e ξ g = N at *
  have pos := t.sum_nonneg fun i => exc_nonneg (redAt _ _ (x g i)) (R g ω i ⊔ redAt _ _ K)
  split_ifs; swap
  · simp; positivity
  have o' := t.eval_mem (Flag.isLat_class (On _)) (o g ω)
  have u := (t.exc_eval_le_sum (fun i => redAt _ _ (x g i) ⊔ redAt _ _ N) fun i => R g ω i ⊔ redAt _ _ K).trans <|
    t.sum_mono fun i => (excess_sup_le₂ ..).trans_eq (by rw [excess_eq_zero₂.2 (le_sup_of_le_right cross), add_zero])
  rw [← t.map_eval (Flag.isLat_class (On _)) (o g ω) (· ⊔ redAt _ _ K) (fun _ _ _ _ => sup_sup_distrib_right ..) fun _ _ a b => inf_sup_redAt a b oK] at u
  have v := (excess_triangle₄ (redAt _ _ (t.eval fun i => x g i ⊔ N)) _ _).trans (add_le_add ((excess_le_dist₂ ..).trans (dist_comm ..).le) u)
  have y := rk_sup_add_inf (t.eval (R g ω)) (redAt _ _ K)
  rw [rk_inf_redAt o' oK, Spec.rk_eq, rK] at y
  have z := rk_mono (sup_le_sup_left (le_sup_right (a := t.eval (R g ω)) (b := redAt _ _ K)) (redAt _ _ (t.eval fun i => x g i ⊔ N)))
  rw [exc] at v
  rw [show shares N (x g) t = 1 - (1 - rk (t.eval fun i => x g i ⊔ N)) / (1 - rk N) by unfold shares; field_simp; ring]
  generalize _ / (1 - rk N) = q; field_simp; linarith

end Setup.BoundsData
end GaussianFoundations.Motives.Marks
