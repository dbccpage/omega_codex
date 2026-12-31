import Gln.GaussianModel.SteinbergRankThree.Line.Frames.Existence

noncomputable section
namespace SteinbergRankThree.Line
open Maass GaussianFoundations Adic Filter Topology Polynomial Module Fractions
open GaussianFoundations.Ideles (Place pnorm)
variable {K : Type} [Field K] [NumberField K] {v : Place K} {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Embedding v E)
  {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) {r : σ → ℤ} {w W : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] {d : σ → ℕ}

namespace Embedding

theorem gauss_standard {r b} (m : b ∈ disc v r) (d) : F.gauss b 0 (F.zeros (standardOrder v r d)) = F.gauss 0 0 (F.zeros (standardOrder v r d)) := by
  choose! f mem near using fun a => exists_centre (v := v) (a := a) (R := r) 0
  have inv {b} (m : b ∈ disc v r) (c) (h : c ∈ centres v 0 r) : f (c - b) ∈ centres v 0 r ∧ f (f (c - b) - -b) = c := by
    have x := sub_mem (mem_disc_of_centre h) m
    have y := sub_mem (mem_disc_of_centre (mem _ x)) (neg_mem m)
    exact ⟨mem _ x, (centre_unique h (mem _ y) (by convert add_mem (near _ x) (near _ y) using 1; abel)).symm⟩
  simp only [standardOrder, zeros_sum, map_prod, zeros_single, map_pow, gauss_X_sub_C]; simp only [← map_sub]
  refine Finset.prod_nbij' (fun c => f (c - b)) (fun c => f (c - -b)) (inv m · · |>.1) (inv (neg_mem m) · · |>.1) (inv m · · |>.2)
    (fun c h => by simpa using (inv (neg_mem m) c h).2) fun c h => ?_
  rw [F.max_norm_congr]; convert neg_mem (near _ (sub_mem (mem_disc_of_centre h) m)) using 1; abel

theorem exists_inverse {r : ℤ} {H : E[X]} (s : H.Splits) (h : ∀ z, H.IsRoot z → F.base ^ (r + 1) ≤ ‖z‖) (M : ℕ) :
    ∃ G : E[X], G.natDegree ≤ M ∧ F.base ^ M * F.gauss 0 r (1 - H * G) ≤ 1 := by
  have z : H.eval 0 ≠ 0 := fun e => (F.radius_pos _).not_ge ((h 0 e).trans_eq norm_zero)
  have e : F.gauss 0 (r + 1) H = ‖H.eval 0‖ := by
    rw [s.eq_prod_roots, map_mul, eval_mul, norm_mul, gauss_C, eval_C]; congr 1
    exact Multiset.prod_induction (fun g => F.gauss 0 (r + 1) g = ‖g.eval 0‖) _ (by simp +contextual) (by simp)
      (Multiset.forall_mem_map_iff.2 fun z m => by simpa using h z (isRoot_of_mem_roots m))
  obtain ⟨G, a, b, c⟩ : ∃ G : E[X], G.natDegree ≤ M ∧ X ^ M ∣ 1 - H * G ∧ F.gauss 0 (r + 1) (1 - H * G) ≤ 1 := by
    induction M with
    | zero => exact ⟨0, by simp⟩
    | succ M ih =>
      obtain ⟨G, a, ⟨g, b⟩, c⟩ := ih
      refine ⟨G + C (g.coeff 0 / H.eval 0) * X ^ M, (natDegree_add_le_of_degree_le a (natDegree_C_mul_X_pow_le ..)).trans M.le_succ, ?_, ?_⟩
      · obtain ⟨q, e⟩ : X ∣ g - C (g.coeff 0 / H.eval 0) * H := by simp [X_dvd_iff, coeff_zero_eq_eval_zero, z]
        exact ⟨q, by linear_combination b + X ^ M * e⟩
      · rw [mul_add, ← sub_sub, sub_eq_add_neg]
        refine (F.gauss_add_le ..).trans (max_le c (le_trans (le_of_eq ?_) ((F.le_gauss _ _ _ M).trans c)))
        have : F.gauss 0 (r + 1) X = F.base ^ (r + 1) := by simpa [(F.radius_pos _).le] using F.gauss_X_sub_C (b := 0) (j := r + 1) 0
        simp [b, e, this, coeff_X_pow_mul']; field_simp
  exact ⟨G, a, by simpa using (F.schwarz (a := 0) (s := M) 1 rfl (by simp) (by simpa)).trans c⟩

end Embedding

theorem Fractions.exists_deep (h : Tendsto r σ.𝒰 atTop) : ∃ M, Density v r M 0 ∧ ∀ B C : ℝ, ∀ᶠ i in σ.𝒰, Real.exp (B * σ.N i) / F.base ^ M i ≤ Real.exp (C * σ.N i) := by
  have t : Tendsto (fun i => (r i).toNat) σ.𝒰 atTop := tendsto_atTop.2 fun n => (h.eventually_ge_atTop n).mono (by omega)
  refine ⟨fun i => (r i).toNat * σ.N i, ((tendsto_pow_const_div_const_pow_of_one_lt 1 (Ideles.one_lt_pnorm' v)).comp t).congr'
    ((h.eventually_ge_atTop 0).mono fun i p => ?_), fun B C => ?_⟩
  · obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le p
    simp [e, mul_div_mul_right, (σ.N_pos i).ne']
  · filter_upwards [((tendsto_natCast_atTop_iff.2 t).atTop_mul_const (Real.log_pos F.one_lt)).eventually_ge_atTop (B - C)] with i l
    rw [F.base_pow_eq_exp, ← Real.exp_sub, ← sub_mul]; gcongr; linarith

theorem Poles.red_outer (P : Poles v r W ι) (R : Chart ι) (h : IsLevel v σ r) (p : 0 < W) (n : 𝒜.top R ≠ ⊥) {H₀ H₁ : σ → E[X]}
    (o : ∀ᶠ i in σ.𝒰, (H₁ i).Splits ∧ (∀ z, (H₁ i).IsRoot z → F.base ^ (r i + 1) ≤ ‖z‖) ∧ d i + (H₁ i).natDegree ≤ (P.order i).degree) :
    ((P.coords F R).red 𝒜 fun i => multiples (H₀ i * H₁ i) (d i + (H₁ i).natDegree)) = (P.coords F R).red 𝒜 fun i => multiples (H₀ i) (d i) := by
  have _ := F.base_pos
  obtain ⟨M, t, deep⟩ := exists_deep F h.tendsto
  have key {H : σ → E[X]} {e : σ → ℕ} (q : ∀ᶠ i in σ.𝒰, e i ≤ (P.order i).degree ∧ (H₀ i = 0 ↔ H i = 0) ∧ (H₀ i ≠ 0 → e i + (H₀ i).natDegree = d i + (H i).natDegree))
      (le : ((P.coords F R).red 𝒜 fun i => multiples (H₀ i) (d i - M i)) ≤ (P.coords F R).red 𝒜 fun i => multiples (H i) (e i)) :=
    eq_of_le_of_rk_le le <| (div_le_div_iff_of_pos_right (div_pos (rk_pos n) p)).1 <| (le_of_tendsto_of_tendsto
      (P.density_red F 𝒜 R h p n (Y := fun i => multiples (H i) (e i)) (q.mono fun _ q => inf_le_of_left_le (degreeLT_mono q.1)))
      (Tendsto.add (P.density_red F 𝒜 R h p n (Y := fun i => multiples (H₀ i) (d i - M i))
        (o.mono fun _ q => inf_le_of_left_le (degreeLT_mono (by omega)))) t) (q.mono fun i q => by
        dsimp only; rw [← add_div]; gcongr; norm_cast
        by_cases z : H₀ i = 0
        · rw [q.2.1.1 z, show multiples (0 : E[X]) (e i) = ⊥ by simp [multiples]]; simp
        · rw [Fractions.finrank_multiples z, Fractions.finrank_multiples (mt q.2.1.2 z)]; have := q.2.2 z; omega)).trans_eq (add_zero _)
  refine (key (o.mono fun i o => ?_) ?_).symm.trans (key (o.mono fun i o => ⟨by omega, by simp⟩) (red_mono 𝒜 _ (by simp)))
  · have z : H₁ i ≠ 0 := fun e => (F.radius_pos _).not_ge ((o.2.1 0 (by simp [e])).trans_eq norm_zero)
    exact ⟨o.2.2, by simp [z], fun y => by rw [natDegree_mul y z]; omega⟩
  refine (𝒜.sub_le_ker R fun x mod m => ?_).trans_eq (ker_near ..)
  obtain ⟨A, a⟩ := moderate_iff.1 mod
  obtain ⟨B, b⟩ := P.norm_le F
  refine near_of_forall ?_ (deep (B + A))
  filter_upwards [a, b, o, h.tendsto.eventually_ge_atTop 0] with i a b o pos
  obtain ⟨G, deg, g⟩ := F.exists_inverse o.1 o.2.1 (M i)
  obtain ⟨lt, dvd⟩ : (P.numerator F i (x i)).degree < (d i - M i : ℕ) ∧ H₀ i ∣ P.numerator F i (x i) := mem_multiples.1 (m i)
  have q : (P.numerator F i (x i) * (H₁ i * G)).degree < (d i + (H₁ i).natDegree : ℕ) := by
    by_cases z : P.numerator F i (x i) = 0
    · rw [z, zero_mul]; exact WithBot.bot_lt_coe _
    have := (natDegree_lt_iff_degree_lt z).2 lt
    exact degree_le_natDegree.trans_lt (Nat.cast_lt.2 (by grw [natDegree_mul_le, natDegree_mul_le]; omega))
  obtain ⟨y, e⟩ := (P.range_numerator F i).ge (degreeLT_mono o.2.2 (mem_degreeLT.2 q))
  refine ⟨y, mem_multiples.2 (e ▸ ⟨q, mul_dvd_mul dvd (dvd_mul_right ..)⟩), ?_⟩
  rw [add_mul, Real.exp_add, mul_div_assoc]
  refine b _ _ (by positivity) fun b m => ?_
  rw [map_sub, e, ← mul_one_sub, map_mul]
  grw [P.gauss_numerator_le, a, F.gauss_mono (h := 1 - _) (r := r i) (c := 0) pos (by simpa), (le_div_iff₀' (pow_pos F.base_pos _)).2 g]
  apply le_of_eq; ring

theorem Fractions.tendsto_floor (p : 0 ≤ w) : Tendsto (fun i => (⌊w * σ.N i⌋₊ / σ.N i : ℝ)) σ.𝒰 (𝓝 w) := (tendsto_nat_floor_mul_div_atTop p).comp σ.tendsto_cast

structure IsTower (B : Coords σ E) (r : σ → ℤ) (W u : ℝ) : Prop where
  frame (g : σ → Shift v) {d : σ → ℕ} {w} : Tendsto (fun i => d i / ((pnorm v : ℝ) ^ r i * σ.N i)) σ.𝒰 (𝓝 w) → w ≤ W →
    ∃ T, Reduces F 𝒜 B r g d T ∧ T.width = w ∧ T.unit = u
  inf {g d d' T T'} : Reduces F 𝒜 B r g d T → Reduces F 𝒜 B r g d' T' → (∀ᶠ i in σ.𝒰, d i ≤ d' i) → ∀ D, T.K D = T.K 0 ⊓ T'.K D
  outer {H₀ H₁ : σ → E[X]} {d : σ → ℕ} : (∀ᶠ i in σ.𝒰, (H₁ i).Splits ∧ (∀ z, (H₁ i).IsRoot z → F.base ^ (r i + 1) ≤ ‖z‖) ∧
      (d i + (H₁ i).natDegree : ℕ) ≤ W * ((pnorm v : ℝ) ^ r i * σ.N i)) →
    (B.red 𝒜 fun i => multiples (H₀ i * H₁ i) (d i + (H₁ i).natDegree)) = B.red 𝒜 fun i => multiples (H₀ i) (d i)

theorem Poles.exists_chart (P : Poles v r w ι) (h : IsLevel v σ r) (p : 0 < w) {S : Set Site} (c : S.Countable) : ∃ R : Chart ι, Disjoint S R.sites ∧ 𝒜.top R ≠ ⊥ :=
  (𝒜.exists_chart (P.poly h) (((P.tendsto_card h.tendsto).eventually_ne p.ne').mono fun i z => by contrapose! z; simp) c).imp fun R e =>
    ⟨e.1, fun z => by simpa using congrArg rk (e.2.symm.trans z)⟩

theorem exists_tower (h : IsLevel v σ r) (W : ℝ) {S : Set Site} (c : S.Countable) : ∃ B u, IsTower F 𝒜 B r W u ∧ Disjoint S B.chart.sites := by
  obtain ⟨V, p, lt⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop W)).exists
  let P := Poles.standard h (tendsto_floor p.le)
  obtain ⟨R, dis, n⟩ := P.exists_chart 𝒜 h p c
  have s (g) {d w} (t : Density v r d w) : P.Narrow F g d w := fun D l x deg v' => by
    obtain ⟨u, a, b⟩ := exists_between l
    let Q := Poles.standard h (tendsto_floor (t.nonneg.trans a.le))
    refine P.null_of_vanishes F Q h.tendsto b v' ((t.le (Q.tendsto_degree h.tendsto) a).mono fun i l => (deg i).trans_le (Nat.cast_le.2 l)) fun i =>
      ⟨F.gauss 0 0 (F.zeros (P.order i)) / F.gauss 0 0 (F.zeros (Q.order i)), by positivity, fun b m => by simp [P, Q, F.gauss_standard m]⟩
  refine ⟨P.coords F R, _, ⟨fun g d w t l => P.exists_reduces F 𝒜 R h p n t ((Density.le t (P.tendsto_degree h.tendsto) (l.trans_lt lt)).mono
    fun _ l => degreeLT_mono l) (s g t), @fun g d d' T T' a b l D => ?_, fun o => P.red_outer F 𝒜 R h p n ?_⟩, dis⟩
  · have := P.eq_exact F 𝒜 R h p n a.tendsto (by simpa only [Poles.range_numerator] using a.le_range) (s g a.tendsto) (isCond_near (P.exact F g d' D))
      fun _ => P.vanishes_of_near F
    rw [ker_near] at this
    rw [a.K_eq, a.K_eq, b.K_eq]; exact this (red_mono 𝒜 (P.coords F R) (by simp) l)
  · filter_upwards [o, (P.tendsto_degree h.tendsto).eventually_const_le lt] with i o l
    exact ⟨o.1, o.2.1, Nat.cast_le.1 (o.2.2.trans ((le_div_iff₀ (size_pos _ i)).1 l))⟩

end SteinbergRankThree.Line
