import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Submodules
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull
import Gln.GaussianModel.RankTwo.Lattices.RayClasses

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ : Type} [Finite ι] [Finite κ] {s t ε : ℝ}

def leadGap (A : K.Mod ι) (X : K.Sub ι) (t : ℝ) : ℝ := rk (lead t A) + rk X - 2 * rk (lead t (A ⊓ sub X))

theorem len_layer_sub_mem {A B : K.Mod ι} (l : A ≤ B) (f : Mat ι κ) : len ((B ⊓ ball s).map f) (ball t) - len ((A ⊓ ball s).map f) (ball t) ∈
    Icc 0 (len (B ⊓ ball s) (ball t) - len (A ⊓ ball s) (ball t)) := by
  have l := inf_le_inf_right (ball s) l
  rw [len_eq_of_le_left l (ball t), len_eq_of_le_left (map_mono f l) (ball t), add_sub_cancel_right, add_sub_cancel_right]
  refine ⟨len_nonneg .., ?_⟩
  grw [← len_map_le f (B ⊓ ball s) (A ⊓ ball s ⊔ ball t), Lin.Sub.map_sup]; gcongr; simp

theorem abs_len_layer_sub_le {A : K.Mod ι} {X} (l : s ≤ t) (h : ∀ u ∈ Ico s t, leadGap A X u ≤ ε) (f : Mat ι κ) :
    |len ((A ⊓ ball s).map f) (ball t) - len ((lat X).map f) (ball (t - s))| ≤ ε * (t - s) := by
  have ⟨a, a'⟩ := len_layer_sub_mem (s := s) (t := t) (inf_le_left (a := A) (b := sub X)) f
  have ⟨b, b'⟩ := len_layer_sub_mem (s := s) (t := t) (inf_le_right (a := A) (b := sub X)) f
  have i (B : K.Mod ι) := intervalIntegrable_rk_lead B s t
  have c := intervalIntegral.integral_mono_on_of_le_Ioo l (((i A).add (i (sub X))).sub ((i (A ⊓ sub X)).const_mul 2)) (intervalIntegrable_const (c := ε))
    fun u m => by simpa [leadGap] using h u (Ioo_subset_Ico_self m)
  rw [intervalIntegral.integral_sub ((i _).add (i _)) ((i _).const_mul 2), intervalIntegral.integral_add (i _) (i _)] at c
  simp only [intervalIntegral.integral_const_mul, ← len_inf_ball_eq_integral _ l, intervalIntegral.integral_const, smul_eq_mul] at c
  rw [← len_twist s ((lat X).map f) (ball (t - s)), Hom.map_map, twist_lat, twist_ball, add_sub_cancel, abs_le]
  constructor <;> linarith

theorem leadGap_le {A : K.Mod ι} (X : K.Sub ι) {u r : ℝ} (p : 0 < r) (l : s + r ≤ u) (l' : u + r ≤ t) (a : A ≤ ball 0) (w : ball 0 ≲ A) :
    r * leadGap A X u ≤ len A (ball t) - len A (ball (t - r)) - r * rk X + 2 * len (sub X ⊓ ball s) A := by
  have h := (slope_len_ball A (sub_lt_self t p)).1
  rw [sub_sub_cancel, le_div_iff₀ p] at h
  have k := mul_excess_lead_le (sub X ⊓ ball s) (A ⊓ sub X) (show s ≤ u by linarith)
  rw [len_inf_of_le inf_le_left, lead_inf_ball _ le_rfl, lead_sub] at k
  have := rk_le_rk_add_excess (red X) (lead u (A ⊓ sub X))
  rw [red.rk_eq] at this; unfold leadGap
  nlinarith [show rk (lead u A) ≤ _ from monotone_rk_lead A (le_sub_iff_add_le.2 l'), exc_nonneg (red X) (lead u (A ⊓ sub X))]

variable {𝒰 : Ultrafilter ℕ} (V : ValuedPow 𝒰 1 K)

def Leads (z : Posn × ℝ) (A : ℕ → Posn → K.Mod ι) (Y : V.K.Res.Sub ι) : Prop := ∀ ε > 0, ∃ X : ℕ → K.Sub ι, dist (red (V.lim X)) Y ≤ ε ∧
  ∀ᶠ U in (𝓝 z).smallSets, ∀ᶠ n in 𝒰, ∀ w ∈ U, leadGap (A n w.1 ⊔ ball (z.2 + 1)) (X n) w.2 ≤ ε

namespace Leads
variable {V} {z : Posn × ℝ} {A : ℕ → Posn → K.Mod ι} {B : ℕ → Posn → K.Mod κ} {Y : V.K.Res.Sub ι} {Y' : V.K.Res.Sub κ}

theorem const (p : 0 < z.2) (X : ℕ → K.Sub ι) : Leads V z (fun n _ => lat (X n)) (red (V.lim X)) := fun ε e =>
  ⟨X, by simp [e.le], ((continuous_snd.tendsto z).eventually_mem (Ico_mem_nhds p (lt_add_one _))).smallSets.mono fun U h => .of_forall fun n w m => by
    grw [leadGap, ← le_inf (le_sup_left (b := ball (z.2 + 1))) (lat_le_sub (X n))]
    simp [lead_lat _ (h w m).1, (h w m).2, two_mul, e.le]⟩

theorem of_equicontinuous (p : 0 < z.2) (a : ∀ n u, A n u ≤ ball 0) (c : ContinuousAt (fun t => rk (lead t (ValuedProd.limMod V (A · z.1)))) z.2)
    (h : ∀ θ, ∀ ε > 0, ∃ U ∈ 𝓝 z.1, ∀ᶠ n in 𝒰, ∀ u ∈ U, ∀ u' ∈ U, len (A n u) (A n u' ⊔ ball θ) ≤ ε) :
    Leads V z A (lead z.2 (ValuedProd.limMod V (A · z.1))) := fun ε e => by
  set R := ValuedProd.limMod V (A · z.1)
  have o : ∀ᶠ _ in (𝒰 : Filter ℕ), (0 : ℝ) < 1 := by simp
  have C (k : ℝ) : Tendsto (fun r : ℝ => z.2 + k * r) (𝓝[>] 0) (𝓝 z.2) := (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨r, j, s, t, q : 0 < r⟩ := ((((c.tendsto.comp (C 2)).sub (c.tendsto.comp (C (-2)))).eventually_lt_const (u := ε / 2) (by simpa)).and
    (((C (-2)).eventually_const_lt p).and (((C 2).eventually_lt_const (lt_add_one _)).and self_mem_nhdsWithin))).exists
  simp only [Function.comp] at j
  obtain ⟨X, l, x⟩ := exists_lat_le_lead (z.2 + -2 * r) R
  obtain ⟨X, _, rfl⟩ := V.exists_lim X
  refine ⟨X, ?_, ?_⟩
  · rw [x, dist_of_le (lead_mono (by linarith) le_rfl)]
    linarith [show rk (lead z.2 R) ≤ rk (lead (z.2 + 2 * r) R) by gcongr; linarith]
  have θ : 0 < z.2 + 1 := by linarith
  have T {s} (p : 0 < s) : Tendsto (fun n => len (A n z.1) (ball s)) 𝒰 (𝓝 (len R (ball s))) := by
    simpa [a, V.limMod_bot o] using V.tendsto_len_limMod o (A · z.1) (fun _ => ⊥) p
  have T' : Tendsto (fun n => len (sub (X n) ⊓ ball (z.2 + -2 * r)) (A n z.1 ⊔ ball (z.2 + 1))) 𝒰 (𝓝 0) := by
    rw [← lat_inf_ball _ s.le, ← V.limMod_lat o, ← V.limMod_ball o s.le, ← V.limMod_inf o (s := z.2 + -2 * r) (.of_forall fun _ => le_rfl), V.limMod_le_iff o] at l
    simpa only [mul_one, div_one, lat, inf_assoc, ball_inf_ball, max_eq_left s.le, max_eq_right s.le] using l _ θ
  obtain ⟨U, u, h⟩ := h (z.2 + 1) (r * ε / 8) (by positivity)
  have k := congrArg rk x
  rw [red.rk_eq] at k
  filter_upwards [eventually_smallSets_subset.2 (prod_mem_nhds u (Icc_mem_nhds (sub_lt_self z.2 q) (lt_add_of_pos_right _ q)))] with _ m
  filter_upwards [h, ((((T (s := z.2 + 2 * r) (by linarith)).sub (T (s := z.2 + 2 * r - r) (by linarith))).sub ((V.tendsto_rk X).const_mul r)).add
    (T'.const_mul 2)).eventually_le_const (u := r * ε / 2) (by
      have := (slope_len_ball R (sub_lt_self (z.2 + 2 * r) q) (.of_le (V.limMod_le_ball _))).2
      rw [sub_sub_cancel, div_le_iff₀ q] at this; nlinarith)] with n h k w i
  obtain ⟨m, lo, hi⟩ := m i
  have h' := h _ (mem_of_mem_nhds u) _ m
  replace h := h _ m _ (mem_of_mem_nhds u)
  have tri (u u') {s} (l : s ≤ z.2 + 1) : len (A n u) (ball s) ≤ len (A n u) (A n u' ⊔ ball (z.2 + 1)) + len (A n u') (ball s) := by
    have := a n u; have := a n u'
    rw [← len_sup_of_le (Y := A n u') (ball_le_ball l)]; exact len_triangle (A n u) (A n u' ⊔ ball (z.2 + 1)) (ball s)
  have := a n z.1
  have b := len_triangle (sub (X n) ⊓ ball (z.2 + -2 * r)) (A n z.1 ⊔ ball (z.2 + 1)) (A n w.1 ⊔ ball (z.2 + 1))
  have g := leadGap_le (s := z.2 + -2 * r) (t := z.2 + 2 * r) (u := w.2) (X n) q (by linarith) (by linarith) (sup_le (a n w.1) (ball_le_ball θ.le)) (by within)
  rw [len_sup_of_le le_sup_right] at b
  rw [len_sup_of_le (ball_le_ball t.le), len_sup_of_le (ball_le_ball (by linarith))] at g
  exact le_of_mul_le_mul_left (by linarith [tri w.1 z.1 t.le, tri z.1 w.1 (s := z.2 + 2 * r - r) (by linarith)]) q

theorem prod (a : Leads V z A Y) (b : Leads V z B Y') : Leads V z (fun n u => (A n u).prod (B n u)) (Y.prod Y') := fun ε e => by
  obtain ⟨X, d, a⟩ := a _ (half_pos e)
  obtain ⟨X', d', b⟩ := b _ (half_pos e)
  refine ⟨fun n => (X n).prod (X' n), by simpa using add_le_add d d', ?_⟩
  filter_upwards [a, b] with U a b
  filter_upwards [a, b] with n a b w m
  have := add_le_add (a w m) (b w m)
  simp only [leadGap, ← ball_prod, ← Lin.Sub.prod_sup, Lax.map_prod, ← Lin.Sub.prod_inf, lead_prod, rk_prod] at this ⊢; linarith

theorem perm (a : Leads V z A Y) (g) : Leads V z (fun n u => move g (A n u)) (perm g Y) := fun ε e => by
  obtain ⟨X, d, a⟩ := a ε e
  refine ⟨fun n => Sited.perm g (X n), by simpa [red.map_perm] using d, ?_⟩
  have h (A : K.Mod ι) (t) : move g A ⊔ ball t = move g (A ⊔ ball t) := by simp
  simpa only [leadGap, h, ← move_sub, ← Hom.map_inf, lead_move, Emb.rk_eq] using a

theorem test (a : Leads V z A Y) (f : Mat ι κ) (e : 0 < ε) : ∀ᶠ U in (𝓝 z).smallSets, ∀ η > 0, ∀ᶠ n in 𝒰, ∀ u s t, s ≤ t →
    (∀ y ∈ Ico s t, (u, y) ∈ U) → |len ((A n u ⊓ ball s).map f) (ball t) - (t - s) * rk (Y.map f)| ≤ ε * (t - s) + η := by
  have e : 0 < ε / 3 := by positivity
  obtain ⟨X, d, a⟩ := a _ e
  have ⟨d, d'⟩ := abs_le.1 ((abs_rk_sub_le ..).trans ((dist_map_le f ..).trans d))
  have T {θ} (p : 0 < θ) : Tendsto (fun n => ValuedField.test θ f (X n)) 𝒰 (𝓝 (ValuedField.test θ f (V.lim X))) := by
    simpa using! V.tendsto_test f X p
  obtain ⟨δ, h, p, p'⟩ := (((tendsto_test_zero f (V.lim X)).eventually_lt_const (lt_add_of_pos_right _ e)).and (Ioo_mem_nhdsGT one_half_pos)).exists
  filter_upwards [a, eventually_smallSets_subset.2 (Metric.ball_mem_nhds z (half_pos p))] with U a b η o
  obtain ⟨θ, q, k⟩ := exists_pos_mul_lt o (rk (Y.map f))
  filter_upwards [a, (T p).eventually_le_const h, (T q).eventually_const_le ((sub_lt_self _ e).trans_le (rk_map_red_le_test f _ q))] with n a hi lo u s t l m
  have ⟨a, a'⟩ := abs_le.1 (abs_len_layer_sub_le (A := A n u ⊔ ball (z.2 + 1)) (X := X n) (ε := ε / 3) l (fun y k => a (u, y) (m y k)) f)
  rcases l.eq_or_lt with rfl | l'
  · simp [len_of_le (map_le_ball f inf_le_right), o.le]
  have l := sub_pos.2 l'
  have ⟨x, x'⟩ := abs_lt.1 (max_lt_iff.1 (b (m s ⟨le_rfl, l'⟩)).out).2
  have w : t - s ≤ δ := not_lt.1 fun w => by linarith [(abs_lt.1 (max_lt_iff.1 (b (m (s + δ) ⟨by linarith, by linarith⟩)).out).2).2]
  have c : (ball (z.2 + 1) : K.Mod ι) ≤ ball t := ball_le_ball (by linarith)
  rw [sup_comm, sup_inf_assoc_of_le _ (c.trans (ball_le_ball l'.le)), sup_comm, Lin.Sub.map_sup, len_sup_of_le (map_le_ball f c)] at a a'
  rw [← mul_test f _ l] at a a'
  refine abs_le.2 ⟨?_, by nlinarith [test_mono f (X n) w l]⟩
  rcases le_total θ (t - s) with w | w
  · nlinarith [test_mono f (X n) w q]
  · nlinarith [test_nonneg f (X n) l.le, rk_nonneg (Y.map f)]

end Leads
end RankTwoForms.Integers
