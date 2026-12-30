import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.HullPreservation.GaussValues
import Gln.GaussianModel.RankTwo.MainComponent.Main
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Dimension

namespace RankTwoForms.Congruence.Fibre.Choice
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology MeasureTheory RankTwoForms.Congruence.Fibre.Keeps
variable {K : Lin} [Tensor K] [ValuedField K] {P I : Type} {𝓢 : Surface K P} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {a b s t ε : ℝ}

theorem excess_layers (w : Weight P) {X : Space K P} (x : X.Valid) (U J : K.Mod Unit) (t : ℝ) (n : ℕ) (p : 0 ≤ t := by positivity) :
    excess w X U (J ⊔ twist (n * t) U) ≤ n * excess w X U (J ⊔ twist t U) := by
  induction n with
  | zero => simp [excess_of_le]
  | succ n h =>
    have e := excess_twist w X t U (J ⊔ twist (n * t) U)
    rw [Hom.map_sup, twist_twist, show t + n * t = (n + 1) * t by ring] at e
    push_cast
    linarith [excess_triangle w x U (J ⊔ twist t U) (J ⊔ twist ((n + 1) * t) U), excess_sup_le w x J (twist t U) (J ⊔ twist ((n + 1) * t) U),
      excess_of_le w X (le_sup_left (a := J) (b := twist ((n + 1) * t) U)),
      excess_mono w x (le_refl (twist t U)) (sup_le_sup_right (twist_le J p) (twist ((n + 1) * t) U))]

theorem le_share {N : Fam K P I} {κ J} (h : 𝓢.IsFrame 𝒰 N.familySample κ a b) (e : 𝓢.Sized 𝒰 κ N) (l : b ≤ a) (s0 : 0 < s) (t0 : 0 ≤ t) (top : s + s * t ≤ b)
    (i : J ≤ e.largest s b) (near : 𝓢.LengthLe 𝒰 κ N (e.largest s b) J (s ^ 3 * t ^ 2)) : s * t * (1 - 3 * t) ≤ 𝓢.share 𝒰 N J (s + s * t : ℝ) := by
  obtain ⟨-, pages, -, -, -, exact⟩ := claims 𝓢 𝒰
  have st : s ≤ s + s * t := le_add_of_nonneg_right (by positivity)
  have dens {x} (p : s ≤ x) : density a b b x = (x + (a - b)) * x := by rw [density, posPart_of_nonneg, posPart_of_nonneg] <;> linarith
  have int (x y) : IntervalIntegrable (density a b b) volume x y := Continuous.intervalIntegrable (by unfold density; fun_prop) ..
  have ab : 0 ≤ a - b := by linarith
  have up := pages.dim_le (m := (s + s * t : ℝ)) h ((e.has_largest s b).of_le e.toEven i).snd h.flat.snd_pos.le (fun _ => s0.le.trans st) (by positivity)
    fun _ _ => (dens st).le
  have low := e.dim_le_add_length (i.trans (e.largest_le _ _)) near (s + s * t : ℝ) b
  rw [e.dim_largest (fun _ => st) le_rfl, exact.dim_eq h (le_min l le_rfl) fun _ => ⟨s0.le.trans st, top⟩,
    exact.dim_eq h (le_min l le_rfl) fun _ => ⟨s0.le, st.trans top⟩] at low
  have mean := intervalIntegral.integral_mono_on (f := fun _ => (s + (a - b)) * s) st (by simp) (int ..) fun x m => by rw [dens m.1]; nlinarith [m.1]
  simp only [SimpleFunc.coe_const, Function.const, integral_const, probReal_univ, intervalIntegral.integral_const, smul_eq_mul, one_mul] at low mean
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (s + s * t + (a - b)) * (s + s * t))
  linarith [intervalIntegral.integral_add_adjacent_intervals (int s (s + s * t)) (int _ b),
    (by positivity : 0 ≤ s ^ 2 * t ^ 2 * (s * t * (5 + 3 * t) + (a - b) * (2 + 3 * t)))]

theorem exists_shallow {X : I → Frame K P} (x : ∀ i, (X i).Valid) (h : 𝓢.IsFrame 𝒰 (fun i => (X i).toSample₂) (fun i => (X i).κ) a b) (l : b ≤ a) (e0 : 0 < ε) :
    ∃ c, ∃ d > 0, ∀ η > 0, ∀ᶠ i in 𝒰, ∃ Y, (X i).Holds 𝓢 0 b c η Y ∧
      ∀ J, twist b (X i).lat ≤ J → (X i).len Y J ≤ d → excess 𝓢.w (X i).1 (X i).lat J ≤ ε := by
  have b0 := h.flat.snd_pos
  have e : 𝓢.Sized 𝒰 (fun i => (X i).κ) (fam x) := Surface.Flat.sized (N := fam x) h.flat
  have rank (i) : 𝓢.w ((fam x).familySample i).rank = (X i).rank := (x i).mean_rank _
  obtain ⟨n, n2, big⟩ := ((eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (6 * b / ε))).exists
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast n2
  obtain ⟨t, t0, nt⟩ : ∃ t > (0 : ℝ), n * t = 1 := ⟨(n : ℝ)⁻¹, by positivity, by field_simp⟩
  have t2 : t ≤ 1 / 2 := by nlinarith
  have has := e.has_largest (b * t : ℝ) b
  have deep := e.twist_le_largest (m := (b * t : ℝ)) b0.le (fun _ => show b * t ≤ b by nlinarith) le_rfl
  set Y := e.largest (b * t : ℝ) b
  have key : ∀ᶠ i in 𝒰, ∀ J, Y i ≲ J → len (Y i) J ≤ (b * t) ^ 3 * t ^ 2 * ((X i).κ * (X i).rank) →
      b * t * t * (1 - 4 * t) ≤ (X i).share 𝓢.w (fun _ => b * t + b * t * t) (Y i ⊓ J) := by
    by_contra! no
    obtain ⟨J, j⟩ := no.choice
    have low := le_share (N := fam x) (J := Y ⊓ J) h e l (mul_pos b0 t0) t0.le (by nlinarith [mul_pos b0 t0]) inf_le_left fun γ g => j.mono fun i j =>
      ⟨Within.rfl.inf j.1, by rw [Pi.inf_apply, len_inf, rank]; nlinarith [j.2.1, (x i).unit_pos]⟩
    have := le_of_tendsto (b := b * t * t * (1 - 4 * t)) (e.tendsto_share (Y := Y ⊓ J) (inf_le_left.trans has.le) (b * t + b * t * t : ℝ))
      (j.mono fun i j => by rw [rank]; exact j.2.2.le)
    linarith [(by positivity : 0 < b * t * t * t)]
  refine ⟨𝓢.dim 𝒰 (fun i => (X i).κ) (fam x) (fam x).lat (b * t : ℝ) b, (b * t) ^ 3 * t ^ 2, by positivity, fun η p => ?_⟩
  filter_upwards [key, (e.share_eq_zero_iff has.le).1 has.points (b * t * t * t) (by positivity), (e.gaussShare_eq_zero_iff has.le).1 has.gauss η p,
    e.lengthLe_dim le_rfl (b * t : ℝ) b η p] with i key points gauss ⟨w, length⟩
  have le : Y i ≤ (X i).lat := has.le i
  have v := (x i).1
  rw [rank, ← div_le_iff₀ v.rank_pos] at points gauss
  rw [rank, ← div_le_iff₀ (x i).unit_pos] at length
  refine ⟨Y i, ⟨le, w, (add_le_add ((share_eq 𝓢.w (X i).1 0 _).trans (excess_of_le _ _ (by simpa))).le gauss).trans_eq (zero_add _), length⟩, fun J j near => ?_⟩
  have d : twist b (X i).lat ≤ Y i ⊓ J := le_inf (deep i) j
  have u : (X i).lat ≲ Y i ⊓ J := ⟨b, d⟩
  specialize key J ((Within.of_le le).trans ⟨b, j⟩) ((div_le_iff₀ (x i).unit_pos).1 near)
  have points := (excess_mono 𝓢.w v (inf_le_left (a := Y i) (b := J)) (le_refl (twist (b * t) (X i).lat))).trans points
  refine (excess_mono 𝓢.w v le_rfl inf_le_right u).trans ?_
  have le := inf_le_of_left_le (b := J) le
  generalize Y i ⊓ J = Z at *
  have all := excess_layers 𝓢.w v (twist (b * t) (X i).lat) Z (b * t * t) (n * n)
  have one := excess_sup 𝓢.w (X i).1 (twist (b * t) (X i).lat) Z (twist (b * t * t) (twist (b * t) (X i).lat))
  have whole := excess_mono 𝓢.w v (le_sup_left (a := twist (b * t) (X i).lat) (b := Z)) (le_refl (twist (b * t * t) (twist (b * t) (X i).lat)))
  rw [sup_comm, excess_sup 𝓢.w (X i).1 Z (twist (b * t) (X i).lat) _, sup_of_le_left (twist_le _ (by positivity)), excess_self 𝓢.w v _ (by positivity)] at one
  have nn : (n * n : ℕ) * (b * t * t) = b := by push_cast; linear_combination b * (n * t + 1) * nt
  rw [nn, sup_of_le_left (((twist b).mono (twist_le _ (by positivity))).trans d)] at all
  rw [share_eq, add_comm, ← twist_twist] at key
  have : excess 𝓢.w (X i).1 (twist (b * t) (X i).lat) Z ≤ b * (5 * t) := by
    refine all.trans ((mul_le_mul_of_nonneg_left (show _ ≤ b * t * t * (5 * t) by linarith) (by positivity)).trans_eq ?_); rw [← mul_assoc, nn]
  rw [div_le_iff₀ e0] at big
  linear_combination excess_triangle 𝓢.w v (X i).lat (twist (b * t) (X i).lat) Z + excess_self 𝓢.w v (X i).lat (mul_pos b0 t0).le + this + t * big + ε * nt

end RankTwoForms.Congruence.Fibre.Choice
