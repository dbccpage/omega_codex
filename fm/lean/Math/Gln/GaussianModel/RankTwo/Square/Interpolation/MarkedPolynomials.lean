import Gln.GaussianModel.RankTwo.Square.Interpolation.ZeroCount
import Gln.GaussianModel.RankTwo.Square.Interpolation.MarkedJets
import Gln.GaussianModel.MaassForms.RichFields.RichSubfields

namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {P P' : SubField L}
  {A : Posn → L.Sub ι} {η ε ℓ h r w H : ℝ} {n : ℕ}

private theorem off (F : Q.Factor) {X : L.Sub ι} (l : Low P η H X) (o : On F.sitesᶜ X) : ∃ B, P B ∧ Bdl B ∧ On F.sitesᶜ B ∧ dist B X ≤ η ∧ ht B ≤ H := by
  obtain ⟨B, m, b, d, l⟩ := l
  obtain ⟨g, e, o⟩ := Maass.exists_perm_off F.countable o B
  exact ⟨perm g B, by simpa, by simpa, o, by rw [← e]; simpa, by rwa [ht_perm g b]⟩

theorem Factor.le_rk_marks (F : Q.Factor) {B : ℕ → L.Sub ι} (l : 0 ≤ ℓ) (p : 0 ≤ h) (t : ℕ → Posn) (b : ∀ j < n, On F.sitesᶜ (B j) ∧ r ≤ rk (B j))
    (k : w ∈ Icc 0 F.width) : Nat.card ι * w - n * ℓ * h * (Nat.card ι - r) ≤ F.width * rk (F.marked (.range n) (fun j => strip (t j) ℓ h) B w) := by
  simp only [← Finset.mem_range] at b
  grw [← F.le_rk_marked (fun _ _ => profile_strip p) (fun j m => (b j m).1) k.1 k.2,
    Finset.sum_le_card_nsmul _ _ (ℓ * h * (Nat.card ι - r)) fun j m => by grw [mass_strip l, (b j m).2]]
  simp [mul_assoc]

theorem Factor.eventually_low_marks (F : Q.Factor) (low : ∀ᶠ t in Posn.atBot, Low P η H (A t)) (o : ∀ t, On F.sitesᶜ (A t)) (l : 0 ≤ ℓ) (p : 0 ≤ h) (n : ℕ)
    (e : 0 < ε) : ∀ᶠ s in Posn.atBot, ∃ B : ℕ → L.Sub ι, (∀ j < n, P (B j) ∧ On F.sitesᶜ (B j) ∧ dist (B j) (A (s + rowAt ℓ j)) ≤ η) ∧ ∀ w,
      Bdl (F.marked (.range n) (fun j => strip (s + rowAt ℓ j) ℓ h) B w) ∧
        F.width * ht (F.marked (.range n) (fun j => strip (s + rowAt ℓ j) ℓ h) B w) ≤ n * ℓ * h * H + ε := by
  have v := F.width_pos
  obtain ⟨κ, k, small⟩ := exists_pos_mul_lt e (n * (Nat.card ι * F.width))
  have tiny : ∀ᶠ t in Posn.atBot, ht (F.K (strip t ℓ h)) ≤ κ :=
    (((tendsto_exp_atBot.comp Posn.tendsto_fst_atBot).mul_const (comass (strip 0 ℓ h) + Q.E (strip 0 ℓ h) / F.width)).eventually_le_const (u := κ) (by simpa)).mono fun t (m : exp t.1 * _ ≤ κ) => by
      have f : Q.Tame (strip 0 ℓ h) := Q.tame_strip p
      have := F.ht_K_le (f.shift t)
      rw [f.E_shift, comass_shift, shift_strip, zero_add] at this; linear_combination this + m
  filter_upwards [(Finset.range n).eventually_all.2 fun j _ => (Posn.tendsto_add_atBot (rowAt ℓ j)).eventually (low.and tiny)] with s all
  choose! B m b o d le using fun j m => off F (all j m).1 (o _)
  have K t := F.bundle_K (Q.tame_strip p : Q.Tame (strip t ℓ h))
  have each j m := Bdl.sup (b j m) (Bdl.pow (K (s + rowAt ℓ j)))
  refine ⟨B, by simp_all, fun w => ⟨Bdl.inf (Bdl.pow (F.bundle_T w)) (Bdl.finsetInf each), ?_⟩⟩
  grw [marked, inf_comm, ht_inf_neutral (Bdl.finsetInf each) (Neutral.pow (F.neutral_T w)), ht_finsetInf_le each, Finset.mul_sum,
    Finset.sum_le_card_nsmul _ _ (ℓ * h * H + Nat.card ι * F.width * κ) fun j m => ?_]
  · simp only [Finset.card_range, nsmul_eq_mul]; linarith
  have := ht_nonneg (b j m); have := ht_nonneg (K (s + rowAt ℓ j))
  grw [ht_sup_pow (b j m) (K _) (F.indep_K (o j m) _), mul_add, ← mul_assoc, F.width_mul_corank_kernel_le (profile_strip p), mass_strip l, le j m, ← rk_nonneg (B j),
    show ht (F.K (strip (s + rowAt ℓ j) ℓ h)) ≤ κ from (all j m).2] <;> linarith [(Nat.card ι).cast_nonneg (α := ℝ)]

theorem IsFn.exists_marks [Q.Crossings] [Q.Division] (f : Q.IsFn P A) (F : Q.Factor) (o : ∀ t, On F.sitesᶜ (A t)) (e : 0 < ε) (e₁ : ε ≤ 1)
    (low : ∃ᶠ t in Posn.atTop, Low P' (ε ^ 2 / 12) (ε ^ 2 / 12 * F.width * exp t.1) (A t)) :
    ∃ (n : ℕ) (ℓ h : ℝ), 0 < ℓ ∧ 0 < h ∧ n * ℓ * h = (1 + ε) * F.width ∧ ∀ᶠ s in cocompact Posn, ∀ B : ℕ → L.Sub ι,
      (∀ j < n, On F.sitesᶜ (B j) ∧ exc (B j) (A (s + rowAt ℓ j)) ≤ ε ^ 2 / 12) →
      ∀ w < F.width, F.Follows ε (F.marked (.range n) (fun j => strip (s + rowAt ℓ j) ℓ h) B w) A := by
  have v := F.width_pos
  obtain ⟨ℓ, l, count⟩ := f.count (ε := ε ^ 2 / 12) (by positivity)
  obtain ⟨n, n₀, thin⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat ((1 + ε) * F.width / ℓ)).eventually_le_const l)).exists
  have all : n * ℓ * ((1 + ε) * F.width / ℓ / n) = (1 + ε) * F.width := by field_simp
  refine ⟨n, ℓ, _, l, by positivity, all, (count ℓ ⟨l, le_rfl⟩ _ ⟨by positivity, thin⟩ n).mono fun s count B b w lt => ?_⟩
  refine f.follows_marked F (fun j m => ⟨by profile, (b j (Finset.mem_range.1 m)).1⟩) o lt le_rfl (η := 5 / 6 * ε) (by positivity) (by linarith) ?_
  filter_upwards [count F B b _ ⟨v, le_rfl⟩] with ℓ' count
  filter_upwards [count, eventually_mem_nhdsWithin] with h' count (p : 0 < h')
  refine (low.and_eventually count).mono fun t ⟨low, count⟩ => ?_
  obtain ⟨B', -, b, o', d, low⟩ := off F low (o t)
  specialize count B' b o'
  grw [all, low, mul_div_cancel_right₀ _ (exp_ne_zero t.1), excess_le_dist₂, dist_comm, d] at count
  grw [F.jets_le_add_excess (profile_strip p.le) _ o' (o t), excess_le_dist₂, d]
  exact le_of_mul_le_mul_left (by linear_combination count + 5 / 12 * F.width * ε ^ 2 * e₁) (mul_pos e v)

end RankTwoForms.Square
