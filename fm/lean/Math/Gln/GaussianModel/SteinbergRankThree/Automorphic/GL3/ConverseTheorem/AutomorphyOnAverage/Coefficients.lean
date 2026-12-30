import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.AutomorphyOnAverage.IntervalGrid
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Expansion
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Main

noncomputable section
namespace AutomorphicGLn.Converse.Average
open AutomorphicGLn.Statement Filter Set Real Topology Asymptotics ComplexConjugate
open MvPolynomial (eval)

theorem stays_small (K : ℕ) [NeZero K] : ∃ η ∈ Ioc (0 : ℝ) 1, ∀ (G : ℝ → ℂ), ∀ x₀ > (0 : ℝ),
    (∀ x ≥ x₀, ‖Fr G .univ fun _ : Fin K => x‖ ≤ η / 2) → (∀ x ∈ Icc x₀ (K * x₀), ‖G x‖ ≤ η) → ∀ x ≥ x₀, ‖G x‖ ≤ η := by
  let s : Finset (Fin K) := .univ
  have K0 : (0 : ℝ) < K := mod_cast NeZero.pos K
  have mem := singleton_mem_partitions (s := s) Finset.univ_nonempty
  obtain ⟨S, hS⟩ : ∃ S, ∑ P ∈ (partitions s).erase [s], ‖(frCoef s P : ℂ)‖ = S := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [← hS]; positivity
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt one_half_pos (S + 1)
  have η1 : η ≤ 1 := by nlinarith
  refine ⟨η, ⟨η0, η1⟩, fun G x₀ pos fr start ξ hξ => ?_⟩
  obtain ⟨n, hn⟩ := Archimedean.arch ξ pos
  induction n generalizing ξ with
  | zero => rw [zero_smul] at hn; linarith
  | succ n ih =>
    obtain le | le := le_total ξ (K * x₀)
    · exact start ξ ⟨hξ, le⟩
    obtain ⟨x, rfl⟩ : ∃ x, ξ = K * x := ⟨ξ / K, by field_simp⟩
    replace le := le_of_mul_le_mul_left le K0
    have rest : ‖∑ P ∈ (partitions s).erase [s], frCoef s P * (P.map fun c => G (∑ _ ∈ c, x)).prod‖ ≤ S * η ^ 2 := by
      rw [← hS, Finset.sum_mul]
      refine norm_sum_le_of_le _ fun P hP => norm_mul_le_of_le le_rfl ?_
      have part := isPartition (Finset.mem_of_mem_erase hP)
      obtain ⟨two, lt⟩ := part.two_le Finset.univ_nonempty (Finset.ne_of_mem_erase hP)
      grw [← pow_le_pow_of_le_one η0.le η1 two, List.norm_prod, List.map_map]
      refine (List.prod_map_le_prod_map₀ _ (fun _ => η) (fun _ _ => norm_nonneg _) fun c hc => ?_).trans (by simp)
      have a : (1 : ℝ) ≤ c.card := mod_cast (part.nonempty c hc).card_pos
      have b : (c.card + 1 : ℝ) ≤ K := mod_cast (lt c hc).trans_eq (Finset.card_fin K)
      refine ih _ ?_ ?_ <;> simp at hn ⊢ <;> nlinarith
    have all := fr x le
    rw [Fr_eq_sum, ← Finset.add_sum_erase _ _ mem] at all
    have := (norm_le_add_norm_add _ _).trans (add_le_add all rest)
    have one : 1 ≤ ‖(frCoef s [s] : ℂ)‖ := by rw [Complex.norm_intCast]; exact mod_cast Int.one_le_abs (frCoef_ne_zero mem)
    grw [norm_mul, ← one] at this
    simp [s] at this
    nlinarith [mul_lt_mul_of_pos_right hη η0]

variable {k : Type} [Field k] [NumberField k] (F : Forms k) (K : ℕ) (ex : Finset ℕ) (M : Power k → ℂ)
  (U : ℝ → F.Form → ℝ → Power k → ℂ) (B θ ε : ℝ)

def share (τ : F.Form) (ξ : ℝ) : ℂ := eval (shift M (1 / 2)) (lin (bin k K ex (left K ξ)) (U (left K ξ) τ ξ))

def boosted (τ : F.Form) (ξ : ℝ) : ℂ := exp (7 * ε * ξ) * share F K ex M U τ ξ

structure Setup : Prop where
  θ_mem : θ ∈ Ioc 0 1
  ε_pos : 0 < ε
  le : θ * B ≤ ε
  continuous (x τ n) : Continuous (U x τ · n)
  dual : ∀ᶠ x in atTop, (F.small K (exp (θ * x))).Finite ∧ (F.small K (exp (θ * x))).ncard ≤ exp (θ * x) ^ B ∧
    IsDual F K ex B (exp (θ * x)) x (U x)
  linear : ∀ᶠ x in atTop, ∀ u, IsOrthogonal F K ex (exp (θ / (2 * K) * x)) x u →
    ‖eval (shift M (1 / 2)) (lin (bin k K ex x) u)‖ ≤ exp (-9 * ε * x) * len (bin k K ex x) u
  frobenius : ∀ᶠ x in atTop, ∀ τ ∈ F.small K (exp (θ * left K x)), ∀ y : Fin K → ℝ, (∀ i, y i ∈ Icc x (2 * x)) →
    ‖Fr (boosted F K ex M U ε τ) .univ y‖ ≤ exp (-ε * x)

theorem eventually_exp_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) : ∀ᶠ x in atTop, exp (-ε * x) ≤ η :=
  (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hε))).eventually_le_const hη

namespace Setup
variable {F K ex M U B θ ε} (h : Setup F K ex M U B θ ε) {T : ℝ}
include h

theorem pow_le {x : ℝ} (hx : 0 ≤ x) : exp (θ * x) ^ B ≤ exp (ε * x) := by grw [← exp_mul, mul_right_comm, h.le]

variable [NeZero K]

theorem invisible : ∃ Y, ∀ τ ∉ F.small K Y, ∀ ξ, τ ∈ F.small K (exp (θ * left K ξ)) → ‖boosted F K ex M U ε τ ξ‖ ≤ 1 := by
  classical
  obtain ⟨η, ⟨η0, η1⟩, hη⟩ := stays_small K
  have ε0 := h.ε_pos
  have θ0 := h.θ_mem.1
  have K0 : (0 : ℝ) < K := mod_cast NeZero.pos K
  obtain ⟨X, hX⟩ := eventually_atTop.1 <| (eventually_ge_atTop 14).and <| h.dual.and <| h.linear.and <| h.frobenius.and <|
    (eventually_exp_le ε0 (half_pos η0)).and (eventually_exp_le (half_pos ε0) η0)
  refine ⟨exp (θ * X), fun τ out ξ hτ => ?_⟩
  have mono {x x'} (le : x ≤ x') : τ ∈ F.small K (exp (θ * x)) → τ ∈ F.small K (exp (θ * x')) :=
    fun h => F.small_mono le_rfl (by gcongr) h
  have big {x} (h : τ ∈ F.small K (exp (θ * x))) : X ≤ x := le_of_not_ge fun le => out (mono le h)
  obtain ⟨i, hi, least⟩ := Int.exists_least_of_bdd (P := fun i => τ ∈ F.small K (exp (θ * (i / (4 * K)))))
    ⟨⌈X * (4 * K)⌉, fun i hi => Int.ceil_le.2 ((le_div_iff₀ (four_mul_pos K)).1 (big hi))⟩ ⟨_, hτ⟩
  have before : τ ∉ F.small K (exp (θ * (i / (4 * K) - 1))) := fun h => by
    have := least (i - 1) (mono (by push_cast; rw [sub_div]; linarith [bin_width_le K]) h); omega
  have le : i / (4 * K) ≤ ξ := le_trans (by unfold left; gcongr; exact least _ hτ) (left_le K ξ)
  have grid {x} (le : (i / (4 * K) : ℝ) ≤ x) : i / (4 * K) ≤ left K x := left_div K i ▸ left_mono K le
  generalize (i / (4 * K) : ℝ) = x₀ at *
  have x14 := (hX _ (big hi)).1
  refine (hη _ x₀ (by positivity) (fun x hx => ?_) (fun x hx => ?_) ξ le).trans η1
  · obtain ⟨_, -, -, fr, small, -⟩ := hX x ((big hi).trans hx)
    exact (fr τ (mono (grid hx) hi) _ fun _ => ⟨le_rfl, by linarith⟩).trans small
  · have mem := mono (grid hx.1) hi
    obtain ⟨l14, ⟨-, -, dual⟩, li, -, -, small⟩ := hX _ (big mem)
    have nm : len _ _ ≤ _ := dual.norm τ mem x (mem_left K x)
    have : θ / (2 * K) * left K x ≤ θ * (x₀ - 1) := by
      grw [left_le, hx.2]; field_simp; linarith
    have sub := F.small_mono (le_refl K) (exp_le_exp.2 this)
    have sub' : exp (θ / (2 * K) * left K x) ≤ exp (θ * left K x) := by grw [this]; gcongr; linarith [grid hx.1]
    have := li (U (left K x) τ x) fun τ' hτ' φ hφ =>
      (dual.moments τ mem x (mem_left K x) τ' (F.small_mono le_rfl sub' hτ') φ (hφ.trans sub')).trans
        (ite_eq_right_iff.2 fun e => (before (e ▸ sub hτ')).elim)
    grw [boosted, norm_mul, Complex.norm_of_nonneg (exp_pos _).le, share, this, nm, h.pow_le (by positivity), ← small,
      ← exp_add, ← exp_add, exp_le_exp]
    nlinarith [le_left K x]

theorem whole [IsImaginaryQuadratic k] (hM : ∀ n, ‖M n‖ ≤ T) {τ Y} (hτ : τ ∈ F.small K Y) : ∃ l : Multiset ℂ,
    ∀ᶠ ξ : ℝ in atTop, ‖share F K ex M U τ ξ - (l.map fun s => Complex.exp (-s * ξ)).sum‖ ≤ exp (-5 * ε * ξ) := by
  have ε0 := h.ε_pos
  have mem := (tendsto_left K).eventually ((tendsto_exp_mul h.θ_mem.1).eventually (eventually_small hτ))
  obtain ⟨C, hC⟩ := len_bounded K ex hM
  have meas : Measurable (share F K ex M U τ) := by
    refine Measurable.comp (f := fun ξ : ℝ => (ξ, ⌊ξ * (4 * K)⌋)) (g := fun z : ℝ × ℤ =>
      eval (shift M (1 / 2)) (lin (bin k K ex (z.2 / (4 * K))) (U (z.2 / (4 * K)) τ z.1)))
      (measurable_from_prod_countable_left fun i => ?_) (by fun_prop)
    simp only [eval_lin]
    exact Finset.measurable_sum _ fun n _ => (h.continuous _ τ n).measurable.mul_const _
  obtain ⟨l, hl⟩ := frobenius_stable (g := boosted F K ex M U ε τ) (K := K) (C := 8 * ε) (B := 1) (NeZero.pos K)
    (.mul (by fun_prop) meas) (.of_bound C <| by
      filter_upwards [mem, (tendsto_left K).eventually (h.dual.and (eventually_ge_atTop 0))] with ξ mem ⟨dual, pos⟩
      grw [boosted, norm_mul, share, norm_eval_lin_le, mul_le_mul (show len _ _ ≤ exp (ε * ξ) from
        (dual.2.2.norm τ mem ξ (mem_left K ξ)).trans (by grw [h.pow_le pos, left_le])) (hC _) (len_nonneg _ _) (exp_pos _).le]
      rw [Complex.norm_real, norm_eq_abs, norm_eq_abs, abs_exp, abs_exp, ← mul_assoc, ← exp_add]
      apply le_of_eq; ring_nf)
    (by filter_upwards [mem, h.frobenius, eventually_exp_le ε0 one_pos] with x mem fr le y hy using (fr τ mem y hy).trans le) ε0
  obtain ⟨c, hc⟩ := hl.bound
  refine ⟨l.map (· + (7 * ε : ℂ)), ?_⟩
  filter_upwards [hc, (tendsto_exp_mul ε0).eventually_ge_atTop c] with ξ hξ le
  refine le_of_mul_le_mul_left ?_ (exp_pos (7 * ε * ξ))
  grw [le, norm_eq_abs, abs_exp] at hξ
  convert hξ using 1
  · rw [← Complex.norm_of_nonneg (exp_pos _).le, ← norm_mul, mul_sub, ← Multiset.sum_map_mul_left, Multiset.map_map, boosted]
    congr 4; ext s; simp [← Complex.exp_add]; ring_nf
  · simp only [← exp_add]; ring_nf

theorem made_of_forms : ∀ᶠ x in atTop, left K x = x → ∀ (S : Finset F.Form) (A : ℝ), 0 ≤ A →
    (∀ τ, τ ∈ S ↔ τ ∈ F.small K (exp (θ * x))) → (∀ τ ∈ F.small K (exp (θ * x)), len (bin k K ex x) (shift (F.seq τ) (1 / 2)) ≤ A) →
    len (bin k K ex x) (shift M (1 / 2) - ∑ τ ∈ S, fun n => share F K ex M U τ (deg n) * shift (F.seq τ) (1 / 2) n) ≤
      exp (-9 * ε * x) * (1 + S.card * A * exp (θ * x) ^ B) := by
  filter_upwards [h.dual, h.linear, eventually_ge_atTop 0] with x ⟨_, _, dual⟩ li x0 grid S A A0 hS hA
  set v := shift M (1 / 2) - ∑ τ ∈ S, fun n => share F K ex M U τ (deg n) * shift (F.seq τ) (1 / 2) n
  have e (u) : eval (shift M (1 / 2)) (lin (bin k K ex x) (perp F S (bin k K ex x) (U x) u)) = ∑ n ∈ bin k K ex x, u n * v n := by
    rw [eval_perp, eval_lin, Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [v, Pi.sub_apply, Finset.sum_apply, share, left_eq grid (mem_bin.1 hn).1, mul_sub, Finset.mul_sum]
    congr 2; ext; ring
  have le : θ / (2 * K) ≤ θ := div_le_self h.θ_mem.1.le (mod_cast NeZero.one_le (n := 2 * K))
  have := li _ ((dual.isOrthogonal_perp hS fun n => conj (v n)).mono (by grw [le]))
  grw [dual.len_perp_le (exp_pos _).le hS hA, e, show len _ (fun n => conj (v n)) = len (bin k K ex x) v by simp [len]] at this
  simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ← len_sq] at this
  rw [Complex.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc] at this
  obtain z | pos := (len_nonneg (bin k K ex x) v).eq_or_lt
  · rw [← z]; positivity
  · exact le_of_mul_le_mul_right this pos

theorem decays [IsImaginaryQuadratic k] (hM : ∀ n, ‖M n‖ ≤ T) (sq : HasMeanSquares F) :
    ∃ (Y : ℝ) (Z : Multiset (F.Form × ℂ)), (∀ z ∈ Z, z.1 ∈ F.small K Y) ∧
      Decays K ex ε (M - (Z.map fun z => shift (F.seq z.1) z.2).sum) := by
  have ε0 := h.ε_pos
  have lim := tendsto_exp_mul h.θ_mem.1
  obtain ⟨Y, hY⟩ := h.invisible
  obtain ⟨A, A1, hA⟩ := sq.len_le K
  have fin : (F.small K Y).Finite :=
    have ⟨_, dual, le⟩ := (h.dual.and (lim.eventually_ge_atTop Y)).exists
    dual.1.subset (F.small_mono le_rfl le)
  have (τ : F.Form) : ∃ l : Multiset ℂ, (τ ∉ F.small K Y → l = 0) ∧ (τ ∈ F.small K Y →
      ∀ᶠ ξ : ℝ in atTop, ‖share F K ex M U τ ξ - (l.map fun s => Complex.exp (-s * ξ)).sum‖ ≤ exp (-5 * ε * ξ)) := by
    by_cases hτ : τ ∈ F.small K Y
    exacts [(h.whole hM hτ).imp fun _ h => ⟨absurd hτ, fun _ => h⟩, ⟨0, fun _ => rfl, (absurd · hτ)⟩]
  choose l zero near using this
  refine ⟨Y, ∑ τ ∈ fin.toFinset, (l τ).map (τ, ·), fun z hz => ?_, ?_⟩
  · obtain ⟨τ, hτ, hz⟩ := Multiset.mem_sum.1 hz
    obtain ⟨s, -, rfl⟩ := Multiset.mem_map.1 hz
    exact fin.mem_toFinset.1 hτ
  filter_upwards [h.dual, h.made_of_forms, lim.eventually hA, lim.eventually_ge_atTop Y, eventually_ge_atTop 0,
    eventually_forall_ge_atTop.2 ((eventually_all_finite fin).2 near), (tendsto_exp_mul ε0).eventually_ge_atTop (3 * A)]
    with x ⟨fin', card, _⟩ made hA le x0 near big grid
  replace hA := hA ex x (by grw [log_exp, h.θ_mem.2, one_mul])
  replace made := made grid fin'.toFinset A (by positivity) (by simp) hA
  have each (τ) (hτ : τ ∈ fin'.toFinset) : len (bin k K ex x) (fun n =>
      (share F K ex M U τ (deg n) - ((l τ).map fun s => Complex.exp (-s * deg n)).sum) * shift (F.seq τ) (1 / 2) n) ≤
        exp (-5 * ε * x) * A := by
    rw [fin'.mem_toFinset] at hτ
    grw [← hA τ hτ, ← Complex.norm_of_nonneg (exp_pos (-5 * ε * x)).le, ← len_smul]
    simp only [len, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
    gcongr with n hn
    have hn := (mem_bin.1 hn).1
    by_cases s : τ ∈ F.small K Y
    · grw [near _ hn.1 τ s, exp_le_exp]; nlinarith [hn.1]
    · have := hY τ s (deg n) (by rwa [left_eq grid hn])
      rw [boosted, norm_mul, Complex.norm_of_nonneg (exp_pos _).le, ← le_inv_mul_iff₀ (exp_pos _), mul_one, ← exp_neg] at this
      grw [zero τ s, Multiset.map_zero, Multiset.sum_zero, sub_zero, this, exp_le_exp]; nlinarith [hn.1]
  refine le_trans (le_of_eq ?_) <| ((len_add_le _ _ _).trans
    (add_le_add made ((len_sum_le _ _ _).trans (Finset.sum_le_card_nsmul _ _ _ each)))).trans ?_
  · congr 1; ext n
    rw [Finset.sum_subset (s₂ := fin'.toFinset) (by simpa using F.small_mono le_rfl le)
      fun τ _ hτ => by rw [zero τ (by simpa using hτ), Multiset.map_zero], ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.sum_sum]
    simp [sub_mul, shift, Pi.multiset_sum_apply, Function.comp_def, Multiset.sum_map_mul_left, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [ncard_eq_toFinset_card _ fin'] at card
    grw [nsmul_eq_mul, card.trans (h.pow_le x0), h.pow_le x0]
    have e (n : ℕ) : exp (-n * ε * x) = (exp (ε * x) ^ n)⁻¹ := by rw [← exp_nat_mul, ← exp_neg]; ring_nf
    have e9 := e 9
    have e5 := e 5
    push_cast at e9 e5
    rw [e9, e5, neg_mul, exp_neg]
    generalize exp (ε * x) = t at big ⊢
    have t3 : 3 ≤ t := by linarith
    have p {n : ℕ} (h : 2 ≤ n) : t⁻¹ ^ n ≤ t⁻¹ * 3⁻¹ :=
      (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) h).trans (by rw [pow_two]; gcongr)
    grw [show A ≤ t by linarith]
    calc _ = t⁻¹ ^ 9 + t⁻¹ ^ 6 + t⁻¹ ^ 3 := by field_simp
      _ ≤ _ := by linarith [@p 9 (by simp), @p 6 (by simp), @p 3 (by simp)]

end Setup
end AutomorphicGLn.Converse.Average
