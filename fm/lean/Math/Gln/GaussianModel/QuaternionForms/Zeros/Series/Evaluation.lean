import Gln.GaussianModel.QuaternionForms.Zeros.Series.Defs
import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MvPowerSeries SeriesFamily

variable {E ι : Type} [VField E] [VComplete E] [Fintype ι] {z : ι → Scalar E}

namespace Products

theorem eventually_le_v {α : Type} {f : α → E} {n : α → ℕ} (t : ∀ N, {a | n a ≤ N}.Finite) {ε : ℝ} (p : 0 < ε) (c : ℝ)
    (h : ∀ a, ((n a - c) * ε : ℝ) ≤ v (f a)) (s : ℝ) : ∀ᶠ a in cofinite, s ≤ v (f a) :=
  (t ⌈s / ε + c⌉₊).eventually_cofinite_notMem.mono fun a o => le_v_of_le (h a) <|
    (div_le_iff₀ p).1 (le_sub_iff_add_le.2 (Nat.ceil_le.1 (le_of_not_ge o)))

open scoped MvPowerSeries.WithPiTopology in
theorem exists_eval (p : ∀ i, 0 < v (algebraMap _ E (z i))) : ∃ φ, IsEval z φ ∧ (∀ c, φ (C c) = c) ∧ (∀ i, (φ (X i) : E) = algebraMap _ E (z i)) ∧
    ∀ f, ∃ q : ι → MvPowerSeries ι (𝒪 E), f - C (φ f) = ∑ i, (X i - C (φ (X i))) * q i := by
  classical
  obtain ⟨ε, l, pos⟩ := ((eventually_all.2 fun i => ((continuous_coe_real_ereal.tendsto 0).eventually (eventually_le_nhds (p i))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))).and self_mem_nhdsWithin).exists
  replace pos : 0 < ε := pos
  have le (d : ι →₀ ℕ) : (d.degree * ε : ℝ) ≤ v (algebraMap _ E (∏ i, z i ^ d i)) := by
    rw [Finsupp.degree_eq_sum]
    induction (Finset.univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons i s _ h => rw [Finset.prod_cons, map_mul, map_pow]; exact le_v_mul_of_le (le_v_pow (l i) _) h (by rw [Finset.sum_cons, Nat.cast_add, add_mul])
  obtain ⟨w, e⟩ : ∃ w : (ι →₀ ℕ) → 𝒪 E, ∀ d, (w d : E) = algebraMap _ E (∏ i, z i ^ d i) :=
    ⟨fun d => .mk _ (le_v_of_le (r := 0) (le d) (by positivity)), fun _ => rfl⟩
  simp only [← e] at le
  have zero : w 0 = 1 := by ext; simp [e]
  have add a b : w (a + b) = w a * w b := by ext; simp [e, pow_add, Finset.prod_mul_distrib]
  have fix d (g : 𝔖) : g • w d = w d := by ext; simp only [𝒪.coe_smul, e, smul_scalar]
  have mul a b x y : w a * x * (w b * y) = w (a + b) * (x * y) := by rw [(Apart.of_fixed (z := x) (fix b)).symm.comm.mul_mul_mul_comm, add]
  have bound d (a : 𝒪 E) := (le d).trans (v_le_mul_right a.v_nonneg _)
  have ev (f : MvPowerSeries ι (𝒪 E)) := eventually_le_v (f := fun d => (w d * coeff d f).val) Finsupp.finite_of_degree_le pos 0 fun d => by
    simpa only [sub_zero, 𝒪.coe_mul] using bound d _
  have sum f := 𝒪.summable_of_v (ev f)
  have mon d c : ∑' n, w n * coeff n (monomial d c) = w d * c := by simp [coeff_monomial]
  let φ : MvPowerSeries ι (𝒪 E) →ᵣ 𝒪 E := {
    toFun f := ∑' d, w d * coeff d f
    map_one' := by simpa [zero] using mon 0 1
    map_zero' := by simp
    map_add' f g := by simpa [mul_add] using (sum f).tsum_add (sum g)
    map_mul' f g := by
      rw [(sum f).tsum_mul_tsum_eq_tsum_sum_antidiagonal (sum g) (𝒪.summable_of_v (eventually_le_v (n := fun d => (d.1 + d.2).degree)
        (fun N => ((Finsupp.finite_of_degree_le N).prod (Finsupp.finite_of_degree_le N)).subset fun d h => by simp at h ⊢; omega) pos 0
        fun d => by simp only [mul, sub_zero]; exact bound ..))]
      exact tsum_congr fun d => by rw [coeff_mul, Finset.mul_sum]; exact Finset.sum_congr rfl (by simp +contextual [mul])
    map_smul' g f := by simpa [comp_def, fix] using ((sum f).hasSum.map (MulSemiringAction.toRingHom 𝔖 _ g) (isometry_smul _ g).continuous).tsum_eq }
  have x i : φ (X i) = w (.single i 1) := (mon _ 1).trans (mul_one _)
  refine ⟨φ, fun f s => ?_, fun c => (mon 0 c).trans (by simp [zero]), fun i => by simp [x, e, Finsupp.single_apply], fun f => ?_⟩
  · filter_upwards [eventually_ge_atTop (eventually_cofinite.1 (ev f s)).toFinset] with S m
    have := 𝒪.le_v_tsum (f := fun d : ↑(S : Set (ι →₀ ℕ))ᶜ => w d * coeff d f) (t := s) fun d => by_contra fun o => d.2 (m (by simpa using o))
    rw [eq_sub_of_add_eq' (sum f).sum_add_tsum_compl, 𝒪.coe_sub, ← 𝒪.incl_apply (c := ∑ _ ∈ S, _), map_sum] at this
    simp only [← e]; exact this
  have div (d : ι →₀ ℕ) : ∃ q : ι → MvPowerSeries ι (𝒪 E), monomial d 1 - C (w d) = ∑ i, (X i - C (φ (X i))) * q i ∧
      ∀ i (n : ι →₀ ℕ), ((d.degree - (n.degree + 1)) * ε : ℝ) ≤ v (coeff n (q i)).val := by
    obtain ⟨m, rfl⟩ := Multiset.toFinsupp.surjective d
    induction m using Multiset.induction with
    | empty => exact ⟨0, by simp [zero], by simp⟩
    | cons j m h =>
      rw [← Multiset.singleton_add, map_add, Multiset.toFinsupp_singleton]
      generalize Multiset.toFinsupp m = d at *
      obtain ⟨q, h, k⟩ := h
      refine ⟨fun i => q i * X j + if i = j then C (w d) else 0, ?_, fun i n => ?_⟩
      · simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, ← h, add]
        simp [x, sub_mul, ← (commute_X (C (w d)) j).eq, show monomial d 1 * X j = monomial (.single j 1 + d) (1 : 𝒪 E) by
          rw [X_def, monomial_mul_monomial, add_comm, mul_one]]
      · dsimp only
        rw [map_add (coeff n), X_def, coeff_mul_monomial]
        refine le_v_add ?_ ?_
        · split_ifs with o
          · obtain ⟨n, rfl⟩ := exists_add_of_le o
            rw [add_tsub_cancel_left, mul_one]
            exact le_v_of_le (k i n) (by simp; linarith)
          · exact le_top.trans v_zero.ge
        · rw [apply_ite (coeff n), coeff_C]
          split_ifs with _ o
          exacts [le_v_of_le (le d) (by simp [o]), le_top.trans v_zero.ge, le_top.trans v_zero.ge]
  choose q h k using div
  have s i : Summable fun d => q d i * C (coeff d f) := WithPiTopology.summable_iff_summable_coeff.2 fun n =>
    𝒪.summable_of_v (eventually_le_v Finsupp.finite_of_degree_le pos _ fun d => by
      rw [coeff_mul_C]; exact (k d i n).trans (v_le_mul_right (𝒪.v_nonneg _) _))
  refine ⟨_, ((WithPiTopology.hasSum_of_monomials_self f).sub ((sum f).hasSum.map C WithPiTopology.continuous_C)).unique
    ((hasSum_sum fun i _ => (s i).hasSum.mul_left (X i - C (φ (X i)))).congr_fun fun d => ?_)⟩
  simp only [← mul_assoc, ← Finset.sum_mul, ← h]
  rw [sub_mul, ← map_mul, ← monomial_zero_eq_C_apply (coeff d f), monomial_mul_monomial]; simp

theorem evalAt_eq {φ} (h : IsEval z φ) : evalAt z = φ := by
  have ex : ∃ φ, IsEval z φ := ⟨φ, h⟩
  rw [evalAt, dite_eq_left ex]
  refine NHom.ext fun f => 𝒪.ext (sub_eq_zero.1 (eq_zero_of_forall_le_v fun s => ?_))
  obtain ⟨S, p, q⟩ := ((ex.choose_spec f s).and (h f s)).exists
  simpa using le_v_sub p q

theorem sub_evalAt (p : ∀ i, 0 < v (algebraMap _ E (z i))) (f) :
    ∃ q : ι → MvPowerSeries ι (𝒪 E), f - C (evalAt z f) = ∑ i, (X i - C (evalAt z (X i))) * q i :=
  let ⟨_, h, k⟩ := exists_eval p; evalAt_eq h ▸ k.2.2 f

end Products

namespace SeriesFamily
open Products

theorem isEval_evalAt (p : ∀ i, 0 < v (algebraMap _ E (z i))) : IsEval z (evalAt z) := let ⟨_, h, _⟩ := exists_eval p; evalAt_eq h ▸ h

theorem evalAt_C (p : ∀ i, 0 < v (algebraMap _ E (z i))) (c : 𝒪 E) : evalAt z (.C c) = c :=
  let ⟨_, h, k⟩ := exists_eval p; evalAt_eq h ▸ k.1 c

theorem evalAt_X (p : ∀ i, 0 < v (algebraMap _ E (z i))) (i) : (evalAt z (.X i) : E) = algebraMap _ E (z i) :=
  let ⟨_, h, k⟩ := exists_eval p; evalAt_eq h ▸ k.2.1 i

end SeriesFamily
end QuaternionForms
