import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Depth
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.LinearAlgebra
namespace FormsAsCovers.Blur.Equation
open Curves Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)

variable {E ι : Type} [VField E] [Fintype ι] {η δ s r : ℝ}

def Binds (η : ℝ) (M : ι → E) (r : ℝ) : Prop := ∀ c : ι → E, (∀ i, 0 ≤ v (c i)) → size η (∑ i, c i * M i) ≤ r

theorem rank_tensor_sub {R : Type} [OpField R] {q p q' p' : R} {u u' : ℝ} (o : (q, p) ⫫ (q', p')) (le : δ ≤ 1) (a : ‖q - q * p‖ ≤ δ * u) (b : ‖q' - q' * p'‖ ≤ δ * u')
    (c : ‖p‖ ≤ u) (d : ‖p'‖ ≤ u') : ‖q * q' - q * p * (q' * p')‖ ≤ 3 * δ * (u * u') := by
  obtain ⟨⟨_, _⟩, _, _⟩ := by simpa only [prod_apart, apart_prod] using o
  have pu := (norm_nonneg _).trans c; have pu' := (norm_nonneg _).trans d; have pa := (norm_nonneg _).trans a; have pb := (norm_nonneg _).trans b
  have two : ‖q'‖ ≤ 2 * u' := by nlinarith [norm_le_norm_add_norm_sub' q' (q' * p'), rank_mul_le_right q' p']
  grw [show q * q' - q * p * (q' * p') = (q - q * p) * q' + q * p * (q' - q' * p') by noncomm_ring, norm_add_le, Apart.rank_mul (x := q - q * p) (by apart),
    Apart.rank_mul (x := q * p) (by apart), a, b, two, rank_mul_le_right q, c]
  linarith

variable [P : Fact (0 < η)]

theorem size_le_rks (a : E) : size η a ≤ rks η a := by
  rw [size_eq, div_le_iff₀' P.out]
  simpa [P.out.le] using setIntegral_mono_on (integrableOn_rks (η := η) a) (integrableOn_const (C := rks η a) (by simp)) measurableSet_Ioc fun _ m => rks_mono a m.2

theorem le_size (a : E) (p : 0 ≤ δ) (l : δ ≤ 1) : (1 - δ) * rks (δ * η) a ≤ size η a := by
  have pη := P.out
  have sub : Ioc (δ * η) η ⊆ Ioc 0 η := Ioc_subset_Ioc_left (by positivity)
  have k := (setIntegral_mono_on (integrableOn_const (C := rks (δ * η) a) (by simp)) ((integrableOn_rks a).mono_set sub) measurableSet_Ioc fun _ m => rks_mono a m.1.le).trans
    (setIntegral_mono_set (integrableOn_rks a) (.of_forall fun _ => rks_nonneg ..) (.of_forall sub))
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by nlinarith), smul_eq_mul] at k
  rw [size_eq, le_div_iff₀ pη]; linear_combination k

theorem size_le_rank (a : E) : size η a ≤ ‖a‖ := (size_le_rks a).trans (rks_le_rank ..)
theorem size_le_near (a b : E) : size η a ≤ size η b + ‖a - b‖ := by grw [← size_le_rank (η := η), ← size_add_le]; simp

theorem exists_kernel {κ : Type} {M : κ → E} {k : ℕ} (int : ∀ i, 0 ≤ v (M i)) (h : ∀ j ≤ k, ∀ f : Fin j → κ, Binds η (M ∘ f) r) (p : 0 < r) (l : r < k * s) :
    ∃ Λ, 0 ≤ v Λ ∧ 1 - 2 * r ≤ size η Λ ∧ ∀ i, size η (M i * Λ) ≤ s := by
  by_contra! no
  have all (j) (le : j ≤ k) : ∃ (f : Fin j → κ) (c : Fin j → E), (∀ i, 0 ≤ v (c i)) ∧ j * s ≤ size η (∑ i, c i * M (f i)) := by
    induction j with
    | zero => exact ⟨![], ![], by simp, by simp⟩
    | succ j ih =>
      obtain ⟨f, c, ic, big⟩ := ih (by omega)
      have small : size η (∑ i, c i * M (f i)) ≤ r := h j (by omega) f c ic
      have im : 0 ≤ v (∑ i, c i * M (f i)) := le_v_sum fun i _ => v_mul_nonneg (ic i) (int _)
      generalize e : ∑ i, c i * M (f i) = m at big small im
      obtain ⟨Λ, y, a, b, iΛ, -, ia, -, z, large⟩ := exists_ore (b := 0) η im (by simp) p
      simp only [zero_mul, sub_zero, add_zero, size_zero] at z large
      obtain ⟨i, new⟩ := no Λ iΛ (by linarith [size_mul_le_left (η := η) ia m])
      obtain ⟨γ, -, -, x, y, ix, iy, ex, ey⟩ := exists_column_apart (a := m) (b := M i) (z := (1 : E)) one_apart.symm one_apart.symm
      have iγ : 0 ≤ v (γ : E) := v_const_nonneg γ.2
      refine ⟨Fin.cons i f, Fin.cons γ c, Fin.cases iγ ic, ?_⟩
      have key := size_frobenius (η := η) ix (int_add im (v_mul_nonneg iγ (int i))) ⟨Λ, iΛ, rfl⟩
      grw [← size_mul_le_right iy ((m + γ * M i) * Λ), ← mul_assoc, ← mul_assoc, ← ex, ← ey] at key
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, e, add_comm _ m, Nat.cast_succ]; linarith
  obtain ⟨f, c, ic, big⟩ := all k le_rfl
  exact l.not_ge (big.trans (h k le_rfl f c ic))

variable {n : ℕ} [NeZero n] {α α' : Profile (FarGroup n)} {W : ℝ} {J : Jets E α W} {J' : Jets E α' W} {a b : V n} {q q' p Λ : E}

structure Reads (δ : ℝ) (J : Jets E α W) (a : V n) (q : E) : Prop where
  top : J.N = ⊤
  int : 0 ≤ v q
  kills (e : E) : ran e ≤ J.K a → ‖q * e‖ ≤ δ * J.unit

omit P in
theorem Reads.near (h : Reads δ J a q) (k : ProjAlong (J.K a) p) : ‖q - q * p‖ ≤ δ * J.unit ∧ ‖p‖ = J.unit :=
  ⟨by simpa [mul_sub] using h.kills _ k.ker.le, by simp [k.rank, J.rk_K, h.top]⟩

theorem Reads.share₂_le (h : Reads δ J a q) (h' : Reads δ J' b q') (o : (q, J.K a) ⫫ (q', J'.K b)) (le : δ ≤ 1) (i : 0 ≤ v Λ) :
    J.share₂ J' η Λ a b ≤ size η (q * q' * Λ) / (J.unit * J'.unit) + (1 - size η q / J.unit) + (1 - size η q' / J'.unit) + 5 * δ := by
  obtain ⟨⟨_, _⟩, _, _⟩ := by simpa only [prod_apart, apart_prod] using o
  have along {X : (lin E).Sub Unit} {γ : Type} [MulAction 𝔖 γ] {z : γ} (o : X ⫫ z) : ∃ p, ProjAlong X p ∧ p ⫫ z :=
    have ⟨e, ⟨i, j, r⟩, o⟩ := exists_int_idem_apart o; ⟨_, r ▸ projAlong_one_sub i j, o.of fun g f => by simp [smul_sub, f]⟩
  obtain ⟨p, hp, op⟩ := along (show J.K a ⫫ (q', J'.K b) by apart)
  obtain ⟨pq, _⟩ := apart_prod.1 op
  obtain ⟨p', hp', op'⟩ := along (show J'.K b ⫫ (q, p) by apart)
  obtain ⟨_, pp⟩ := apart_prod.1 op'
  obtain ⟨n₁, r₁⟩ := h.near hp; obtain ⟨n₂, r₂⟩ := h'.near hp'
  have e : Curves.IsProj p := ⟨hp.int, hp.idem⟩; have e' : Curves.IsProj p' := ⟨hp'.int, hp'.idem⟩
  have both := e.mul e' pp.symm
  have one := size_frobenius (η := η) (v_mul_nonneg h.int h'.int) both.int ⟨Λ, i, rfl⟩
  have three := size_le_near (η := η) (q * q' * (p * p' * Λ)) (q * q' * Λ)
  have swap : q * q' * (p * p') = q * p * (q' * p') := pq.symm.commute.mul_mul_mul_comm ..
  grw [← mul_assoc _ _ Λ, ← sub_mul, rank_mul_le_left, norm_sub_rev, swap, rank_tensor_sub (by apart) le n₁ n₂ r₁.le r₂.le] at three
  rw [← mul_assoc _ _ Λ, swap, both.size, pp.symm.rank_mul, r₁, r₂] at one
  obtain ⟨f, ⟨jf, ff, rf⟩, of⟩ := exists_int_idem_apart (X := ran (q' * p')) (z := (q, p)) ((show q' * p' ⫫ (q, p) by apart).of fun g f => by rw [smul_ran, f])
  obtain ⟨fq, fp⟩ := apart_prod.1 of
  have hf : Curves.IsProj f := ⟨jf, ff⟩
  have four := size_frobenius (η := η) (c := p * (q' * p')) h.int (hf.mul e fp).int
    ⟨q' * p', v_mul_nonneg h'.int hp'.int, by rw [fp.commute.eq, mul_assoc, (ran_le_idem ff).1 rf.ge]⟩
  rw [← fq.commute.left_comm, hf.size_mul (by apart), e.size_mul (by apart), hf.size_mul fp, e.size, r₁, ← mul_assoc q] at four
  have small : ‖f‖ ≤ J'.unit := by rw [← rk_ran, rf, rk_ran, ← r₂]; exact rank_mul_le_right ..
  have u := J.unit_pos; have u' := J'.unit_pos
  have five := mul_le_mul_of_nonneg_right small (sub_nonneg.2 ((size_le_rank (η := η) (q * p)).trans ((rank_mul_le_right ..).trans r₁.le)))
  rw [Curves.Jets.share₂, length_eq (hp.mul hp' pp.symm.commute), div_le_iff₀ (by positivity)]
  refine le_of_le_of_eq (b := size η (q * q' * Λ) + J'.unit * (J.unit - size η q) + J.unit * (J'.unit - size η q') + 5 * δ * (J.unit * J'.unit)) ?_ (by field)
  linear_combination one + three + four + five + J'.unit * (size_le_near (η := η) q (q * p) + n₁) + J.unit * (size_le_near (η := η) q' (q' * p') + n₂)

theorem healthy {B ν} {q : V n → E} {k : ℕ} (h : ∀ a, Reads δ J a (q a)) (m : Measurable fun a => size η (q a)) (far : Curves.Far B δ ν) (p : 0 ≤ δ) (low : δ ≤ s) (high : s ≤ 1)
    (wide : k * α.mass ≤ W) (bad : Measure.pi (fun _ : Fin k => ν) {a | Binds η (q ∘ a) (1 - δ)} ≤ .ofReal δ) :
    HasSmallMeanDefect J η (2 * δ + s) B fun a => 1 + s - size η (q a) / J.unit := by
  have := far.prob
  have u := J.unit_pos
  have top := (h 0).top
  have sum : k * J.unit ≤ 1 := by
    have := J.frame.unit_pos
    have e : 1 = J.frame.unit * W := by simpa [top] using J.rk_N
    rw [Curves.Jets.unit]; linear_combination J.frame.unit * wide - e
  choose π hπ using fun a => exists_projAlong (J.K a)
  have le (a) : size η (q a) / J.unit ≤ 1 + δ := (div_le_iff₀ u).2 <| by
    linarith [(h a).near (hπ a), size_le_near (η := η) (q a) (q a * π a), size_le_rank (η := η) (q a * π a), rank_mul_le_right (q a) (π a)]
  obtain ⟨Z, sub, mZ, e⟩ := exists_measurable_superset (Measure.pi fun _ : Fin k => ν) {a | Binds η (q ∘ a) (1 - δ)}
  have ind := (integrable_const (μ := Measure.pi fun _ : Fin k => ν) (1 : ℝ)).indicator mZ
  have rare : ∫ a, Z.indicator (fun _ => 1) a ∂Measure.pi (fun _ : Fin k => ν) ≤ δ := by
    rw [integral_indicator_const _ mZ, smul_eq_mul, mul_one]; exact ENNReal.toReal_le_of_le_ofReal p (e.trans_le bad)
  have good {a} (out : a ∉ Z) : ∃ c : Fin k → E, (∀ i, 0 ≤ v (c i)) ∧ 1 - δ < size η (∑ i, c i * q (a i)) := by simpa [Binds] using mt (@sub a) out
  have law (i : Fin k) := measurePreserving_eval (fun _ : Fin k => ν) i
  refine ⟨by fun_prop, fun a => ⟨by linarith [le a], by linarith [div_nonneg (size_nonneg (η := η) (q a)) u.le]⟩, ν,
    ⟨far.prob, fun m u i => (far.le m u i).trans (by linarith)⟩, ?_, ?_⟩
  · refine Curves.Jets.sound law wide (.of_forall fun a => ?_) ((integrable_const (2 * δ)).add ind) (by grw [integral_add' (integrable_const _) ind, rare]; simpa)
    have one : IsLattice J.N 1 := ⟨int_one, top ▸ le_top⟩
    by_cases z : a ∈ Z
    · exact ⟨_, 0, 1, fun i => ⟨hπ _, by simp⟩, one, by simpa [z, top]⟩
    obtain ⟨c, int, big⟩ := good z
    refine ⟨_, fun i => c i * q (a i), 1, fun i => ⟨hπ _, v_mul_nonneg (int i) (h _).int⟩, one, ?_⟩
    have near := size_le_near (η := η) (∑ i, c i * q (a i)) (∑ i, c i * q (a i) * π (a i))
    grw [← Finset.sum_sub_distrib, norm_sum_le_of_le _ (n := fun _ => δ * J.unit) fun i _ => by grw [mul_assoc, ← mul_sub, rank_mul_le_right, ((h _).near (hπ _)).1]] at near
    simp [z, top] at near ⊢; nlinarith
  have int : Integrable (fun a => size η (q a)) ν := .of_mem_Icc 0 1 m.aemeasurable (.of_forall fun _ => ⟨size_nonneg _, size_le_one _⟩)
  have ints (i) (_ : i ∈ Finset.univ) := (law i).integrable_comp_of_integrable int
  have key := integral_mono (integrable_const (1 - δ)) ((integrable_finsetSum _ ints).add ind) fun a => by
    by_cases z : a ∈ Z
    · simp [z]; linarith [Finset.sum_nonneg (s := .univ) fun i _ => size_nonneg (η := η) (q (a i))]
    obtain ⟨c, int, big⟩ := good z
    simpa [z] using big.le.trans ((Finset.le_sum_of_subadditive _ size_zero.le size_add_le _ _).trans (Finset.sum_le_sum fun i _ => size_mul_le_right (int i) _))
  have same (i) : ∫ a, ((fun a => size η (q a)) ∘ Function.eval i) a ∂Measure.pi (fun _ : Fin k => ν) = ∫ a, size η (q a) ∂ν :=
    integral_comp_eval (μ := fun _ : Fin k => ν) (i := i) m.aestronglyMeasurable
  grw [integral_add' (integrable_finsetSum _ ints) ind, integral_finsetSum _ ints, rare] at key
  simp only [same, integral_const, probReal_univ, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  have pos : 0 ≤ (∫ a, size η (q a) ∂ν) / J.unit := div_nonneg (integral_nonneg fun _ => size_nonneg _) u.le
  rw [integral_sub (integrable_const _) (int.div_const _), integral_div, integral_const, probReal_univ, one_smul]
  linear_combination key + mul_le_mul_of_nonneg_right sum pos - k * mul_div_cancel₀ (∫ a, size η (q a) ∂ν) u.ne'

end FormsAsCovers.Blur.Equation
