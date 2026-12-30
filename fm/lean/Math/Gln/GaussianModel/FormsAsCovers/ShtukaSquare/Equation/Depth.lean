import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Equation.Labels
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.HeightForm
namespace FormsAsCovers.Blur.Equation
open Curves Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open Hodge (height)
open scoped Pointwise

variable {E : Type} [VField E] {η δ δ' : ℝ} {n : ℕ} {B B' U Q : Set (V n)} {D : V n → ℝ} {ν : Measure (V n)}

theorem exists_shift (far : Curves.Far B δ ν) (b : IsCompact B) (m : Measurable D) (p : ∀ a, D a ∈ Icc 0 2) (mean : ∫ a, D a ∂ν ≤ δ) :
    ∃ z, ∀ x Q, (∀ u ∈ Q, x + u ∈ B) → ∫ u in Q, D (z + x + u) ≤ volume.real B * (3 * δ) := by
  have := far.prob
  have := isFiniteMeasure_restrict.2 (b.measure_ne_top (μ := volume))
  have int : Integrable (Function.uncurry fun a u => D (a + u)) (ν.prod (volume.restrict B)) :=
    .of_mem_Icc 0 2 (m.comp measurable_add).aemeasurable (.of_forall fun _ => p _)
  obtain ⟨z, l⟩ := exists_le_integral int.integral_prod_left
  have k := setIntegral_mono_on int.integral_prod_right (integrable_const (3 * δ)) b.measurableSet fun u k => by
    have l := far_integral (f := (2 - D ·)) (r := 2) far (m.const_sub 2) (fun a => by simpa [and_comm] using p a) k
    rw [integral_sub (integrable_const _) (.of_mem_Icc 0 2 m.aemeasurable (.of_forall p)),
      integral_sub (integrable_const _) (.of_mem_Icc 0 2 (by fun_prop) (.of_forall fun _ => p _))] at l
    change ∫ a, D (a + u) ∂ν ≤ _; linarith
  refine ⟨z, fun x Q sub => le_trans ?_ (l.trans ((integral_integral_swap int).trans_le (k.trans (by simp))))⟩
  refine le_trans ?_ ((measurePreserving_add_left volume x).setIntegral_preimage_emb (measurableEmbedding_addLeft x) (fun u => D (z + u)) B).le
  have := isFiniteMeasure_restrict.2 ((measure_preimage_add volume x B).trans_ne b.measure_ne_top)
  simp only [add_assoc]
  exact setIntegral_mono_set (Integrable.of_mem_Icc 0 2 (by fun_prop) (.of_forall fun _ => p _)) (.of_forall fun _ => (p _).1) (.of_forall sub)

variable [NeZero n] {α : Profile (FarGroup n)} {W : ℝ}

structure HasSmallMeanDefect (J : Jets E α W) (η δ : ℝ) (B : Set (V n)) (D : V n → ℝ) : Prop where
  measurable : Measurable D
  mem (a : V n) : D a ∈ Icc 0 2
  sound : ∃ ν, Curves.Far B δ ν ∧ J.Sound η δ ν ∧ ∫ a, D a ∂ν ≤ δ

theorem HasSmallMeanDefect.full [Fact (0 < η)] {J : Jets E α W} {M} (h : HasSmallMeanDefect J η δ B D) (e : Even J η δ' M B Q) (q : 0 < δ') (l : δ ≤ δ') : Full η (6 * δ') (M / δ') B Q J :=
  have ⟨_, far, sound, _⟩ := h.sound
  e.full (fun Z Λ o k => le_trans (by nlinarith [rk_nonneg Z]) (sound Z Λ o k)) ⟨far.prob, fun m u i => (far.le m u i).trans (by linarith)⟩ q

set_option maxHeartbeats 400000 in
theorem depth_lt [HasField n] (α₀ : Profile (FarGroup n)) (cU : IsCompact U) (cQ : IsCompact Q) (nQ : Q ∈ 𝓝 0) {a : ℕ} (ha : a ≠ 0) : ∃ C > 0, ∀ W ≥ 1, ∃ B₀, IsCompact B₀ ∧
    ∀ g h : V n →+ V n, g ≠ .id _ → (∀ x ∈ B₀, g x - x ∈ Q ∧ h (g x) - x ∈ Q) → ∃ (A : Finset (V n)) (B : _), IsCompact B ∧ ∃ δ > 0, ∀ᶠ C' in atTop,
    ∀ α α', IsThin α₀ U α → IsThin α₀ U α' → ∀ (E : Type) [VField E] (J : Jets E α W) (J' : Jets E α' W) c c', IsChainOf J.line c → IsChainOf J'.line c' →
    Hodge.IsGeneric c → Hodge.IsGeneric c' → ∀ η > 0, ∀ D D', HasSmallMeanDefect J η δ B D → HasSmallMeanDefect J' η δ B D' → ∀ r > 0, C * W * r ^ 2 ≤ 1 →
    (∀ f ∈ [h.comp g, h], ∀ z z', ∃ Λ, J.Large J' η r Λ ∧ ∀ x ∈ A, ∀ u ∈ Q, ∀ u' ∈ Q + Q - Q,
      J.share₂ J' η Λ (z + f x + u) (z' + x + u') ≤ D (z + f x + u) + D' (z' + x + u')) → η < C' * (height a c + height a c') := by
  classical
  have vol : 0 < volume.real Q := ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ nQ).ne' cQ.measure_ne_top
  have zero := mem_of_mem_nhds nQ
  have cD := isCompact_sub cQ cQ
  obtain ⟨C₁, p₁, even⟩ := uniform_liouville α₀ (ε := 1 / 24) (by norm_num) cU cQ vol
  set C := 24 * C₁ / volume.real Q + 1
  have pC : 0 < C := by positivity
  refine ⟨18432 * C, by positivity, fun W one => ?_⟩
  have pW : 0 < W := by positivity
  obtain ⟨k, pk, many, few⟩ : ∃ k : ℕ, 0 < k ∧ C₁ * W / (1 / 24) < k * volume.real Q ∧ k ≤ C * W :=
    ⟨⌊C₁ * W / (1 / 24) / volume.real Q⌋₊ + 1, by simp, (div_lt_iff₀ vol).1 (Nat.lt_succ_floor _), by
      grw [Nat.cast_succ, Nat.floor_le (by positivity)]; simp only [C]; linear_combination one⟩
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt (a := 1 / (1024 * (k : ℝ)) / 2) (by positivity) 16
  obtain ⟨C₂, -, even'⟩ := uniform_liouville α₀ q cU cQ vol
  obtain ⟨l, more, twice⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const vol).eventually_ge_atTop (C₂ * W / δ)).and (eventually_gt_atTop (2 * k))).exists
  obtain ⟨x, sep⟩ := exists_separated (g := .id (V n)) (DFunLike.ne_iff.2 (exists_ne 0)) (cD.add cD)
  refine ⟨_, ((finite_Iio l).image x).isCompact, fun g h ne near => ?_⟩
  replace near (i) (m : i < l) := near (x i) ⟨i, m, rfl⟩
  obtain ⟨b, apart⟩ := exists_separated (sub_ne_zero.2 ne) cD
  obtain ⟨B, cB, sub⟩ : ∃ B : Set (V n), IsCompact B ∧ ∀ i < l, ∀ j < l, ∀ y ∈ [x i, h (g (x i)), g (b j) - b j, h (g (b j + x i)), b j + x i, g (b j) + x i],
      ∀ e ∈ Q, ∀ u ∈ Q, y + e + u ∈ B :=
    ⟨_, (((finite_Iio l).biUnion fun i _ => (finite_Iio l).biUnion fun j _ =>
      [x i, h (g (x i)), g (b j) - b j, h (g (b j + x i)), b j + x i, g (b j) + x i].finite_toSet).isCompact.add cQ).add cQ,
      fun i a j b y m e c u d => add_mem_add (add_mem_add (mem_biUnion (x := i) a (mem_biUnion (x := j) b m)) c) d⟩
  obtain ⟨ε, pε, ε₁, ε₂, ε₃⟩ : ∃ ε > 0, ε ≤ 1 / 24 ∧ ε ≤ δ ∧ volume.real B * (3 * ε) ≤ volume.real Q / 256 := by
    obtain ⟨ε, p, l⟩ := exists_pos_mul_lt vol (768 * volume.real B)
    exact ⟨min ε (min (1 / 24) δ), by positivity, by simp, by simp, by grw [min_le_left]; linarith⟩
  let A := Finset.image₂ (b · + x ·) (.range l) (.range l)
  refine ⟨A ∪ A.image g, B, cB, ε, pε, ?_⟩
  filter_upwards [exists_deep a ((even W B cB).and (even' W B cB)), eventually_ge_atTop 0] with C' deep pC'
  intro α α' thin thin' E _ J J' c c' chain chain' gen gen' η pη D D' good good' r pr hr lattice
  by_contra! long
  have : Fact (0 < η) := ⟨pη⟩
  have p := mul_nonneg pC' (Hodge.height_nonneg a c)
  have p' := mul_nonneg pC' (Hodge.height_nonneg a c')
  replace even := ((deep c (legless gen) (gen.hasHeight ha) η pη (by linarith)).1 α thin E J chain).1
  replace even' := (deep c' (legless gen') (gen'.hasHeight ha) η pη (by linarith)).2 α' thin' E J' chain'
  have full := good.full even (by norm_num) ε₁
  rw [show (6 : ℝ) * (1 / 24) = 1 / 4 by norm_num] at full
  obtain ⟨z, low⟩ := good.sound.elim fun _ h => exists_shift h.1 cB good.measurable good.mem h.2.2
  obtain ⟨z', low'⟩ := good'.sound.elim fun _ h => exists_shift h.1 cB good'.measurable good'.mem h.2.2
  obtain ⟨Λ, large, le⟩ := lattice (h.comp g) (by simp) z z'
  obtain ⟨Λ', large', le'⟩ := lattice h (by simp) z z'
  have inside {i y} (m : i ∈ Finset.range l) (k : y ∈ [x i, h (g (x i)), g (b i) - b i]) (u) (mu : u ∈ Q) : y + u ∈ B := by
    rw [Finset.mem_range] at m
    simpa using sub i m i m y (List.mem_append_left _ k) 0 zero u mu
  have : 9 * r ^ 2 ≤ 1 / (1024 * (k : ℝ)) / 2 := by rw [div_div, le_div_iff₀ (by positivity)]; linear_combination hr + 18432 * r ^ 2 * few
  refine (show 9 * r ^ 2 + 16 * δ < 1 / (1024 * k) by linarith).not_ge (labels (x := x) (y := fun i => h (g (x i))) (t := fun j => g (b j) - b j) full (good'.full even'.1 q ε₂)
    (fun σ => even'.2 (J'.move σ) rfl) (by positivity) q large large' pr
    ⟨⟨cQ, fun i _ j _ n e => sep n ⟨_, e, 0, ⟨0, zero, 0, zero, by simp⟩, by simp⟩, fun _ m => inside m (by simp)⟩, by simpa using more⟩
    ⟨cQ, fun _ _ _ _ n => apart n, fun _ m => inside m (by simp)⟩
    ⟨cQ, fun i a j b n e => sep n ⟨_, e, _, sub_mem_sub (near j (by simpa using b)).2 (near i (by simpa using a)).2, by dsimp; abel⟩, fun _ m => inside m (by simp)⟩
    many.le twice fun j lj e me => ⟨z + h (g (b j)), z' + b j, fun i li => ?_⟩)
  have mem : b j + x i ∈ A := Finset.mem_image₂_of_mem (by simpa using lj) (by simpa using li)
  have := isFiniteMeasure_restrict.2 (cQ.measure_ne_top (μ := volume))
  have int {D : V n → ℝ} (m : Measurable D) (p : ∀ a, D a ∈ Icc 0 2) (w) : IntegrableOn (fun u => D (w + u)) Q :=
    Integrable.of_mem_Icc 0 2 (by fun_prop) (.of_forall fun _ => p _)
  have i₁ := (int good.1 good.2 (z + h (g (b j + x i)))).const_mul 2
  have i₂ := int good'.1 good'.2 (z' + (b j + x i))
  have i₃ := int good'.1 good'.2 (z' + (g (b j) + x i + e))
  refine (setIntegral_mono_on (integrableOn cQ (continuous_setIntegral cQ (by fun_prop))) ((integrable_const (volume.real Q / 128)).add ((i₂.add i₃).const_mul (volume.real Q)))
    cQ.measurableSet fun u' m' => ?_).trans ?_
  · refine (setIntegral_mono_on (integrableOn cQ (by fun_prop)) (i₁.add (integrable_const (D' (z' + (b j + x i) + u') + D' (z' + (g (b j) + x i + e) + u'))))
      cQ.measurableSet fun u m => ?_).trans ?_
    · have one := le _ (Finset.mem_union_left _ mem) u m u' (by simpa using sub_mem_sub (add_mem_add m' zero) zero)
      have two := le' _ (Finset.mem_union_right _ (Finset.mem_image_of_mem g mem)) u m _ (sub_mem_sub (add_mem_add m' me) (near i li).1)
      rw [show z' + g (b j + x i) + (u' + e - (g (x i) - x i)) = z' + (g (b j) + x i + e) + u' by rw [map_add]; abel] at two
      rw [show z' + b j + x i + u' + (g (b j) - b j + e) = z' + (g (b j) + x i + e) + u' by abel, add_assoc z, ← map_add, ← map_add, add_assoc z' (b j), Pi.add_apply]
      rw [AddMonoidHom.comp_apply] at one; linarith
    grw [integral_add' i₁ (integrable_const _), integral_const_mul, low _ Q (by simpa using sub i li j lj (h (g (b j + x i))) (by simp) 0 zero), ε₃]
    simp; linarith
  grw [integral_add' (integrable_const _) ((i₂.add i₃).const_mul _), integral_const_mul, integral_add' i₂ i₃, low' _ Q (by simpa using sub i li j lj (b j + x i) (by simp) 0 zero),
    low' _ Q (sub i li j lj _ (by simp) e me), ε₃]
  simp; linarith

end FormsAsCovers.Blur.Equation
