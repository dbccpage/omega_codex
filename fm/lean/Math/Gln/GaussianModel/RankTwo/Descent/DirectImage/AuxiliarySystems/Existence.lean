import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.RelativeError
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.EvenPowers

namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {Ω : Lin} [Tensor Ω] (S : GenericSurface Ω) {O X : Sys Ω} {a y z τ γ ε κ Λ : ℝ}

theorem boxesAreEven : BoxesAreEven S := fun η e => by
  obtain ⟨γ, g, l, o⟩ : ∃ γ > 0, γ ≤ η / 4 ∧ γ ≤ 1 := ⟨min (η / 4) 1, by positivity, by simp, by simp⟩
  refine ⟨γ, g, ?_⟩
  rintro z a _ _ z1 ⟨B, b, rfl⟩ ⟨d, B', m, b', rfl⟩
  have a0 := (m 0).1.trans (m 0).2
  exact ⟨_, _, fun i => ⟨add_nonneg (m i).1 (by positivity), show d i + z ≤ _ by linarith [(m i).2]⟩,
    (isBox_mul (t := γ * (z + a)) (b'.mono (by nlinarith) le_rfl) (b.mono (by nlinarith) le_rfl) o).mono (by nlinarith) (by linarith), Finset.prod_mul_distrib⟩

variable {S}

theorem IsPadAt.le_hull {t c} (h : IsPadAt S t a ε O κ) (m : X ∈ t) (x : X.Over S.const ⊤) (l : 0 ≤ Λ) (le : c + ε * (1 + Λ) ≤ S.hull X (fun _ => a) Λ) :
    c * κ ≤ (O * X).hull S.const (Λ * κ) := (le_div_iff₀ h.pos).1 (by linarith [neg_le_of_abs_le (h.hull X m x Λ l)])

theorem IsPadAt.hull_le {t c} (h : IsPadAt S t a ε O κ) (m : X ∈ t) (x : X.Over S.const ⊤) (l : 0 ≤ Λ) (le : S.hull X (fun _ => a) Λ + ε * (1 + Λ) ≤ c) :
    (O * X).hull S.const (Λ * κ) ≤ c * κ := (div_le_iff₀ h.pos).1 (by linarith [le_of_abs_le (h.hull X m x Λ l)])

theorem spectates [Complete Ω] {ρ r c} (h : Sys.Spanned S.const ρ γ c X O) (l : ρ ≤ r) : Spectates S O X r γ c := by
  rintro T T' R N A N' A' t - c d d' n a n' a' rfl rfl
  obtain ⟨U, J, ku, kj, lu, lj, u, j, rk, h⟩ := h T T' (R ∪ T) N A N' A' (c.union t) (by simp) (by sites) n a n' a' rfl rfl
  simp only [Sys.rank_sys]
  exact ⟨J, U, kj, ku, lj, lu, by sites, u, rk.trans (mul_le_mul_of_nonneg_right l (exc_nonneg ..)), h⟩

variable (S) [Complete Ω]

theorem exists_members (z0 : 0 < z) (e : 0 < ε) : ∃ V, IsBox S z ε V ∧ V.size = 1 ∧ ∀ i, ∀ Λ ≥ 0, (S.height i).tilt V Λ ≤ z + ε := by
  obtain ⟨v, b, d⟩ := S.exists_box (fun _ => z0) e e
  refine ⟨_, ⟨_, b, (S.prod_sum ..).symm⟩, S.size_prod, fun i Λ l => (S.tilt_prod _ i l).trans ?_⟩
  fin_cases i <;> simp [(d _).1] <;> linarith

variable {S} in
theorem isEvenLe_of_isBox (h : IsBox S z ε X) (m : z ∈ Set.Icc 0 a) (l : ε ≤ γ * a) (l' : ε ≤ γ) : IsEvenLe S a γ X :=
  ⟨_, h.imp fun _ h => ⟨fun _ => m, h.1.mono l l', h.2⟩⟩

theorem exists_raising (y0 : 0 < y) (lt : y < a) (t0 : 0 < τ) (g : 0 < γ) (tiny : (1 + y / τ) ^ 2 ≤ 1 + γ) : ∃ V : Sys Ω, (V.size = 1 ∧ IsEvenLe S a γ V) ∧
    ∀ᶠ t in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ O κ, IsPadAt S t τ ε O κ → ∀ t₁, ∀ᶠ t' in atTop, ∀ O' κ', IsPadAt S t' y ε O' κ' →
      IsPadAt S t₁ a γ (O' * V) κ' ∧ Spectates S O' (O * V) ((1 + γ) * κ' / κ) γ (γ * κ') := by
  classical
  have v0 := sub_pos.2 lt
  obtain ⟨η₁, e₁, add⟩ := exists_hull_add S.variety v0 y0 (half_pos g)
  obtain ⟨η₂, e₂, span⟩ := exists_spanned S (a - y) t0 y0 g
  obtain ⟨η, e, l⟩ := exists_between (show 0 < η₁ ⊓ (η₂ ⊓ (γ / 4 ⊓ (γ * a ⊓ 1))) by have := y0.trans lt; positivity)
  obtain ⟨l₁, l₂, l₃, l₄, l₅⟩ : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ γ / 4 ∧ η ≤ γ * a ∧ η ≤ 1 := by simpa using l.le
  obtain ⟨V, b, size, tilt⟩ := exists_members S v0 e
  obtain ⟨t, span⟩ := span V (isBox_mono b l₂)
  have v := isBox_over b
  refine ⟨V, ⟨size, isEvenLe_of_isBox b ⟨v0.le, by linarith⟩ l₄ (by linarith)⟩, (eventually_ge_atTop t).mono fun _ s => (Varieties.Stable.small e).mono fun ε l O κ o t₁ => ?_⟩
  obtain ⟨t', span⟩ := span O κ (o.weaken s (l.trans l₂))
  obtain ⟨B, b, rfl⟩ := b
  filter_upwards [eventually_ge_atTop t', eventually_ge_atTop (t₁.image ((∏ i, B i) * ·))] with _ s s₁ O' κ' o'
  refine ⟨⟨o'.pos, ?_, fun i Λ p => (tilt_mul_le (isBox_over o'.box) v (o'.tilt i) (tilt i) p).trans (by linarith), fun X m x Λ p => ?_⟩,
    spectates (span O' κ' (o'.weaken s (l.trans l₂))) ?_⟩
  · obtain ⟨B', b', rfl⟩ := isBox_mono o'.box l
    exact ⟨_, by simpa using (isBox_mul b' b l₅).mono (t' := γ) (η' := γ) (by linarith) (by linarith), Finset.prod_mul_distrib⟩
  · have h := add (b.mono l₁ l₁) x p
    rw [sub_add_cancel] at h
    rw [mul_assoc]
    exact (abs_sub_le ..).trans ((add_le_add (o'.hull _ (s₁ (Finset.mem_image_of_mem _ m)) (v.mul x) Λ p) h).trans (by nlinarith))
  · have := o.pos; have := o'.pos
    grw [mul_div_assoc, ← tiny]
    gcongr; linarith

theorem exists_first (z1 : 1 ≤ z) (t0 : 0 < τ) (g : 0 < γ) : ∃ V : Sys Ω, IsEvenLe S z γ V ∧ V.size = 1 ∧
    ∀ᶠ ε in 𝓝[>] 0, ∀ {t O κ}, IsPadAt S t τ ε O κ → V ∈ t → (1 - γ) * (z ^ 2 * κ) ≤ (O * V).hull S.const (z ^ 2 * κ) := by
  have z0 : 0 < z := by positivity
  obtain ⟨η, e, h⟩ := exists_hull_box (half_pos g) (div_pos t0 z0) zero_le_one
  obtain ⟨V, b, size, -⟩ := exists_members S z0 (lt_min e g)
  refine ⟨V, isEvenLe_of_isBox b ⟨z0.le, le_rfl⟩ (min_le_of_right_le (by nlinarith)) (by simp), size,
    (Varieties.Stable.small (div_pos g four_pos)).mono fun ε l t O κ o m => mul_assoc _ _ κ ▸ o.le_hull m (isBox_over b) (sq_nonneg z) ?_⟩
  obtain ⟨B, b, rfl⟩ := b
  replace h := neg_le_of_abs_le (h S.variety z0 (fun _ => ⟨z0.le, le_rfl⟩) (b.mono (min_le_of_left_le (by nlinarith)) (by simp)) .one
    fun i => (Height.tilt_one _ z0.le).trans_le (by positivity))
  rw [mul_one, one_mul, div_mul_cancel₀ _ z0.ne', Fin.prod_const, min_eq_right (by nlinarith), S.variety_hull] at h
  linear_combination h + (1 + z ^ 2) * l + γ / 4 * one_le_pow₀ (n := 2) z1

theorem exists_huge {𝒵 : ℝ → Sys Ω → Prop} (supply : ∀ ε > 0, ∃ᶠ z in atTop, ∃ Z, IsBox S z ε Z ∧ 𝒵 z Z) (s : Finset (Sys Ω)) (y0 : 0 < y) (g : 0 < γ) (τ) :
    ∃ z Z, 1 ≤ z ∧ 𝒵 z Z ∧ Z.Over S.const ⊤ ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ {t O κ}, IsPadAt S t τ ε O κ → ∀ᶠ t' in atTop, ∀ O' κ', IsPadAt S t' y ε O' κ' →
      (1 - γ) * (z ^ 2 * κ') ≤ (O' * Z).hull S.const (z ^ 2 * κ') ∧
      ∀ X ∈ s, X.Over S.const ⊤ → (O * X * (O' * Z)).hull S.const (2 * (z ^ 2 * κ')) ≤ (1 + γ) * (z ^ 2 * κ') := by
  classical
  obtain ⟨c, c0, lt⟩ := Degree.exists_small (fun c => (c + 1) ^ 2 + c) (b := 1 + γ / 2) (by simpa)
  obtain ⟨η, e, hi⟩ := exists_hull_box c0 c0 zero_le_two
  obtain ⟨η', e', lo⟩ := exists_le_hull S.variety y0 (half_pos g)
  obtain ⟨z, ⟨Z, b, m⟩, lo, z1, z2, z3, tilt⟩ := ((supply _ (lt_min e e')).and_eventually <| lo.and <| (eventually_ge_atTop 1).and <| (eventually_ge_atTop (y / c)).and <|
    (eventually_ge_atTop (4 * (τ + γ) / η)).and <| (eventually_all_finset s).2 fun X _ => eventually_all.2 fun i => (S.height i).eventually_tilt_lt X (half_pos e)).exists
  have z0 : 0 < z := by positivity
  have oz := isBox_over b
  have sq := one_le_pow₀ (n := 2) z1
  refine ⟨z, Z, z1, m, oz, (Varieties.Stable.small (ε := γ / 6) (by positivity)).mono fun ε l t O κ o => ?_⟩
  filter_upwards [eventually_ge_atTop {Z}, eventually_ge_atTop (s.image fun X => Z * (X * O))] with t' s₁ s₂ O' κ' o'
  obtain ⟨B, b, rfl⟩ := b
  refine ⟨mul_assoc _ _ κ' ▸ o'.le_hull (s₁ (by simp)) oz (sq_nonneg z) (le_trans ?_ (lo B (b.mono (by simp) (by simp)))), fun X m x => ?_⟩
  · nlinarith
  rw [div_le_iff₀' ‹_›] at z2 z3
  have v := isBox_over o.box
  have h := le_of_abs_le (hi S.variety z0 (fun _ => ⟨z0.le, le_rfl⟩) (b.mono (min_le_of_left_le (by nlinarith)) (by simp)) (x.mul v)
    fun i => ((S.height i).tilt_mul_le_two x v z0.le).trans (by linarith [tilt X m i, o.tilt i z z0.le]))
  have mono := hull_mono S.variety (Λ := 2 * z ^ 2) (oz.mul (x.mul v)) y0 z2 (by positivity)
  simp only [S.variety_hull] at h mono
  rw [Fin.prod_const] at h
  rw [← mul_assoc 2, ← mul_assoc (1 + γ), mul_comm (O * X), mul_assoc O', mul_comm O]
  refine o'.hull_le (s₂ (Finset.mem_image_of_mem _ m)) (oz.mul (x.mul v)) (by positivity) ?_
  linear_combination mono + h + min_le_left ((c * z + z) ^ 2) (2 * z ^ 2) + z ^ 2 * lt + (1 + 2 * z ^ 2) * l + γ / 6 * sq

theorem hasPads : HasPads S := by
  classical
  intro z₀ τ γ as 𝒳 𝒵 z1 ⟨t0, _⟩ g pos x supply
  obtain ⟨y, ⟨l, tiny, lt⟩, (y0 : 0 < y)⟩ := ((((eventually_le_nhds g).and <| (((by fun_prop : Continuous fun y => (1 + y / τ) ^ 2).tendsto 0).eventually_le_const (u := 1 + γ) (by simpa)).and <|
    (eventually_all_finset as).2 fun a m => eventually_lt_nhds (Rat.cast_pos.2 (pos a m).1)).filter_mono (nhdsWithin_le_nhds (s := .Ioi 0))).and self_mem_nhdsWithin).exists
  choose! V v raise using fun a m => exists_raising S y0 (lt a m) t0 g tiny
  obtain ⟨V₀, v₀, size, first⟩ := exists_first S z1 t0 g
  obtain ⟨z, Z, z1, mem, oz, huge⟩ := exists_huge S supply (as.image₂ (fun a X => V₀ * (V a * X)) 𝒳) y0 g τ
  obtain ⟨t, s, raise⟩ := ((eventually_ge_atTop {V₀}).and ((eventually_all_finset as).2 raise)).exists
  refine ⟨y, ⟨y0, l⟩, V₀, Z, V, z, t, z1, mem, oz, v₀, size, v, ?_⟩
  filter_upwards [first, huge, (eventually_all_finset as).2 raise] with ε first huge raise O κ o t₁
  obtain ⟨t', huge, raise⟩ := ((huge o).and ((eventually_all_finset as).2 fun a m => raise a m O κ o t₁)).exists
  have ov {a V} : IsEvenLe S a γ V → V.Over S.const ⊤ := fun ⟨_, _, _, b, e⟩ => e ▸ .prod fun i _ => b.over i
  exact ⟨t', fun O' κ' o' => ⟨first o (s (by simp)), (huge _ _ o').1, fun a m => ⟨(raise a m _ _ o').1, (raise a m _ _ o').2,
    fun X n => (huge _ _ o').2 _ (Finset.mem_image₂_of_mem m n) ((ov v₀).mul ((ov (v a m).2).mul (x X n)))⟩⟩⟩

end RankTwoForms.Descent.Image
