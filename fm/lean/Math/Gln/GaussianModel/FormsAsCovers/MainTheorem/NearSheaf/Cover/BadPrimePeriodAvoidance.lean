import Gln.GaussianModel.FormsAsCovers.Correspondence.GraphAverage

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Close Filter Topology MeasureTheory
open GaussianFoundations.Ideles (Place pnorm DegOne)

variable {F : Type} [Field F] [NumberField F] {b : Place F → ℝ}

def Avoids (S : Finset (Place F)) (δ x : ℝ) : Prop := ∀ 𝔭 ∈ S, ∀ j : ℕ, δ < |x - j * Real.log (pnorm 𝔭)|

noncomputable def meanAt (b : Place F → ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := ∑' v : DegOne F, Close.weight v * b v * φ (Real.log (pnorm v.1) - x)

def IsSmallOff (b : Place F → ℝ) : Prop := ∀ R : ℝ, ∃ (w : Weights) (S : Finset (Place F)), ∀ δ > 0, ∃ (φ : ℝ → ℝ) (𝒰 : Ultrafilter ℝ),
  Continuous φ ∧ HasCompactSupport φ ∧ ∫ t, φ t = 1 ∧ ↑𝒰 ≤ (atTop : Filter ℝ) ∧ ∀ y, |y| ≤ R → (∀ᶠ L in 𝒰, ∀ j : Fin w.m, Avoids S δ ((j.1 + 1) * L + y)) →
    ∀ᶠ L in 𝒰, ∑ j, w.c L j * meanAt b φ ((j.1 + 1) * L + y) ≤ 1 / 3

theorem window_real (φ : ℝ → ℝ) (x) : window (fun v : DegOne F => b v) (φ ·) x = meanAt b φ x := by
  simp [window, meanAt, Complex.ofReal_tsum]

theorem mean_position {Z : GaussianFoundations.Flow} {Fr : DegOne F → Z} (pos : ∀ v, Z.pos (Fr v) = Real.log (pnorm v.1)) (φ : ℝ → ℝ) (x) :
    mean Fr b (Z.shift (Z.real x) fun z => φ (Z.pos z)) = meanAt b φ x :=
  tsum_congr fun v => by simp [classMean_eq, GaussianFoundations.Flow.shift, pos, Close.weight, sub_eq_add_neg]

theorem half_lt_log (𝔭 : Place F) : 1 / 2 < Real.log (pnorm 𝔭) :=
  lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭))

theorem exists_avoids (S : Finset (Place F)) (ι : Type) [Fintype ι] :
    ∃ δ > 0, ∀ (𝒰 : Ultrafilter ℝ) (x : ℝ → ι → ℝ), ∃ y, |y| ≤ 1 ∧ ∀ᶠ L in 𝒰, ∀ i, Avoids S δ (x L i + y) := by
  set k := Fintype.card (ι × S)
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt one_half_pos (3 * k + 2 : ℝ)
  have le (a : Fin (k + 1)) : 0 ≤ a.1 * δ ∧ a.1 * δ ≤ k * δ := ⟨by positivity, by gcongr; exact a.is_le⟩
  refine ⟨δ, pos, fun 𝒰 x => ?_⟩
  suffices ∀ L, ∃ a : Fin (k + 1), ∀ i, Avoids S δ (x L i + 3 * (a.1 * δ)) by
    obtain ⟨a, h⟩ := (𝒰.eventually_exists_iff).1 (.of_forall this)
    exact ⟨_, abs_le.2 ⟨by linarith [le a], by linarith [le a]⟩, h⟩
  intro L
  by_contra! h
  simp only [Avoids, not_forall, not_lt] at h
  choose i 𝔭 mem j near using h
  obtain ⟨a, c, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a => ((i a, ⟨𝔭 a, mem a⟩) : ι × S)) (by rw [Fintype.card_fin]; omega)
  simp only [Prod.mk.injEq, Subtype.mk.injEq] at eq
  have p := abs_le.1 (near a)
  have q := abs_le.1 (near c)
  have half := half_lt_log (𝔭 c)
  have step {u v : ℕ} {t : ℝ} (l : u < v) (p : 0 < t) : (u + 1) * t ≤ v * t := by gcongr; exact_mod_cast l
  rw [eq.1, eq.2] at p
  obtain l | e | l := lt_trichotomy (j a) (j c)
  · linarith [le a, le c, step l (one_half_pos.trans half)]
  · rw [e] at p
    obtain l | l := (Fin.val_ne_of_ne ne).lt_or_gt <;> linarith [step l pos]
  · linarith [le a, le c, step l (one_half_pos.trans half)]

theorem IsSmallOff.not_persists (h : IsSmallOff b) : ¬Persists b := by
  rintro ⟨r, m, one, t⟩
  obtain ⟨w, S, h⟩ := h (|r| + 1)
  obtain ⟨δ, pos, avoids⟩ := exists_avoids S (Fin w.m ⊕ Fin w.m)
  obtain ⟨φ, 𝒰, c, k, total, top, h⟩ := h δ pos
  obtain ⟨y, le, good⟩ := avoids 𝒰 fun L => Sum.elim (fun j => (j.1 + 1) * L) fun j => (j.1 + 1) * L + r
  have p := h y (by linarith [abs_nonneg r]) (good.mono fun L g j => g (.inl j))
  have q := h (r + y) (by linarith [abs_add_le r y]) (good.mono fun L g j => add_assoc _ r y ▸ g (.inr j))
  have t := ((Complex.continuous_re.tendsto _).comp (t (u := (φ ·)) (by fun_prop) (k.comp_left Complex.ofReal_zero))).comp
    (tendsto_atTop_add_const_right _ y tendsto_id)
  have := le_of_tendsto ((w.tendsto t).mono_left top) <| (p.and q).mono fun L l =>
    le_of_eq_of_le (by simp [window_real, mul_add, Finset.sum_add_distrib, add_assoc, add_comm y r]) (add_le_add l.1 l.2)
  rw [integral_complex_ofReal, total] at this
  norm_num at this; linarith

end FormsAsCovers.Summit.Near
