import Gln.GaussianModel.SteinbergRankThree.Surface.Profile.ThinProfiles
noncomputable section
open Maass Divisor SteinbergRankThree Filter Topology MeasureTheory Function
open scoped Pointwise

variable {G : HaarGroup} {ψ φ A B A' B' : Profile G} {δ ε : ℝ} {V : Set G} {U : Level G}

namespace SteinbergRankThree

theorem InGraphs.mono (i : InGraphs ψ A B) (l : ψ ≤ φ) (a : A' ≤ A) (b : B' ≤ B) : InGraphs φ A' B' := fun u v p q =>
  (add_le_add (a u) (b v)).trans ((i u v (p.trans_le (a u)) (q.trans_le (b v))).trans (l _))

@[simp] theorem inGraphs_star : InGraphs ψ.star B A ↔ InGraphs ψ A B := by
  constructor <;> exact fun i u v p q => by simpa [add_comm] using i v u q p

theorem InGraphs.about (i : InGraphs ψ A B) (g : G) : InGraphs ψ (A.about g) (B.about g) := fun u v => by
  simpa [mul_assoc] using i (u * g⁻¹) (v * g⁻¹)

theorem InGraphs.smul (i : InGraphs ψ A B) (c : ℝ) : InGraphs (c • ψ) (c • A) (c • B) := fun u v p q =>
  have n := le_max_right c 0
  (mul_add ..).ge.trans (mul_le_mul_of_nonneg_left (i u v (pos_of_mul_pos_right p n) (pos_of_mul_pos_right q n)) n)

theorem InGraphs.lower (i : InGraphs ψ A B) (δ) : InGraphs (ψ.lower δ) A (B.lower δ) := fun u v p => by
  have := i u v p
  simp only [lower_apply]; grind

theorem inGraphs_translate (g h : G) : InGraphs ((h • ψ).about g⁻¹) (g • A) (h • B) ↔ InGraphs ψ A B :=
  ⟨fun i u v => by simpa [mul_assoc] using i (g * u) (h * v), fun i u v => by simpa [mul_assoc] using i (g⁻¹ * u) (h⁻¹ * v)⟩

theorem inGraphs_iff_margin : InGraphs ψ A B ↔ Margin B A.star ψ :=
  ⟨fun i u v p q => by simpa [add_comm] using i _ _ q p, fun i u v p q => by simpa [add_comm] using i v u⁻¹ q (by simpa)⟩

theorem margin_mono (m : Margin ψ A B) (l : φ ≤ ψ) (a : A' ≤ A) (b : B ≤ B') : Margin φ A' B' := fun u v p q =>
  (add_le_add (l u) (a v)).trans ((m u v (p.trans_le (l u)) (q.trans_le (a v))).trans (b _))

theorem margin_about (m : Margin ψ A B) (g : G) : Margin ψ (A.about g) (B.about g) := fun u v => by simpa [mul_assoc] using m u (v * g⁻¹)

theorem margin_star (m : Margin ψ A B) : Margin A.star ψ.star B.star := fun u v p q => by simpa [add_comm] using m _ _ q p

end SteinbergRankThree

namespace Maass.Divisor

def Inside (φ ψ : Profile G) : Prop := ∃ δ > 0, φ ≤ ψ.lower δ

theorem inside_iff : φ.Inside ψ ↔ ∃ δ > 0, ∀ g, 0 < φ g → φ g + δ ≤ ψ g :=
  exists_congr fun δ => and_congr_right fun d => le_def.trans (forall_congr' fun g => by rw [lower_apply]; grind)

theorem inside_lower (ψ : Profile G) (d : 0 < δ) : (ψ.lower δ).Inside ψ := ⟨δ, d, le_rfl⟩

theorem Inside.le (i : φ.Inside ψ) : φ ≤ ψ := i.elim fun δ h => h.2.trans (ψ.lower_le_self δ)

theorem Inside.mono (i : φ.Inside ψ) (a : A ≤ φ) (b : ψ ≤ B) : A.Inside B := i.imp fun _ h => ⟨h.1, a.trans (h.2.trans (lower_le_lower b le_rfl))⟩

theorem Inside.star (i : φ.Inside ψ) : φ.star.Inside ψ.star := i.imp fun _ h => ⟨h.1, fun g => h.2 g⁻¹⟩

theorem Inside.exists_between (i : φ.Inside ψ) : ∃ δ > 0, φ.Inside (ψ.lower δ) :=
  let ⟨δ, d, l⟩ := i; ⟨δ / 2, half_pos d, δ / 2, half_pos d, l.trans (le_def.2 fun g => by simp only [lower_apply]; grind)⟩

theorem Inside.eventually_translate (i : φ.Inside ψ) : ∀ᶠ g : G in 𝓝 1, (g • φ).Inside ψ := by
  obtain ⟨δ, d, l⟩ := inside_iff.1 i
  refine (ψ.eventually_le_add (half_pos d)).mono fun g h => inside_iff.2 ⟨_, half_pos d, fun u p => ?_⟩
  have := h (g⁻¹ • u)
  rw [smul_inv_smul] at this
  rw [Divisor.translate_apply] at p ⊢; linarith [l _ p]

theorem Inside.eventually_about (i : φ.Inside ψ) : ∀ᶠ g : G in 𝓝 1, (φ.about g).Inside ψ :=
  mem_of_superset (inv_mem_nhds_one G i.star.eventually_translate) fun g h => (Inside.star h).mono (le_def.2 (by simp)) (by simp)

theorem exists_lower_area (ψ : Profile G) (e : 0 < ε) : ∃ δ > 0, ψ.area - ε ≤ (ψ.lower δ).area :=
  (ψ.tendsto_area_lower.eventually_const_le (sub_lt_self _ e)).exists_gt

theorem exists_le_on (c : IsCompact V) (t : ℝ) : ∃ B : Profile G, ∀ g ∈ V, t ≤ B g :=
  let ⟨χ, a, _⟩ := exists_profile c isOpen_univ V.subset_univ; ⟨t • χ, fun g m => by simp [a g m]⟩

theorem exists_margin_profile (ψ A : Profile G) : ∃ B : Profile G, Margin ψ A B :=
  (exists_le_on (IsCompact.mul ψ.hasCompactSupport A.hasCompactSupport) _).imp fun _ h u v p q =>
    (add_le_add (ψ.le_peak u) (A.le_peak v)).trans (h _ ⟨u, subset_tsupport _ p.ne', v, subset_tsupport _ q.ne', rfl⟩)

end Maass.Divisor

namespace SteinbergRankThree.Level.Fixes

theorem margin_right (f : U.Fixes ψ) (i : φ.Inside ψ) : ∀ᶠ α in U.thin, Margin φ α ψ := by
  obtain ⟨δ, d, i⟩ := i.exists_between
  refine eventually_thin.2 ⟨_, U.mul_mem_nhdsSet i.eventually_about, δ, d, fun α _ _ s l u v p q => ?_⟩
  obtain ⟨a, n, b, m, rfl⟩ := s (subset_tsupport α q.ne')
  have h := le_def.1 (Inside.le n) (u * a)
  have := peak_le.1 l (a * b)
  rw [about_group_apply, mul_inv_cancel_right, lower_apply] at h
  rw [smul_eq_mul, ← mul_assoc, f b m]; grind

theorem inGraphs (f : U.Fixes ψ) (i : φ.Inside ψ) : ∀ᶠ α in U.thin, InGraphs ψ α φ := by
  simpa only [inGraphs_iff_margin] using U.tendsto_star.eventually (f.margin_right i)

theorem margin_left (f : U.Fixes ψ.star) (i : φ.Inside ψ) : ∀ᶠ α in U.thin, Margin α φ ψ :=
  (U.tendsto_star.eventually (f.margin_right i.star)).mono fun _ m => by simpa using margin_star m

theorem exists_outside (f : U.Fixes ψ) (v : V ∈ 𝓝ˢ (tsupport ψ)) (e : 0 < ε) :
    ∃ φ, U.Fixes φ ∧ ψ.Inside φ ∧ tsupport φ ⊆ V ∧ φ.peak ≤ ψ.peak + ε ∧ φ.area ≤ ψ.area + ε := by
  obtain ⟨χ, k, s, a, r⟩ := U.exists_cutoff ψ.hasCompactSupport (fun _ m _ => f.mul_mem_tsupport m) v
  obtain ⟨δ, d, l, h⟩ := ((eventually_le_nhds e).and ((ψ.tendsto_area_add_smul χ).eventually_le_const (lt_add_of_pos_right _ e))).exists_gt
  refine ⟨ψ + δ • χ, f.add (k.smul δ), inside_iff.2 ⟨δ, d, fun g p => by simp [a g (subset_tsupport ψ p.ne')]⟩, ?_, ?_, h⟩
  · grw [tsupport_add_eq, tsupport_smul_subset]; exact Set.union_subset (subset_of_mem_nhdsSet v) s
  · grw [peak_add_le, peak_smul, peak_le.2 r]; simpa [e.le]

end SteinbergRankThree.Level.Fixes

namespace Maass.Divisor

theorem Inside.inGraphs (i : φ.Inside ψ) : ∀ᶠ α in thin G, InGraphs ψ α φ := by simpa using Level.bot_fixes.inGraphs i

theorem Inside.margin_right (i : φ.Inside ψ) : ∀ᶠ α in thin G, Margin φ α ψ := by simpa using Level.bot_fixes.margin_right i

theorem Inside.margin_left (i : φ.Inside ψ) : ∀ᶠ α in thin G, Margin α φ ψ := by simpa using Level.bot_fixes.margin_left i

theorem exists_outside (ψ : Profile G) (v : V ∈ 𝓝ˢ (tsupport ψ)) (e : 0 < ε) :
    ∃ φ : Profile G, ψ.Inside φ ∧ tsupport φ ⊆ V ∧ φ.peak ≤ ψ.peak + ε ∧ φ.area ≤ ψ.area + ε :=
  (Level.bot_fixes.exists_outside v e).imp fun _ => And.right

end Maass.Divisor

theorem SteinbergRankThree.thin_inGraphs (ψ : Profile G) (d : 0 < δ) : ∀ᶠ α in thin G, InGraphs ψ α (ψ.lower δ) := (ψ.inside_lower d).inGraphs
