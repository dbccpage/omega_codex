import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LocalWeightLines
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.TameLines
import Gln.GaussianModel.SteinbergRankThree.LineBundles.CellDecomposition.Powers

noncomputable section

namespace SteinbergRankThree.Picard.Relations

open Half Lam Set Filter
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {μ ν : PiLine ι}

variable (ι) in
abbrev polar : PiLine ι := .polar _ (.pi fun _ => polarisation)

theorem polar_mem : polar ι ∈ admissible ι := by
  convert sum_mem (t := .univ) fun (a : ι) _ => nsmul_mem (canon_mem a) 2
  ext : 3 <;> simp [Polarisation.pi, polarisation, ← pow_mul]

theorem pos_of_below (h : μ.Below ν) {g z} (p : 0 < μ.ω g z) : 0 < ν.ω g z := pos_of_mul_pos_right (p.trans_le (h.le.choose_spec g z)) zero_le

theorem exists_positive : μ ∈ admissible ι → ∃ π ∈ admissible ι, π.factor = μ.factor ∧ ∀ g z, 0 < π.ω g z := by
  rintro ⟨ν, m, e, -⟩; rw [← e]; clear e
  induction m using AddSubmonoid.closure_induction with
  | mem _ m =>
    obtain ⟨a | e, rfl⟩ := m
    exacts [⟨_, canon_mem a, rfl, by simp⟩, ⟨_, twist_mem e, rfl, by simp [Line.twist, pos_iff_ne_zero]⟩]
  | zero => exact ⟨0, zero_mem _, rfl, by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨⟨_, a, e, p⟩, _, b, f, q⟩ := And.intro h k
    exact ⟨_, add_mem a b, by ext; simp [e, f], by simp [p, q]⟩

@[simps] def ofNef {μ : Bundles.Line (ι → Hs) (ι → Γ) (ι → G)} (h : μ.Nef) : PiLine ι where
  __ := μ
  ω g z := (ℓ : ℝ≥0) ^ μ.log g z
  factor_mul := μ.mul
  keeps γ g z := by rw [← μ.keeps γ g z, NNReal.rpow_add ell_pos.ne', Bundles.rpow_logNorm (by simp)]
  step R := (μ.step R).map fun f z => (ℓ : ℝ≥0) ^ f z
  nef g := by obtain ⟨W, rfl⟩ := h; exact (W.nef g).semiample

theorem exists_of_isVertical {δ : (ι → G) → (ι → Hs) → ℝ} (h : Bundles.IsVertical (ι → Γ) δ) :
    ∃ μ ∈ admissible ι, ∃ ν ∈ admissible ι, Line.Like μ ν ∧ (∀ g z, 0 < ν.ω g z) ∧ ∀ g z, μ.ω g z = (ℓ : ℝ≥0) ^ δ g z * ν.ω g z := by
  obtain ⟨ν, ⟨b, k, e⟩, a⟩ := (Bundles.tame_vert (.pi fun _ : ι => polarisation) δ).exists_nef
  have pos {μ} (h : Bundles.Line.Nef μ) g z : 0 < (ofNef (ι := ι) h).ω g z := NNReal.rpow_pos ell_pos
  have f : (ofNef a).factor = (ofNef b).factor := by ext; simp
  have m := admissible_of_below (below_of_pos (by ext; simp [e]) (pos b)) (nsmul_mem polar_mem k)
  have l : Line.Like (ofNef a) (ofNef b) := ⟨below_of_pos f (pos b), below_of_pos f.symm (pos a)⟩
  exact ⟨_, admissible_of_like l m, _, m, l, pos b, fun g z => by simp [h, NNReal.rpow_add ell_pos.ne', mul_comm]⟩

theorem exists_of_comparable (R) : ∀ᶠ R' in atTop, ∀ E ∈ admissible ι, ∀ {Z τ C}, Small (ι → Hs) (ι → Γ) R' Z → SemiOn R' τ →
    (∀ g ∈ Z, ∀ z ∈ region _ R', τ z ≤ C * E.ω g z ∧ E.ω g z ≤ C * τ z) → ∃ μ ∈ admissible ι, ∃ ν ∈ admissible ι,
      Line.Like μ (E + ν) ∧ (∀ g z, 0 < ν.ω g z) ∧ ∀ g ∈ Z, ∀ z ∈ region _ R, μ.ω g z = τ z * ν.ω g z := by
  obtain ⟨θ, -, h⟩ := exists_like (H := ι → G) (.pi fun _ : ι => polarisation) R
  filter_upwards [h] with R' h E e Z τ C s n l
  obtain ⟨m, ⟨μ, a, x⟩, ν, b, y⟩ := ((h s n l).and (h (ν := 0) (C := 1) s NefOn.one.semiOn (by simp))).exists
  rw [zero_add] at b
  have k := nsmul_mem (polar_mem (ι := ι)) (2 * m)
  exact ⟨μ, admissible_of_like a (add_mem e k), ν, admissible_of_like b k, Line.Like.trans a (Line.Like.add (Line.Like.refl E) (Line.Like.symm b)),
    fun g z => pos_of_below b.2 (by rw [Line.nsmul_ω]; exact pow_pos ((Polarisation.pi fun _ : ι => polarisation).pos z) _), by simp +contextual only [x, y]; simp⟩

end SteinbergRankThree.Picard.Relations
