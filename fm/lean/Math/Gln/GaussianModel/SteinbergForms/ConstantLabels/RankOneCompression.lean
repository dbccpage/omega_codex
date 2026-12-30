import Gln.GaussianModel.SteinbergForms.ConstantLabels.Mixtures

noncomputable section

namespace SteinbergForms.Labels

open GaussianFoundations Maass RamanujanBound.Labels MeasureTheory
open GaussianFoundations.Laurent (Op)
open scoped Pointwise symmDiff

variable {L : Lin} [Tensor L] {Γ G H ι : Type} [MeasurableSpace H] [Group Γ] [MulAction Γ H] [Group G] [Finite ι] {μ : Measure H} {a : Γ → H → G}
  {S : Finset G} {D : Set (Set H)} {ε m : ℝ} {V : Set H → L.Sub ι} {u : G → L.Map ι ι}

variable (μ a) in
structure Stage {R : Type} [Ring R] [Norm R] (S : Set G) (ε : ℝ) (x : Set H → R) (u : G → R) : Prop where
  mono {Z Z'} : Z ⊆ Z' → x Z' * x Z = x Z
  rank (Z) : |‖x Z‖ - μ.real Z| ≤ ε
  one : u 1 = 1
  move {γ g Z} : g ∈ S → Piece μ a γ g Z → ‖(1 - x (γ • Z)) * (u g * x Z)‖ ≤ ε
  mul {γ g h Z} : g ∈ S → h ∈ S → g * h ∈ S → Piece μ a γ h Z → ‖u (g * h) * x Z - u g * (u h * x Z)‖ ≤ ε

variable [IsProbabilityMeasure μ] [Complete L]

theorem Spaces.excess_le_measure_symmDiff (s : Spaces μ a S D ε m V u) (Z Z') : exc (V Z) (V Z') ≤ (μ.real (Z ∆ Z') + ε) * m := by
  have := s.pos
  refine (excess_mono₃ (s.mono (show Z ⊆ Z' ∪ Z ∆ Z' by grind)) le_rfl).trans ?_
  grw [excess_of_ge₂ (s.mono Set.subset_union_left), s.le (_ ∪ _), ← s.ge, measureReal_union_le]; linarith

theorem Spaces.inf_le (s : Spaces μ a S D ε m V u) (Z) {Z'} (h : Z' ∈ D) : rk (V Z ⊓ V Zᶜ) ≤ (2 * μ.real (Z ∆ Z') + 3 * ε) * m := by
  have key (X Y W : L.Sub ι) : rk (X ⊓ W) ≤ rk (W ⊓ Y) + exc X Y := by
    linarith [excess_mono₃ (inf_le_left (a := X) (b := W)) (le_refl Y), excess_eq_rank_sub_rank_inf₂ (X ⊓ W) Y, rk_mono (inf_le_inf_right Y (inf_le_right (a := X) (b := W)))]
  have := s.excess_le_measure_symmDiff Zᶜ Z'ᶜ
  rw [compl_symmDiff_compl] at this
  linarith [key (V Z) (V Z') (V Zᶜ), key (V Zᶜ) (V Z'ᶜ) (V Z'), s.excess_le_measure_symmDiff Z Z', s.apart _ h]

variable [IsRich L]

theorem exists_proj_apart (X Y : L.Sub ι) : ∃ p : L.Map ι ι, p.range = X ∧ (∀ v ∈ X, p v = v) ∧ p.image Y ≤ X ⊓ Y := by
  obtain ⟨C, -, l, zero, full, -⟩ := rich_top.exists_compl_in (X := X) (N := Y) auxiliaryOperator_top trivial
  obtain ⟨p, -, range, one, zero⟩ := exists_proj ((inf_comm ..).trans ((inf_comm ..).trans zero))
  refine ⟨p, range, one, Lin.Map.image_le_iff.2 fun v m => Lin.Map.mem_preimage.2 ?_⟩
  obtain ⟨a, h, b, k, rfl⟩ := Lin.Sub.mem_sup.1 (full.ge m)
  rwa [map_add, one a h.1, zero b k, add_zero]

theorem Spaces.stage (s : Spaces μ a S D ε m V u) (pos : 0 ≤ ε) (half : ε ≤ 1 / 2) : ∃ (x : Set H → Op L) (u : _), Stage μ a S (2 * ε) x u ∧
    ∀ Z, ∀ Z' ∈ D, ‖x Z * x Zᶜ‖ ≤ 2 * (2 * μ.real (Z ∆ Z') + 3 * ε) := by
  choose p range fix apart using fun Z => exists_proj_apart (V Z) (V Zᶜ)
  have mono {Z Z'} (l : Z ⊆ Z') : p Z' * p Z = p Z := Lin.Map.ext fun v => fix _ _ (s.mono l ((range Z).le (by simp)))
  have top (Z) := mono (Set.subset_univ Z)
  have m0 := s.pos
  have le := s.le .univ; have ge := s.ge .univ
  rw [probReal_univ] at le ge
  have r0 : 0 < rk (V .univ) := by nlinarith
  obtain ⟨_, _, θ, o, bound, -, -, mul, one, norm⟩ := exists_compress (top .univ) (range _ ▸ r0)
  rw [range] at bound norm
  have small {b c} (h : rk b.range ≤ c * m) (p : 0 ≤ c) : ‖θ o b‖ ≤ 2 * c :=
    (bound ..).trans ((div_le_iff₀ r0).2 (by nlinarith [mul_le_mul_of_nonneg_left (show m ≤ 2 * rk (V .univ) by nlinarith) p]))
  have right (b Z) : θ o b * θ o (p Z) = θ o (b * p Z) := by rw [← mul, top]
  have move {γ g Z b} (i : g ∈ S) (h : Piece μ a γ g Z) (z : b * p (γ • Z) = 0) : ‖θ o (b * (u g * p Z))‖ ≤ 2 * ε := by
    refine small (le_trans ?_ (s.move i h)) pos
    rw [Lin.Map.range, image_mul, image_mul, Lin.Map.rk_image, ← range, ← range]
    exact excess_mono₃ le_rfl (Lin.Map.image_le_iff.2 fun v _ => by simpa using congr($z v))
  refine ⟨fun Z => θ o (p Z), fun g => θ o (u g), ⟨fun l => by rw [right, mono l], fun Z => ?_, by rw [s.one, one], fun {γ g Z} i h => ?_, fun {γ g h Z} i j k q => ?_⟩,
    fun Z Z' h => right .. ▸ small (le_trans (rk_mono ?_) (s.inf_le Z h)) (by positivity)⟩
  · have : rk (p Z * p .univ).range = rk (V Z) := range Z ▸ ((endRank L ι).mul_le_left ..).antisymm
      (by simpa only [mul_assoc, top, mono le_rfl] using (endRank L ι).mul_le_left (p Z * p .univ) (p Z))
    have p := measureReal_nonneg (μ := μ) (s := Z); have q := measureReal_le_one (μ := μ) (s := Z)
    have e : ε * m ≤ ε * (2 * rk (V .univ)) := by gcongr; nlinarith
    rw [norm, top, this, abs_sub_le_iff, sub_le_iff_le_add, sub_le_comm, div_le_iff₀ r0, le_div_iff₀ r0]
    constructor
    · nlinarith [s.le Z, mul_le_mul_of_nonneg_left ge p, mul_le_mul_of_nonneg_left q (mul_nonneg pos m0.le)]
    · nlinarith [s.ge Z, mul_le_mul_of_nonneg_left le p]
  · rw [right, ← one, ← map_sub, ← mul, ← mul_assoc]; exact move i h (by rw [mul_assoc, top, sub_mul, mono le_rfl]; simp)
  · rw [right, right, ← mul, ← map_sub, s.mul g i h j k]
    convert move (b := u g * (1 - p .univ)) j q (by simp [mul_assoc, sub_mul, top]) using 3; noncomm_ring
  · rw [Lin.Map.range, image_mul, ← Lin.Map.range, range]; exact apart Z

end SteinbergForms.Labels
