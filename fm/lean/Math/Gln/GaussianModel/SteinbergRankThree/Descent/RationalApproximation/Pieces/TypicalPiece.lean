import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Stage
import Gln.GaussianModel.SteinbergRankThree.Descent.RationalApproximation.Pieces.Chain

noncomputable section
namespace SteinbergRankThree.Descent.Pieces
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties RankTwoForms Filter Topology

variable {a μ η v w Λ ε : ℝ}

theorem exists_typical {ρ f g E : ℕ → ℝ} (e0 : 0 < ε) (e1 : ε ≤ 1) (v0 : 0 ≤ v) (l : 0 < Λ) (r0 : 0 < ρ 0) (anti : Antitone ρ) (t : Tendsto ρ atTop (𝓝 0))
    (hf : ∀ j, f j ≤ Λ * ρ j ∧ f j - f (j + 1) ≤ Λ * (ρ j - ρ (j + 1))) (hg : ∀ j, g j ≤ Λ * ρ j ∧ g j - g (j + 1) ≤ Λ * (ρ j - ρ (j + 1)))
    (f0 : (v - Λ * ε ^ 2) * ρ 0 ≤ f 0) (g0 : (Λ - Λ * ε ^ 2) * ρ 0 ≤ g 0) (E0 : ∀ j, 0 ≤ E j) (sum : ∀ J, ∑ j ∈ .range J, E j ≤ ε ^ 2 * ρ 0) :
    ∃ j, letI r := ρ j - ρ (j + 1); (v - 4 * ε * Λ) * r < f j - f (j + 1) ∧ (Λ - 5 * ε * Λ) * r < g j - g (j + 1) ∧ E j < 5 * ε * r := by
  obtain ⟨J, small⟩ := ((t.const_mul (ε * Λ - ε * v + 4 * Λ * ε ^ 2)).eventually_lt_const (u := Λ * ε ^ 2 * ρ 0) (by rw [mul_zero]; positivity)).exists
  let Φ (j) := ε * (v * ρ j - f j) + (Λ * ρ j - g j) - 4 * Λ * ε ^ 2 * ρ j
  obtain ⟨j, -, h⟩ := Finset.exists_lt_of_sum_lt (s := .range J) (f := fun j => Λ * E j) (g := fun j => Φ (j + 1) - Φ j) <| by
    rw [Finset.sum_range_sub, ← Finset.mul_sum]
    simp only [Φ]
    linear_combination small + Λ * sum J + ε * f0 + g0 + ε * (hf J).1 + (hg J).1 + (Λ * ε ^ 2 * ρ 0) * e1
  simp only [Φ] at h
  have r := sub_nonneg.2 (anti (j.le_add_right 1))
  have key : Λ * E j + (Λ - 5 * ε * Λ) * (ρ j - ρ (j + 1)) < g j - g (j + 1) := by
    linear_combination h + ε * (hf j).2 + (ε * v) * r + (4 * Λ * ε) * mul_le_mul_of_nonneg_left e1 r
  exact ⟨j, lt_of_mul_lt_mul_left (by linear_combination h + (hg j).2 + Λ * E0 j) e0.le, by linear_combination key + Λ * E0 j,
    lt_of_mul_lt_mul_left (by linear_combination key + (hg j).2) l.le⟩

variable {K F : RankTwoForms.Ground} (e : K.Hom F) {N : (Fun F.k).Sub Unit} {A : (Fun K.k).Sub Unit} {M : Sys (Fun F.k)}

theorem nonempty_stage (n : F.S.V.const N) (g : Gentle K.S A μ) (x0 : 0 < (wild e N A).rank) (m : Sloped F.S M μ) (m0 : 0 < M.rank) (z : 0 ≤ μ)
    (a0 : 0 < a) (p : 0 < η) (e0 : 0 < ε) (big : (2 * a + (μ + η)) ^ 2 < Λ) (lo : 13 * ε * Λ < v) (hi : v ≤ Λ)
    (deg : μ - η * ε ^ 3 / 2 ≤ Surf.dot (1, 0) (F.S.cls (wild e N A))) (hv : v - Λ * ε ^ 2 ≤ F.S.V.hull (wild e N A) (fun _ => a) Λ)
    (hw : Λ - Λ * ε ^ 2 ≤ F.S.V.hull (wild e N A * M) (fun _ => a) Λ) :
    Nonempty (Stage e M (4 * a + (μ + η)) (v - 13 * ε * Λ) (Λ - 13 * ε * Λ) Λ (5 * ε)) := by
  have l : 0 < Λ := (sq_nonneg _).trans_lt big
  have e1 : ε ≤ 1 := by nlinarith
  rw [Sys.rank_sys] at x0
  obtain ⟨Y, s, E, rfl, mono, t, sum, h⟩ := exists_chain e (q := (1 + ε)⁻¹) (δ := η * ε ^ 3 / 2 * exc N (Fun.map e.emb A)) n g p (by positivity)
    (inv_lt_one_of_one_lt₀ (by simpa)) (by rw [height, Surf.Chern.kernel n (field_map e g.1.1), Surf.dot_smul_right]; nlinarith)
  choose y s0 E0 sparse dense using h
  have bound {M ν} (m : Sloped F.S M ν) (m0 : 0 < M.rank) j : wide F.S (wild e N (Y j) * M) a Λ / M.rank ≤ Λ * exc N (Fun.map e.emb (Y j)) ∧
      wide F.S (wild e N (Y j) * M) a Λ / M.rank - wide F.S (wild e N (Y (j + 1)) * M) a Λ / M.rank ≤
        Λ * (exc N (Fun.map e.emb (Y j)) - exc N (Fun.map e.emb (Y (j + 1)))) := by
    rw [← sub_div, div_le_iff₀ m0, div_le_iff₀ m0]
    exact ⟨(((sloped_sys.2 ⟨n, (y j).map e⟩).mul m).wide_mem a0 l.le).2.trans_eq (by rw [Sys.rank_mul, Sys.rank_sys]; ring),
      wide_sub_le n ((y _).map e) ((y _).map e) ((Fun.map e.emb).mono (mono j.le_succ)) m a0 l.le⟩
  obtain ⟨j, h₁, h₂, h₃⟩ := exists_typical (v := v) e0 e1 (lo.le.trans' (by positivity)) l x0 (fun _ _ l => excess_mono₃ le_rfl ((Fun.map e.emb).mono (mono l))) t
    (bound sloped_one (by simp)) (bound m m0) (by grw [hv]; simp [wide, mul_comm])
    (by grw [hw, wide, Sys.rank_mul, Sys.rank_sys]; apply le_of_eq; field_simp) E0 fun J => (sum J).trans <| by
      rw [show 1 - (1 + ε)⁻¹ = ε / (1 + ε) by field_simp; ring]
      field_simp
      linarith
  have d := dense j
  rw [inv_pow, div_inv_eq_mul] at d
  rw [← sub_div, lt_div_iff₀ m0] at h₂
  simp only [mul_one, Sys.rank_one, div_one] at h₁
  generalize eq : exc N (Fun.map e.emb (Y j)) - exc N (Fun.map e.emb (Y (j + 1))) = r at h₁ h₂ h₃ d
  have r0 : 0 < r := pos_of_mul_pos_right ((E0 j).trans_lt h₃) (by positivity)
  refine stage_of_piece e (r := (1 + 8 * ε) * r) n (y j) ((y j).map e) (y (j + 1)).1.1 ((y _).map e) (mono j.le_succ) (m.mono (by linarith)) m0
    (by positivity) a0 big (by linarith) (by linarith) (s0 j) (fun Z z l => (sparse j Z z l).trans ?_) ?_ ?_ ?_ ?_
  · linear_combination h₃ + (40 * ε ^ 2) * r0
  · rw [Sys.rank_sys, Sys.rank_sys, eq]; linear_combination (8 * ε) * r0
  · linear_combination d + h₃ + (ε * r) * e1
  · linear_combination h₁ + (8 * ε * r) * hi + (ε * Λ + 104 * ε ^ 2 * Λ) * r0
  · linear_combination h₂ + (104 * ε ^ 2 * Λ * M.rank) * r0

namespace Stage
variable {e} (s : Stage e M μ v w Λ ε)

theorem le_one : s.σ ≤ 1 := by
  obtain ⟨n, ⟨sub, le, -⟩, o⟩ := (s.term.and s.z.1.over).exists
  exact (mul_le_iff_le_one_left o.pos).1 (le.trans sub.rank_le)

def mono {μ' v' w' Λ' ε' : ℝ} (m : μ ≤ μ') (z : 0 ≤ Λ') (l : Λ' ≤ Λ) (hv : v' + (Λ - Λ') ≤ v) (hw : w' + (Λ - Λ') ≤ w) (le : ε ≤ ε') :
    Stage e M μ' v' w' Λ' ε' :=
  have price {X} (x : F.S.V.family.Over X) : F.S.V.family.hull X Λ ≤ F.S.V.family.hull X Λ' + (Λ - Λ') := by
    simpa only [hullOver_univ x z, hullOver_univ x (z.trans l)] using hullOver_le_add (s := .univ) x z l
  { s with
    z := ⟨s.z.1, by linarith [s.z.2]⟩
    r := ⟨s.r.1, s.r.2.trans m⟩
    hull_x := by nlinarith [s.hull_x, price s.x, s.le_one, s.pos]
    hull_z := by linarith [s.hull_z, price s.z.1.over]
    term := s.term.mono fun n ⟨a, b, t, E, c, d, h⟩ => ⟨a, b, t, E, c, d, h.trans (mul_le_mul_of_nonneg_right le (Sys.rank_nonneg _))⟩ }

end Stage
end SteinbergRankThree.Descent.Pieces
